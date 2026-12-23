#!/usr/bin/env python3
"""Kernel-checked Lean certificates for the 266 SU(2) spin blocks of the 22 large kagome sectors, resumably.

usage: CERT_ROOT=/path/to/work python3 gen/orch_blocks.py [--lanes 2] [--budget-mb 6600] [--no-push] [--only N ...]
                                                          [--max-blocks K] [--list]

Per block, in increasing order of size n:
  generate: gen/dump_block.py -> chunks.py -> mkall.py -> linkgen.py -> bcert.py -> nullgen_kz.py (if k > 0)
  build:    every module in dependency order with `lean` (one module per call), recording time and peak memory
  check:    the `#print axioms` lines of Mat_posDef, sector_statement, B_posDef, null_statement must be exactly
            [propext, Classical.choice, Quot.sound]; a Readback.lean prints the statements as Lean elaborates them
  record:   su2-split/lean-blocks/<block>.json (result), .readback.txt, .sha256 (every generated source file)
  back up:  git commit and push of those three files, at once (the branch is the durable record)
  clean:    delete the block's generated sources, oleans and dumps

Resumable at three levels: a block whose result file says ok is skipped (also from a fresh clone); generation
steps and built modules leave markers in CERT_ROOT/state/<block>/, so a restart redoes only the unfinished step.
Blocks run on up to --lanes lanes, admitted while the estimated peak memory of the running blocks
(600 MB + 2.5 MB * n each, measured: n = 601 -> 2.07 GB, n = 1925 -> 5.2 GB) stays within --budget-mb.
"""
import os, sys, json, time, subprocess, threading, argparse, hashlib, glob, shutil, re, traceback

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ROOT = os.environ.get("CERT_ROOT", "/home/claude/lean7-sectors")
sys.path.insert(0, os.path.join(REPO, "su2-split"))
import su2split as S

LARGE = [('pair', ('x', 'pp')), ('pair', ('x', 'x')), ('pair', ('pp', 'pp')),
         ('triple', ('mm', 'x', 'pp')), ('triple', ('mm', 'x', 'x')), ('triple', ('mm', 'pp', 'pp')),
         ('triple', ('pm', 'pm', 'mp')), ('triple', ('pm', 'x', 'mp')), ('triple', ('pm', 'pp', 'mp')),
         ('triple', ('x', 'x', 'mp')), ('triple', ('pp', 'x', 'mp')), ('triple', ('pp', 'pp', 'mp')),
         ('triple', ('pm', 'pm', 'pm')), ('triple', ('pm', 'pm', 'x')), ('triple', ('pm', 'pm', 'pp')),
         ('triple', ('pm', 'x', 'x')), ('triple', ('pm', 'x', 'pp')), ('triple', ('pm', 'pp', 'pp')),
         ('triple', ('x', 'x', 'x')), ('triple', ('x', 'x', 'pp')), ('triple', ('pp', 'x', 'pp')),
         ('triple', ('pp', 'pp', 'pp'))]
STD = "[propext, Classical.choice, Quot.sound]"
RES = os.path.join(REPO, "su2-split", "lean-blocks")
STATE = os.path.join(ROOT, "state")
LOG = os.path.join(ROOT, "orch_blocks.log")
STATUS = os.path.join(ROOT, "orch_blocks.status.json")
CERTS = os.path.join(ROOT, "certs")
DATA = os.path.join(ROOT, "v2", "data")
for d_ in (RES, STATE, CERTS, os.path.join(CERTS, "Cert"), os.path.join(CERTS, "build"), DATA):
    os.makedirs(d_, exist_ok=True)

lock = threading.Lock()
git_lock = threading.Lock()


def log(msg):
    line = time.strftime("%Y-%m-%d %H:%M:%S", time.localtime()) + " " + msg
    with lock:
        with open(LOG, "a") as f:
            f.write(line + "\n")
    print(line, flush=True)


def name_of(kind, ts, J):
    return ("s_%s_%s_J%d" if kind == "pair" else "t_%s_%s_%s_J%d") % (tuple(ts) + (J,))


def label_of(kind, ts):
    return "%s-%s" % ts if kind == "pair" else "(%s,%s)|%s" % ts


def all_blocks():
    out = []
    for kind, ts in LARGE:
        n_s, k_s, m, kj = S.expected(kind, *ts)
        for J, n in m.items():
            out.append(dict(name=name_of(kind, ts, J), kind=kind, ts=list(ts), J=J, n=n, k=kj.get(J, 0),
                            sector=label_of(kind, ts)))
    out.sort(key=lambda b: (b["n"], b["name"]))
    return out


def est_mb(n):
    return 600 + 2.5 * n


def result_ok(name):
    p = os.path.join(RES, name + ".json")
    if not os.path.exists(p):
        return False
    try:
        return json.load(open(p)).get("ok") is True
    except Exception:
        return False


def sh(cmd, logf, env=None, timeout=None):
    """Run a command, appending its output to logf. Returns (returncode, tail of output)."""
    with open(logf, "a") as f:
        f.write("\n$ %s\n" % " ".join(cmd))
        f.flush()
        try:
            p = subprocess.run(cmd, stdout=f, stderr=subprocess.STDOUT, cwd=REPO, env=env, timeout=timeout)
            rc = p.returncode
        except subprocess.TimeoutExpired:
            rc = -999
    txt = open(logf).read()[-4000:]
    return rc, txt


def lean_env():
    env = dict(os.environ)
    env["PATH"] = os.path.expanduser("~/.elan/bin") + ":" + env["PATH"]
    lp = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=REPO, env=env, capture_output=True, text=True).stdout.strip()
    env["LEAN_PATH"] = lp + ":" + os.path.join(CERTS, "build")
    env["CERT_ROOT"] = ROOT
    return env


def modules_of(d):
    def cnt(prefix):
        return len([f for f in os.listdir(d) if re.fullmatch(prefix + r"\d+\.lean", f)])
    K, KB = cnt("C"), cnt("BC")
    mods = ["V"] + ["D%d" % i for i in range(K)] + ["C%d" % i for i in range(K)] + ["All", "LV"]
    mods += ["L%d" % i for i in range(K)] + ["K%d" % i for i in range(K)] + ["Link", "BV"]
    mods += ["BD%d" % i for i in range(KB)] + ["BC%d" % i for i in range(KB)] + ["BAll"]
    if os.path.exists(os.path.join(d, "NAll.lean")):
        NS, NK = cnt("NS"), cnt("NK")
        mods += ["NV", "NData"] + ["NS%d" % i for i in range(NS)] + ["NT%d" % i for i in range(NS)] + ["NCh"]
        mods += ["NK%d" % i for i in range(NK)] + ["NAll"]
    for m in mods:
        assert os.path.exists(os.path.join(d, m + ".lean")), ("missing module", d, m)
    return mods


def code_commit():
    r = subprocess.run(["git", "log", "-1", "--format=%H", "--", "gen", "PDCert", "PDCert.lean",
                        "su2-split/su2split.py", "su2-split/builder.py"], cwd=REPO, capture_output=True, text=True)
    return r.stdout.strip()


def git_backup(name, push=True):
    files = [os.path.join("su2-split", "lean-blocks", name + ext) for ext in (".json", ".readback.txt", ".sha256")]
    files = [f for f in files if os.path.exists(os.path.join(REPO, f))]
    with git_lock:
        subprocess.run(["git", "add"] + files, cwd=REPO, check=True)
        st = subprocess.run(["git", "diff", "--cached", "--quiet"], cwd=REPO)
        if st.returncode != 0:
            subprocess.run(["git", "commit", "-q", "-m", "lean-blocks: %s" % name, "--"] + files, cwd=REPO, check=True)
        if push:
            for attempt in range(5):
                r = subprocess.run(["git", "push", "-q", "origin", "HEAD:su2-split"], cwd=REPO, capture_output=True, text=True)
                if r.returncode == 0:
                    return True
                log("push failed (attempt %d): %s" % (attempt + 1, (r.stderr or r.stdout).strip()[-300:]))
                time.sleep(30 * (attempt + 1))
            return False
    return True


def run_block(b, env, push):
    name, n, k = b["name"], b["n"], b["k"]
    st = os.path.join(STATE, name); os.makedirs(st, exist_ok=True)
    logf = os.path.join(st, "log.txt")
    d = os.path.join(CERTS, "Cert", name)
    out = os.path.join(CERTS, "build", "Cert", name)
    Mj, Lj = os.path.join(DATA, name + "_M.json"), os.path.join(DATA, name + "_link.json")
    t0 = time.time()
    rec = dict(block=name, sector=b["sector"], kind=b["kind"], types=b["ts"], spin=b["J"], n=n, k=k,
               code_commit=code_commit(), started=time.strftime("%Y-%m-%dT%H:%M:%S%z"))

    def step(tag, cmd):
        mk = os.path.join(st, "gen." + tag)
        if os.path.exists(mk):
            return
        rc, txt = sh(cmd, logf, env)
        if rc != 0:
            raise RuntimeError("step %s failed (rc %s): %s" % (tag, rc, txt[-800:]))
        open(mk, "w").write(time.strftime("%Y-%m-%d %H:%M:%S"))

    py = sys.executable
    tsj = ",".join(b["ts"])
    step("dump", [py, "gen/dump_block.py", b["kind"], tsj, str(b["J"]), Mj, Lj])
    step("chunks", [py, "-I", "gen/chunks.py", name, "--json", Mj, "--scale", "--budget", "12000", "--maxrows", "40"])
    step("mkall", [py, "-I", "gen/mkall.py", name])
    step("linkgen", [py, "-I", "gen/linkgen.py", name, Lj, Mj])
    step("bcert", [py, "-I", "gen/bcert.py", name, Lj])
    if k > 0:
        step("nullgen", [py, "-I", "gen/nullgen_kz.py", name, Lj])
    link = json.load(open(Lj))
    rec.update(rho_bits=int(link["rho"]).bit_length(), link_code_sha256=link.get("code_sha256"),
               dump_sha256={os.path.basename(p): hashlib.sha256(open(p, "rb").read()).hexdigest() for p in (Mj, Lj)})
    del link
    mods = modules_of(d)
    os.makedirs(out, exist_ok=True)
    msd = os.path.join(st, "mods"); os.makedirs(msd, exist_ok=True)
    axioms, times = {}, {}
    for m in mods:
        mk = os.path.join(msd, m + ".json")
        if os.path.exists(mk) and os.path.exists(os.path.join(out, m + ".olean")):
            r = json.load(open(mk))
        else:
            tm = os.path.join(st, "time.txt")
            cmd = ["/usr/bin/time", "-f", "%e %M", "-o", tm, "lean", "--root=" + CERTS, "-o", os.path.join(out, m + ".olean"),
                   os.path.join(d, m + ".lean")]
            p = subprocess.run(cmd, cwd=REPO, env=env, capture_output=True, text=True)
            txt = p.stdout + p.stderr
            if p.returncode != 0 or re.search(r"\berror\b", txt):
                raise RuntimeError("module %s failed (rc %s): %s" % (m, p.returncode, txt[-1500:]))
            try:
                sec, kb = open(tm).read().split()[-2:]
            except Exception:
                sec, kb = "0", "0"
            ax = [l.strip() for l in txt.splitlines() if "depends on axioms" in l]
            r = dict(sec=float(sec), mb=int(kb) // 1024, axioms=ax)
            json.dump(r, open(mk, "w"))
        times[m] = (r["sec"], r["mb"])
        for l in r["axioms"]:
            axioms[l.split("'")[1] if "'" in l else l] = l
    # the main statements and their axioms
    mains = ["Mat_posDef", "sector_statement", "B_posDef"] + (["null_statement"] if k > 0 else [])
    for th in mains:
        full = "Cert.%s.%s" % (name, th)
        line = axioms.get(full)
        if line is None or not line.endswith("depends on axioms: " + STD):
            raise RuntimeError("axioms of %s: %r" % (full, line))
    bad = [l for l in axioms.values() if "sorryAx" in l]
    if bad:
        raise RuntimeError("sorryAx in: %r" % bad[:3])
    # readback: the statements as Lean elaborates them
    rb = os.path.join(d, "Readback.lean")
    with open(rb, "w") as f:
        f.write("import Cert.%s.Link\nimport Cert.%s.BAll\n" % (name, name))
        if k > 0:
            f.write("import Cert.%s.NAll\n" % name)
        f.write("\nset_option pp.proofs false\n\n")
        for th in mains[1:]:
            f.write("#check @Cert.%s.%s\n#print axioms Cert.%s.%s\n" % (name, th, name, th))
    p = subprocess.run(["lean", "--root=" + CERTS, rb], cwd=REPO, env=env, capture_output=True, text=True)
    rbtxt = p.stdout + p.stderr
    if p.returncode != 0 or re.search(r"\berror\b", rbtxt):
        raise RuntimeError("readback failed: %s" % rbtxt[-1500:])
    for th in mains[1:]:
        if ("'Cert.%s.%s' depends on axioms: %s" % (name, th, STD)) not in rbtxt:
            raise RuntimeError("readback axioms of %s" % th)
    open(os.path.join(RES, name + ".readback.txt"), "w").write(
        "Readback of block %s (%s, spin %d): n = %d, k = %d. Statements as Lean %s elaborated them.\n\n%s"
        % (name, b["sector"], b["J"], n, k, "4.35.0", rbtxt))
    # hashes of every generated source
    lines = []
    for f in sorted(os.listdir(d)):
        if f.endswith(".lean"):
            h = hashlib.sha256(open(os.path.join(d, f), "rb").read()).hexdigest()
            lines.append("%s  Cert/%s/%s" % (h, name, f))
    open(os.path.join(RES, name + ".sha256"), "w").write("\n".join(lines) + "\n")
    rec.update(ok=True, modules=len(mods), build_seconds=round(sum(t for t, _ in times.values()), 1),
               peak_mb=max(mb for _, mb in times.values()), wall_seconds=round(time.time() - t0, 1),
               axioms={th: axioms["Cert.%s.%s" % (name, th)] for th in mains},
               finished=time.strftime("%Y-%m-%dT%H:%M:%S%z"),
               slowest=sorted(((m, t) for m, (t, _) in times.items()), key=lambda x: -x[1])[:5])
    json.dump(rec, open(os.path.join(RES, name + ".json"), "w"), indent=1)
    pushed = git_backup(name, push)
    rec_push = "pushed" if pushed else "committed, push pending"
    # clean up the block's files
    for p_ in (d, out):
        shutil.rmtree(p_, ignore_errors=True)
    for p_ in (Mj, Lj):
        if os.path.exists(p_):
            os.remove(p_)
    shutil.rmtree(st, ignore_errors=True)
    return rec, rec_push


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lanes", type=int, default=2)
    ap.add_argument("--budget-mb", type=int, default=6600)
    ap.add_argument("--no-push", action="store_true")
    ap.add_argument("--only", nargs="*")
    ap.add_argument("--max-blocks", type=int, default=0)
    ap.add_argument("--list", action="store_true")
    a = ap.parse_args()
    blocks = all_blocks()
    if a.only:
        blocks = [b for b in blocks if b["name"] in a.only]
    if a.list:
        for b in blocks:
            print(b["name"], b["n"], b["k"], "done" if result_ok(b["name"]) else "")
        return
    todo = [b for b in blocks if not result_ok(b["name"])]
    if a.max_blocks:
        todo = todo[:a.max_blocks]
    total_w = sum(b["n"] ** 3 for b in blocks)
    log("start: %d blocks, %d to do, lanes %d, budget %d MB" % (len(blocks), len(todo), a.lanes, a.budget_mb))
    env = lean_env()
    r = subprocess.run(["lake", "build", "PDCert"], cwd=REPO, env=env, capture_output=True, text=True)
    if r.returncode != 0:
        log("lake build PDCert failed: " + r.stdout[-1000:] + r.stderr[-1000:]); sys.exit(1)
    queue = list(todo)
    running = {}
    failed = {}
    state = dict(done=[], failed=failed)
    cv = threading.Condition()

    def write_status():
        done_w = sum(b["n"] ** 3 for b in blocks if result_ok(b["name"]))
        s = dict(time=time.strftime("%Y-%m-%d %H:%M:%S"), blocks=len(blocks),
                 done=sum(1 for b in blocks if result_ok(b["name"])), failed=failed,
                 running={k_: v for k_, v in running.items()}, queued=len(queue),
                 work_done_fraction=round(done_w / total_w, 4))
        json.dump(s, open(STATUS, "w"), indent=1)

    def lane(i):
        while True:
            with cv:
                while True:
                    if not queue:
                        return
                    b = queue[0]
                    need = est_mb(b["n"])
                    used = sum(est_mb(v["n"]) for v in running.values())
                    if not running or used + need <= a.budget_mb:
                        queue.pop(0)
                        running[b["name"]] = dict(n=b["n"], k=b["k"], since=time.strftime("%H:%M:%S"), lane=i)
                        write_status()
                        break
                    cv.wait(timeout=60)
            log("lane %d: start %s (n %d, k %d)" % (i, b["name"], b["n"], b["k"]))
            try:
                rec = None
                for attempt in (1, 2):
                    try:
                        rec, how = run_block(b, env, not a.no_push)
                        break
                    except Exception as e:
                        log("lane %d: %s attempt %d failed: %s" % (i, b["name"], attempt, str(e)[-600:]))
                        if attempt == 2:
                            failed[b["name"]] = str(e)[-600:]
                if rec:
                    log("lane %d: done %s: %d modules, build %.0f s, peak %d MB, wall %.0f s, %s"
                        % (i, b["name"], rec["modules"], rec["build_seconds"], rec["peak_mb"], rec["wall_seconds"], how))
            except Exception:
                log("lane %d: unexpected: %s" % (i, traceback.format_exc()[-800:]))
            with cv:
                running.pop(b["name"], None)
                write_status()
                cv.notify_all()

    threads = [threading.Thread(target=lane, args=(i,), daemon=True) for i in range(a.lanes)]
    for t in threads:
        t.start()
    for t in threads:
        t.join()
    write_status()
    log("finished: %d failed" % len(failed))


if __name__ == "__main__":
    main()
