#!/usr/bin/env python3
"""Kernel-checked Lean certificates for the seven SU(2) spin blocks of the cross-lattice (4.6.12, spin 3/2) test.

usage: CERT_ROOT=/tmp/cross-cert python3 gen/orch_cross.py [--no-push] [--only cross_j1 ...] [--keep-sources] [--list]

Adapted from gen/orch_blocks.py (the kagome spin-block run), with one lane (one Lean process at a time), the block
list of gen/dump_cross.py, records in cross-s3-2/lean-blocks/ and pushes to the branch cross-s3-2. Per block, in
increasing order of size n:
  generate: (gen/dump_cross.py, once, for all blocks) -> chunks.py -> mkall.py -> linkgen.py -> bcert.py
            -> nullgen_kz.py (if k > 0); the generators are those of the kagome run, unchanged
  build:    every module in dependency order with `lean` (one module per call), recording time and peak memory
  check:    the `#print axioms` lines of Mat_posDef, sector_statement, B_posDef, null_statement must be exactly
            [propext, Classical.choice, Quot.sound]; a Readback.lean prints the statements as Lean elaborates them
  record:   cross-s3-2/lean-blocks/<block>.json (result), .readback.txt, .sha256 (every generated source file)
  back up:  git commit and push of those three files
  clean:    delete the block's oleans (and, unless --keep-sources, its generated sources)
"""
import os, sys, json, time, subprocess, argparse, hashlib, shutil, re

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ROOT = os.environ.get("CERT_ROOT", "/tmp/cross-cert")
STD = "[propext, Classical.choice, Quot.sound]"
RES = os.path.join(REPO, "cross-s3-2", "lean-blocks")
STATE = os.path.join(ROOT, "state")
LOG = os.path.join(ROOT, "orch_cross.log")
CERTS = os.path.join(ROOT, "certs")
DATA = os.path.join(ROOT, "data")
BRANCH = "cross-s3-2"
for d_ in (RES, STATE, CERTS, os.path.join(CERTS, "Cert"), os.path.join(CERTS, "build"), DATA):
    os.makedirs(d_, exist_ok=True)


def log(msg):
    line = time.strftime("%Y-%m-%d %H:%M:%S", time.localtime()) + " " + msg
    with open(LOG, "a") as f:
        f.write(line + "\n")
    print(line, flush=True)


def result_ok(name):
    p = os.path.join(RES, name + ".json")
    if not os.path.exists(p):
        return False
    try:
        return json.load(open(p)).get("ok") is True
    except Exception:
        return False


def sh(cmd, logf, env=None):
    with open(logf, "a") as f:
        f.write("\n$ %s\n" % " ".join(cmd))
        f.flush()
        p = subprocess.run(cmd, stdout=f, stderr=subprocess.STDOUT, cwd=REPO, env=env)
    return p.returncode, open(logf).read()[-4000:]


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
    r = subprocess.run(["git", "log", "-1", "--format=%H", "--", "gen", "PDCert", "PDCert.lean"], cwd=REPO, capture_output=True, text=True)
    return r.stdout.strip()


def git_backup(name, push=True):
    files = [os.path.join("cross-s3-2", "lean-blocks", name + ext) for ext in (".json", ".readback.txt", ".sha256")]
    files = [f for f in files if os.path.exists(os.path.join(REPO, f))]
    subprocess.run(["git", "add"] + files, cwd=REPO, check=True)
    st = subprocess.run(["git", "diff", "--cached", "--quiet"], cwd=REPO)
    if st.returncode != 0:
        subprocess.run(["git", "commit", "-q", "-m", "cross-s3-2 lean-blocks: %s" % name, "--"] + files, cwd=REPO, check=True)
    if push:
        for attempt in range(5):
            r = subprocess.run(["git", "push", "-q", "origin", "HEAD:" + BRANCH], cwd=REPO, capture_output=True, text=True)
            if r.returncode == 0:
                return True
            log("push failed (attempt %d): %s" % (attempt + 1, (r.stderr or r.stdout).strip()[-300:]))
            time.sleep(20 * (attempt + 1))
        return False
    return True


def run_block(b, env, push, keep):
    name, n, k = b["name"], b["n"], b["k"]
    st = os.path.join(STATE, name); os.makedirs(st, exist_ok=True)
    logf = os.path.join(st, "log.txt")
    d = os.path.join(CERTS, "Cert", name)
    out = os.path.join(CERTS, "build", "Cert", name)
    Mj, Lj = os.path.join(DATA, name + "_M.json"), os.path.join(DATA, name + "_link.json")
    t0 = time.time()
    rec = dict(block=name, item="cross-s3/2", lattice="cross 4.6.12, spin 3/2", spin=b["J"], n=n, k=k,
               q="%d/%d" % tuple(b["q"]), code_commit=code_commit(), started=time.strftime("%Y-%m-%dT%H:%M:%S%z"))

    def step(tag, cmd):
        mk = os.path.join(st, "gen." + tag)
        if os.path.exists(mk):
            return
        rc, txt = sh(cmd, logf, env)
        if rc != 0:
            raise RuntimeError("step %s failed (rc %s): %s" % (tag, rc, txt[-800:]))
        open(mk, "w").write(time.strftime("%Y-%m-%d %H:%M:%S"))

    py = sys.executable
    step("chunks", [py, "-I", "gen/chunks.py", name, "--json", Mj, "--scale", "--budget", "12000", "--maxrows", "40"])
    step("mkall", [py, "-I", "gen/mkall.py", name])
    step("linkgen", [py, "-I", "gen/linkgen.py", name, Lj, Mj])
    step("bcert", [py, "-I", "gen/bcert.py", name, Lj])
    if k > 0:
        step("nullgen", [py, "-I", "gen/nullgen_kz.py", name, Lj])
    rec.update(dump_sha256={os.path.basename(p): hashlib.sha256(open(p, "rb").read()).hexdigest() for p in (Mj, Lj)})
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
            ax = [l.strip() for l in txt.splitlines() if "depends on axioms" in l or "does not depend on any axioms" in l]
            r = dict(sec=float(sec), mb=int(kb) // 1024, axioms=ax)
            json.dump(r, open(mk, "w"))
        times[m] = (r["sec"], r["mb"])
        for l in r["axioms"]:
            axioms[l.split("'")[1] if "'" in l else l] = l
    mains = ["Mat_posDef", "sector_statement", "B_posDef"] + (["null_statement"] if k > 0 else [])
    for th in mains:
        full = "Cert.%s.%s" % (name, th)
        line = axioms.get(full)
        if line is None or not line.endswith("depends on axioms: " + STD):
            raise RuntimeError("axioms of %s: %r" % (full, line))
    bad = [l for l in axioms.values() if "sorryAx" in l]
    if bad:
        raise RuntimeError("sorryAx in: %r" % bad[:3])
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
        "Readback of block %s (cross lattice 4.6.12, spin 3/2; SU(2) spin J = %d; q = %d/%d): n = %d, k = %d. "
        "Statements as Lean %s elaborated them.\n\n%s" % (name, b["J"], b["q"][0], b["q"][1], n, k, "4.35.0", rbtxt))
    lines = []
    for f in sorted(os.listdir(d)):
        if f.endswith(".lean"):
            h = hashlib.sha256(open(os.path.join(d, f), "rb").read()).hexdigest()
            lines.append("%s  Cert/%s/%s" % (h, name, f))
    open(os.path.join(RES, name + ".sha256"), "w").write("\n".join(lines) + "\n")
    src_bytes = sum(os.path.getsize(os.path.join(d, f)) for f in os.listdir(d) if f.endswith(".lean"))
    rec.update(ok=True, modules=len(mods), lean_source_bytes=src_bytes, build_seconds=round(sum(t for t, _ in times.values()), 1),
               peak_mb=max(mb for _, mb in times.values()), wall_seconds=round(time.time() - t0, 1),
               axioms={th: axioms["Cert.%s.%s" % (name, th)] for th in mains},
               finished=time.strftime("%Y-%m-%dT%H:%M:%S%z"),
               slowest=sorted(((m, t) for m, (t, _) in times.items()), key=lambda x: -x[1])[:5])
    json.dump(rec, open(os.path.join(RES, name + ".json"), "w"), indent=1)
    pushed = git_backup(name, push)
    shutil.rmtree(out, ignore_errors=True)
    if not keep:
        shutil.rmtree(d, ignore_errors=True)
    shutil.rmtree(st, ignore_errors=True)
    return rec, ("pushed" if pushed else "committed, push pending")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--no-push", action="store_true")
    ap.add_argument("--only", nargs="*")
    ap.add_argument("--keep-sources", action="store_true")
    ap.add_argument("--list", action="store_true")
    a = ap.parse_args()
    summ = os.path.join(DATA, "cross_blocks.json")
    if not os.path.exists(summ):
        subprocess.run([sys.executable, "-I", "gen/dump_cross.py", DATA], cwd=REPO, check=True)
    S = json.load(open(summ))
    blocks = sorted((dict(name=nm, J=r["J"], n=r["n"], k=r["k"], q=S["q"]) for nm, r in S["blocks"].items()),
                    key=lambda b: (b["n"], b["name"]))
    if a.only:
        blocks = [b for b in blocks if b["name"] in a.only]
    if a.list:
        for b in blocks:
            print(b["name"], b["n"], b["k"], "done" if result_ok(b["name"]) else "")
        return
    env = lean_env()
    r = subprocess.run(["lake", "build", "PDCert"], cwd=REPO, env=env, capture_output=True, text=True)
    if r.returncode != 0:
        log("lake build PDCert failed: " + r.stdout[-1000:] + r.stderr[-1000:]); sys.exit(1)
    todo = [b for b in blocks if not result_ok(b["name"])]
    log("start: %d blocks, %d to do" % (len(blocks), len(todo)))
    failed = {}
    for b in todo:
        log("start %s (n %d, k %d)" % (b["name"], b["n"], b["k"]))
        for attempt in (1, 2):
            try:
                rec, how = run_block(b, env, not a.no_push, a.keep_sources)
                log("done %s: %d modules, build %.0f s, peak %d MB, wall %.0f s, %s"
                    % (b["name"], rec["modules"], rec["build_seconds"], rec["peak_mb"], rec["wall_seconds"], how))
                break
            except Exception as e:
                log("%s attempt %d failed: %s" % (b["name"], attempt, str(e)[-800:]))
                if attempt == 2:
                    failed[b["name"]] = str(e)[-800:]
    log("finished: %d failed %s" % (len(failed), list(failed)))


if __name__ == "__main__":
    main()
