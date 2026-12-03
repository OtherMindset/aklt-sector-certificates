#!/usr/bin/env python3
"""Orchestrate kernel-checked PD certificates for the 28 route-E sectors (v2 of the class paper).

Per sector: dump (exact builder -> M.json + link.json) -> gen (chunks.py --scale) -> compile V, D_k, C_k
-> mkall.py -> compile All (theorem Mat_posDef, standard axioms only).
Resumable: every finished step leaves a marker in v2/state/. Two workers (two cores) under a memory budget.
"""
import os, sys, json, time, subprocess, threading, re, glob

ROOT = "/home/claude/lean7-sectors"
V2 = ROOT + "/v2"
DATA = V2 + "/data"; LOGS = V2 + "/logs"; STATE = V2 + "/state"
for d in (DATA, LOGS, STATE, ROOT + "/certs/logs"):
    os.makedirs(d, exist_ok=True)
LEANBIN = "/home/claude/leantc/lean-4.35.0-linux/bin"
ENV = dict(os.environ, PATH=LEANBIN + ":" + os.environ["PATH"],
           LEAN_PATH=ROOT + "/.lake/build/lib/lean:" + ROOT + "/certs/build")
BUDGET = int(os.environ.get("ORCH_BUDGET", "5100"))      # MB for concurrently running tasks (cgroup limit is 6 GiB; leaves room for other work)
WORKERS = 2

# (label as in the paper's Appendix B, kind, types, n, k, run)
SECTORS = [
    ("(mp,pm)|mp", "triple", "mp,pm,mp", 824, 84, "E2"),
    ("pm-pp", "pair", "pm,pp", 1438, 137, "E4"),
    ("(mm,pm)|mp", "triple", "mm,pm,mp", 443, 46, "E1"),
    ("pp-mp", "pair", "pp,mp", 575, 58, "E1"),
    ("mm-pp", "pair", "mm,pp", 332, 33, "E1"),
    ("(mm,mm)|pm", "triple", "mm,mm,pm", 292, 25, "E1"),
    ("(mm,pm)|x", "triple", "mm,pm,x", 1438, 130, "E7"),
    ("pm-pm", "pair", "pm,pm", 1258, 105, "E3"),
    ("(mm,pm)|pp", "triple", "mm,pm,pp", 1438, 137, "E6"),
    ("pm-mp", "pair", "pm,mp", 443, 46, "E1"),
    ("(mp,mp)|mp", "triple", "mp,mp,mp", 358, 38, "E1"),
    ("mm-pm", "pair", "mm,pm", 292, 25, "E1"),
    ("(mp,pp)|mp", "triple", "mp,pp,mp", 1084, 112, "E2"),
    ("(mm,mp)|mp", "triple", "mm,mp,mp", 194, 20, "E1"),
    ("pm-x", "pair", "pm,x", 1438, 130, "E5"),
    ("(mm,pp)|mp", "triple", "mm,pp,mp", 575, 58, "E1"),
    ("(mp,x)|mp", "triple", "mp,x,mp", 1018, 104, "E2"),
    ("mp-mp", "pair", "mp,mp", 194, 20, "E1"),
    ("(mm,mm)|mp", "triple", "mm,mm,mp", 109, 12, "E1"),
    ("mm-mp", "pair", "mm,mp", 109, 12, "E1"),
    ("(mm,mm)|pp", "triple", "mm,mm,pp", 332, 33, "E1"),
    ("(mm,x)|mp", "triple", "mm,x,mp", 552, 58, "E1"),
    ("x-mp", "pair", "x,mp", 552, 58, "E1"),
    ("mm-mm", "pair", "mm,mm", 83, 7, "E1"),
    ("(mm,mm)|mm", "triple", "mm,mm,mm", 83, 7, "E1"),
    ("mm-x", "pair", "mm,x", 342, 32, "E1"),
    ("(mm,mm)|x", "triple", "mm,mm,x", 342, 32, "E1"),
    ("(mm,pm)|pm", "triple", "mm,pm,pm", 1258, 105, "E3"),
]
# Built in the 2 Dec pilot (certs/Cert/e83s, certs/Cert/e1438); here they get only the link dump.
PILOT = {"mm-mm": "e83s", "pm-pp": "e1438"}

def lname(label):
    if "|" in label:
        a, b = label.strip("(").split(")|"); t1, t2 = a.split(",")
        return "t_%s_%s_%s" % (t1, t2, b)
    a, b = label.split("-"); return "p_%s_%s" % (a, b)

lock = threading.Lock()
used = 0
running = {}
tasks = []      # dicts: id, prio, deps, est, lim, tlim, kind, sector, ...
done = set(); failed = {}

def mark(tid):
    open(os.path.join(STATE, tid.replace("/", "__")), "w").write(time.strftime("%Y-%m-%d %H:%M:%S UTC", time.gmtime()))

def is_marked(tid):
    return os.path.exists(os.path.join(STATE, tid.replace("/", "__")))

def log(msg):
    line = time.strftime("%H:%M:%S", time.gmtime()) + " " + msg
    with open(V2 + "/progress.log", "a") as f: f.write(line + "\n")

def sq(n): return (n / 1438.0) ** 2

def add(tid, prio, deps, est, run, lim=None, tlim=3600):
    t = dict(id=tid, prio=prio, deps=set(deps), est=int(est), run=run, lim=lim or min(5600, max(2500, int(est * 1.5))), tlim=tlim, tries=0)
    if is_marked(tid): done.add(tid)
    tasks.append(t)

def sh(cmd, logf, lim, tlim, cwd=None):
    full = ["python3", ROOT + "/gen/watch.py", str(lim), str(tlim), "/usr/bin/time", "-v"] + cmd
    with open(logf, "w") as f:
        p = subprocess.run(full, stdout=f, stderr=subprocess.STDOUT, cwd=cwd or "/tmp", env=ENV)
    txt = open(logf, errors="replace").read()
    return p.returncode, txt

def stats(txt):
    u = re.search(r"User time \(seconds\): ([\d.]+)", txt); r = re.search(r"Maximum resident set size \(kbytes\): (\d+)", txt)
    return (float(u.group(1)) if u else -1, int(r.group(1)) // 1024 if r else -1)

def summary(sector, step, rc, txt, extra=""):
    u, r = stats(txt)
    with open(V2 + "/summary.tsv", "a") as f:
        f.write("%s\t%s\tuser=%.1fs\tmaxrss=%dMB\texit=%s\t%s\n" % (sector, step, u, r, rc, extra))

def make_dump(name, s, prio):
    label, kind, types, n, k, run = s
    Mj, Lj = "%s/%s_M.json" % (DATA, name), "%s/%s_link.json" % (DATA, name)
    def go(t):
        rc, txt = sh(["python3", "-I", ROOT + "/gen/dump_sector2.py", kind, types, Mj, Lj, str(n), str(k)],
                     "%s/%s_dump.log" % (LOGS, name), t["lim"], t["tlim"])
        ok = rc == 0 and "DUMP_OK" in txt
        summary(name, "dump", rc, txt, "ok" if ok else "FAIL")
        return ok, txt
    add(name + "/dump", prio, [], 400 + 2600 * sq(n), go, tlim=5400)

def make_pilot_check(name, s, prio, pilot):
    # compare the new dump's M with the pilot's input matrix
    def go(t):
        src = {"e83s": ROOT + "/real/sect/s_mm_mm.json", "e1438": ROOT + "/real/sect/s_pm_pp.json"}[pilot]
        code = ("import json,sys;sys.set_int_max_str_digits(0);a=json.load(open(%r))['M'];b=json.load(open(%r))['M'];"
                "print('SAME' if a==b else 'DIFFERENT')") % ("%s/%s_M.json" % (DATA, name), src)
        rc, txt = sh(["python3", "-I", "-c", code], "%s/%s_pilotcmp.log" % (LOGS, name), t["lim"], 1800)
        ok = rc == 0 and "SAME" in txt
        summary(name, "pilot-compare(%s)" % pilot, rc, txt, "same M" if ok else "FAIL")
        return ok, txt
    add(name + "/pilotcmp", prio, [name + "/dump"], 300 + 2200 * sq(s[3]), go)

def make_gen(name, s, prio):
    n = s[3]
    def go(t):
        rc, txt = sh(["python3", "-I", ROOT + "/gen/chunks.py", name, "--json", "%s/%s_M.json" % (DATA, name),
                      "--scale", "--budget", "12000", "--maxrows", "40"], "%s/%s_gen.log" % (LOGS, name), t["lim"], t["tlim"])
        ok = rc == 0 and "name=%s" % name in txt
        summary(name, "gen", rc, txt, "ok" if ok else "FAIL")
        if ok:
            expand_build(name, s, prio)
        return ok, txt
    add(name + "/gen", prio, [name + "/dump"], 600 + 3000 * sq(n), go, tlim=5400)

def compile_task(name, mod, prio, deps, est, tlim=1800, need=None):
    def go(t):
        d = ROOT + "/certs"
        os.makedirs("%s/build/Cert/%s" % (d, name), exist_ok=True)
        logf = "%s/logs/%s_%s.log" % (d, name, mod)
        rc, txt = sh(["lean", "-o", "build/Cert/%s/%s.olean" % (name, mod), "Cert/%s/%s.lean" % (name, mod)], logf, t["lim"], t["tlim"], cwd=d)
        ax = re.search(r"depends on axioms.*|does not depend on any axioms", txt)
        errs = len(re.findall(r"\berror\b", txt))
        ok = rc == 0 and errs == 0 and (need is None or (ax is not None and ax.group(0) in need))
        summary(name, mod, rc, txt, (ax.group(0) if ax else "") + ("" if ok else " FAIL"))
        return ok, txt
    add("%s/%s" % (name, mod), prio, deps, est, go, tlim=tlim)

STD = ("depends on axioms: [propext, Classical.choice, Quot.sound]", "depends on axioms: [propext, Quot.sound]",
       "depends on axioms: [propext]", "does not depend on any axioms")

def expand_build(name, s, prio):
    n = s[3]
    d = "%s/certs/Cert/%s" % (ROOT, name)
    K = len(glob.glob(d + "/C*.lean"))
    with lock:
        compile_task(name, "V", prio, [name + "/gen"], 900)
        for k in range(K):
            compile_task(name, "D%d" % k, prio, [name + "/gen"], 800)
            compile_task(name, "C%d" % k, prio, [name + "/V", "%s/D%d" % (name, k)], 600 + 3400 * sq(n), need=("does not depend on any axioms",))
        def mk(t):
            rc, txt = sh(["python3", "-I", ROOT + "/gen/mkall.py", name], "%s/%s_mkall.log" % (LOGS, name), t["lim"], 1800)
            ok = rc == 0 and "wrote" in txt
            summary(name, "mkall", rc, txt, "ok" if ok else "FAIL")
            return ok, txt
        add(name + "/mkall", prio, ["%s/C%d" % (name, k) for k in range(K)], 600, mk)
        compile_task(name, "All", prio, [name + "/mkall"], 700 + 3400 * sq(n), tlim=5400, need=STD)
    expand_link(name, name, s, prio, name + "/All", K)

def expand_link(name, pd, s, prio, dep, K):
    """Link stage: linkgen.py (exact pre-check + Lean data), then LV, L_k, K_k, Link in certs/Cert/<pd>."""
    n = s[3]
    with lock:
        def lg(t):
            rc, txt = sh(["python3", "-I", ROOT + "/gen/linkgen.py", pd, "%s/%s_link.json" % (DATA, name), "%s/%s_M.json" % (DATA, name)],
                         "%s/%s_linkgen.log" % (LOGS, name), t["lim"], t["tlim"])
            ok = rc == 0 and "LINKGEN_OK" in txt
            summary(name, "linkgen", rc, txt, "ok" if ok else "FAIL")
            return ok, txt
        add(name + "/linkgen", prio, [dep, name + "/dump"], 700 + 3000 * sq(n), lg, tlim=5400)
        compile_task(pd, "LV", prio, [name + "/linkgen"], 800)
        for k in range(K):
            compile_task(pd, "L%d" % k, prio, [name + "/linkgen"], 800)
            compile_task(pd, "K%d" % k, prio, [pd + "/LV", "%s/L%d" % (pd, k)], 700 + 2000 * sq(n), need=STD)
        compile_task(pd, "Link", prio, ["%s/K%d" % (pd, k) for k in range(K)], 700 + 3000 * sq(n), tlim=5400, need=STD)

def worker():
    global used
    while True:
        with lock:
            pending = [t for t in tasks if t["id"] not in done and t["id"] not in running and t["id"] not in failed]
            if not pending and not running:
                return
            ready = [t for t in pending if t["deps"] <= done]
            if not ready and not running:
                return      # what is left waits on a failed step
            ready.sort(key=lambda t: t["prio"])
            pick = None
            for t in ready:
                if used + t["est"] <= BUDGET or not running:
                    pick = t; break
            if pick is not None:
                running[pick["id"]] = pick; used += pick["est"]
        if pick is None:
            time.sleep(2); continue
        t0 = time.time(); pick["tries"] += 1
        log("start %s (est %d MB, try %d)" % (pick["id"], pick["est"], pick["tries"]))
        try:
            ok, txt = pick["run"](pick)
        except Exception as e:
            ok, txt = False, "EXCEPTION %r" % e
        with lock:
            del running[pick["id"]]; used -= pick["est"]
            if ok:
                done.add(pick["id"]); mark(pick["id"])
                log("done  %s in %.0fs" % (pick["id"], time.time() - t0))
            elif "WATCHDOG_KILLED MEMLIMIT" in txt and pick["tries"] < 2:
                pick["est"] = BUDGET; pick["lim"] = 5600
                log("retry %s alone (memory)" % pick["id"])
            else:
                failed[pick["id"]] = txt[-2000:]
                log("FAIL  %s: %s" % (pick["id"], txt[-300:].replace("\n", " | ")))
        write_status()

def write_status():
    with lock:
        lines = ["# v2 sector certificates: status", "", "Updated %s" % time.strftime("%Y-%m-%d %H:%M UTC", time.gmtime()), "",
                 "| Sector | n | k | Run | Lean name | Steps done | Status |", "|---|---|---|---|---|---|---|"]
        for s in SECTORS:
            name = lname(s[0]); pdn0 = PILOT.get(s[0], name)
            mine = [t for t in tasks if t["id"].startswith(name + "/") or (pdn0 != name and t["id"].startswith(pdn0 + "/"))]
            nd = sum(1 for t in mine if t["id"] in done); nf = [t["id"] for t in mine if t["id"] in failed]
            allok = (name + "/All") in done or (name + "/pilotcmp") in done
            pdn = PILOT.get(s[0], name)
            linked = (pdn + "/Link") in done
            st = "FAILED: " + ", ".join(nf) if nf else ("certified and linked (sector_statement)" if linked else "certified (Mat_posDef)" if (name + "/All") in done else
                 ("pilot cert (%s); link dump same M" % PILOT[s[0]] if allok else ("running" if any(t["id"] in running for t in mine) else "queued")))
            lines.append("| %s | %d | %d | %s | %s | %d/%d | %s |" % (s[0], s[3], s[4], s[5], name, nd, len(mine), st))
        open(V2 + "/STATUS.md", "w").write("\n".join(lines) + "\n")

def main():
    order = sorted(SECTORS, key=lambda s: -s[3])
    for rank, s in enumerate(order):
        name = lname(s[0])
        make_dump(name, s, rank)
        if s[0] in PILOT:
            make_pilot_check(name, s, rank, PILOT[s[0]])
            pd = PILOT[s[0]]
            expand_link(name, pd, s, rank, name + "/pilotcmp", len(glob.glob("%s/certs/Cert/%s/C*.lean" % (ROOT, pd))))
        else:
            make_gen(name, s, rank)
            if (name + "/gen") in done:
                expand_build(name, s, rank)
    log("orchestrator start: %d tasks, %d already done" % (len(tasks), len(done)))
    write_status()
    ths = [threading.Thread(target=worker) for _ in range(WORKERS)]
    for th in ths: th.start()
    for th in ths: th.join()
    write_status()
    log("orchestrator finished: %d done, %d failed" % (len(done), len(failed)))

if __name__ == "__main__":
    main()
