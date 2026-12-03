#!/usr/bin/env python3
"""Run the key-wise null-vector certificates for the 28 sectors (gen/nullgen2.py, then NV, NData, NS<c>,
NT<c>, NCh, NK<g>, NAll), reusing the scheduler of gen/orch.py (markers in v2/state/, memory budget).
Set ORCH_BUDGET (MB) when another batch runs alongside."""
import os, glob, json, importlib.util
spec = importlib.util.spec_from_file_location("orch", os.path.join(os.path.dirname(os.path.abspath(__file__)), "orch.py"))
o = importlib.util.module_from_spec(spec); spec.loader.exec_module(o)

AX1 = ("depends on axioms: [propext]", "does not depend on any axioms")

def expand_null(name, pd, s, prio):
    d = "%s/certs/Cert/%s" % (o.ROOT, pd)
    info = json.load(open(d + "/null_info.json"))
    C, G = len(info["chunks"]), info["groups"]
    n = s[3]
    # per-chunk sizes for the memory estimates
    with o.lock:
        o.compile_task(pd, "NV", prio, [pd + "/ngen"], 700)
        o.compile_task(pd, "NData", prio, [pd + "/ngen"], 800)
        for c in range(C):
            mb = os.path.getsize("%s/NS%d.lean" % (d, c)) / 1e6
            o.compile_task(pd, "NS%d" % c, prio, [pd + "/ngen"], 600 + 300 * mb)
            o.compile_task(pd, "NT%d" % c, prio, [pd + "/NS%d" % c, pd + "/NData"], 900 + 350 * mb, need=AX1)
        o.compile_task(pd, "NCh", prio, ["%s/NS%d" % (pd, c) for c in range(C)], 700)
        for g in range(G):
            o.compile_task(pd, "NK%d" % g, prio, [pd + "/NCh", pd + "/NData", pd + "/NV"], 900 + 900 * o.sq(n), tlim=5400, need=AX1)
        o.compile_task(pd, "NAll", prio, ["%s/NT%d" % (pd, c) for c in range(C)] + ["%s/NK%d" % (pd, g) for g in range(G)],
                       900 + 600 * o.sq(n), tlim=5400, need=o.STD)

def make_null(name, pd, s, prio):
    n = s[3]
    def gen(t):
        rc, txt = o.sh(["python3", "-I", o.ROOT + "/gen/nullgen2.py", pd, "%s/%s_link.json" % (o.DATA, name)],
                       "%s/%s_nullgen2.log" % (o.LOGS, name), t["lim"], t["tlim"])
        ok = rc == 0 and "NULLGEN2_OK" in txt
        o.summary(pd, "nullgen2", rc, txt, "ok" if ok else "FAIL")
        if ok:
            expand_null(name, pd, s, prio)
        return ok, txt
    o.add(pd + "/ngen", prio, [], 400 + 800 * o.sq(n), gen, tlim=3600)
    if (pd + "/ngen") in o.done:
        expand_null(name, pd, s, prio)

def main():
    order = sorted(o.SECTORS, key=lambda s: s[3])
    for rank, s in enumerate(order):
        name = o.lname(s[0]); pd = o.PILOT.get(s[0], name)
        make_null(name, pd, s, rank)
    o.log("orch_n start: %d tasks, %d already done" % (len(o.tasks), len(o.done)))
    ths = [o.threading.Thread(target=o.worker) for _ in range(o.WORKERS)]
    for th in ths: th.start()
    for th in ths: th.join()
    o.log("orch_n finished: %d done, %d failed" % (len(o.done), len(o.failed)))

if __name__ == "__main__":
    main()
