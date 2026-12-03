#!/usr/bin/env python3
"""Run the B ≻ 0 certificates for the 28 sectors (gen/bcert.py, then BV, BD<k>, BC<k>, BAll),
reusing the scheduler of gen/orch.py (markers in v2/state/, two workers, memory budget)."""
import os, glob, importlib.util
spec = importlib.util.spec_from_file_location("orch", os.path.join(os.path.dirname(os.path.abspath(__file__)), "orch.py"))
o = importlib.util.module_from_spec(spec); spec.loader.exec_module(o)

def make_b(name, pd, s, prio):
    n = s[3]
    K = len(glob.glob("%s/certs/Cert/%s/C*.lean" % (o.ROOT, pd)))
    def gen(t):
        rc, txt = o.sh(["python3", "-I", o.ROOT + "/gen/bcert.py", pd, "%s/%s_link.json" % (o.DATA, name)],
                       "%s/%s_bcert.log" % (o.LOGS, name), t["lim"], t["tlim"])
        ok = rc == 0 and "BCERT_OK" in txt
        o.summary(pd, "bcert", rc, txt, "ok" if ok else "FAIL")
        return ok, txt
    o.add(pd + "/bcert", prio, [], 600 + 2500 * o.sq(n), gen, tlim=5400)
    o.compile_task(pd, "BV", prio, [pd + "/bcert"], 900)
    for k in range(K):
        o.compile_task(pd, "BD%d" % k, prio, [pd + "/bcert"], 700)
        o.compile_task(pd, "BC%d" % k, prio, [pd + "/BV", "%s/BD%d" % (pd, k)], 600 + 2500 * o.sq(n),
                       need=("does not depend on any axioms",))
    o.compile_task(pd, "BAll", prio, ["%s/BC%d" % (pd, k) for k in range(K)], 700 + 2000 * o.sq(n), tlim=5400, need=o.STD)

def main():
    order = sorted(o.SECTORS, key=lambda s: -s[3])
    for rank, s in enumerate(order):
        name = o.lname(s[0]); pd = o.PILOT.get(s[0], name)
        make_b(name, pd, s, rank)
    o.log("orch_b start: %d tasks, %d already done" % (len(o.tasks), len(o.done)))
    ths = [o.threading.Thread(target=o.worker) for _ in range(o.WORKERS)]
    for th in ths: th.start()
    for th in ths: th.join()
    o.log("orch_b finished: %d done, %d failed" % (len(o.done), len(o.failed)))

if __name__ == "__main__":
    main()
