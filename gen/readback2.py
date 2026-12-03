#!/usr/bin/env python3
"""Fresh-process read-back of the kernel-checked statements.

For each of the 28 sectors: sector_statement, B_posDef and null_statement are restated with the numbers read
from the builder's link dump (n, k, rho, q, J) and must be accepted as exact types; their axioms must be the
standard ones. For the 4 block tests: block_statement likewise. Writes v2/verify_readback2.txt.
usage: readback2.py [sector-or-block ...]
"""
import os, sys, json, re, subprocess, importlib.util
sys.set_int_max_str_digits(0)
ROOT = "/home/claude/lean7-sectors"
spec = importlib.util.spec_from_file_location("orch", ROOT + "/gen/orch.py")
o = importlib.util.module_from_spec(spec); spec.loader.exec_module(o)
STD = {"[propext, Classical.choice, Quot.sound]", "[propext, Quot.sound]", "[propext]", "[propext, Classical.choice]"}
ENV = dict(os.environ, PATH="/home/claude/leantc/lean-4.35.0-linux/bin:" + os.environ["PATH"],
           LEAN_PATH=ROOT + "/.lake/build/lib/lean:" + ROOT + "/certs/build")
os.makedirs(ROOT + "/certs/Cert/xt", exist_ok=True)

def run_lean(src, tag):
    p = ROOT + "/certs/Cert/xt/RB_%s.lean" % tag
    open(p, "w").write(src)
    r = subprocess.run(["lean", p], capture_output=True, text=True, env=ENV, cwd=ROOT + "/certs")
    return r.returncode, r.stdout + r.stderr

def axioms(out, name):
    m = re.search(r"'%s' depends on axioms: (\[[^\]]*\])" % re.escape(name), out)
    return m.group(1) if m else ("none" if ("'%s' does not depend on any axioms" % name) in out else "?")

rows = []
want = sys.argv[1:]
for s in o.SECTORS:
    label, kind, types, n, k, run = s
    name = o.lname(label); pd = o.PILOT.get(label, name)
    if want and pd not in want and name not in want:
        continue
    L = json.load(open("%s/%s_link.json" % (o.DATA, name)))
    assert L["n"] == n and L["k"] == k
    rho, qn, qd, t2n, t2d = L["rho"], L["qn"], L["qd"], L["t2n"], L["t2d"]
    tq, tc, kap = t2d * qn * rho, t2d * qd, qd * rho * t2n
    ns = "Cert.%s" % pd
    src = ("import %s.Link\nimport %s.BAll\nimport %s.NAll\n\nopen PDCert PDCert.SoundS PDCert.Link PDCert.Null\n\n"
           "example : ∃ Y : Nat → Nat → Int, PosDefZ (fun i j => (%d : Int) * symOf %s.Bz i j - (%d : Int) * symOf %s.Cz i j\n"
           "    + (%d : Int) * sumTo (fun l => Y i l * Y j l) %d) %d := %s.sector_statement\n\n"
           "example : PosDefZ (symOf %s.Bz) %d := %s.B_posDef\n\n"
           "example : suppOK %d %d %s.nvE = true ∧ ∀ i, i < %d → ∀ m, m < %d →\n"
           "    esum m (fun j => (%d : Int) * symOf %s.Bz i j - symOf %s.Cz i j) %s.nvE = 0 := %s.null_statement\n\n"
           "#print axioms %s.sector_statement\n#print axioms %s.B_posDef\n#print axioms %s.null_statement\n"
           % (ns, ns, ns, tq, ns, tc, ns, kap, k, n, ns, ns, n, ns, n, k, ns, n, k, rho, ns, ns, ns, ns, ns, ns, ns))
    rc, out = run_lean(src, pd)
    ax = [axioms(out, "%s.%s" % (ns, t)) for t in ("sector_statement", "B_posDef", "null_statement")]
    errs = len(re.findall(r"\berror\b", out))
    ok = rc == 0 and errs == 0 and all(a in STD for a in ax)
    rows.append("%-12s %-3s n=%-5d k=%-4d Lean: %-18s q=%d/%d  statements match: %s  axioms: %s | %s | %s  -> %s"
                % (label, run, n, k, ns, qn, qd, rc == 0 and errs == 0, ax[0], ax[1], ax[2], "OK" if ok else "FAIL"))
    print(rows[-1], flush=True)
    if not ok:
        print(out[-1500:])

for pd, t in (("b141s", "mmm"), ("b252s", "pmm"), ("b462s", "ppm"), ("b856s", "ppp")):
    if want and pd not in want:
        continue
    L = json.load(open("%s/block_%s_link.json" % (o.DATA, t)))
    n, k, rho, qn, qd, t2n, t2d = L["n"], L["k"], L["rho"], L["qn"], L["qd"], L["t2n"], L["t2d"]
    tq, tc, kap = t2d * qn * rho, t2d * qd, qd * rho * t2n
    ns = "Cert.%s" % pd
    src = ("import %s.Link\n\nopen PDCert PDCert.SoundS PDCert.Link\n\n"
           "example : ∃ Y : Nat → Nat → Int, PosDefZ (fun i j => (%d : Int) * symOf %s.Bz i j - (%d : Int) * symOf %s.Cz i j\n"
           "    + (%d : Int) * sumTo (fun l => Y i l * Y j l) %d) %d := %s.block_statement\n\n"
           "#print axioms %s.block_statement\n" % (ns, tq, ns, tc, ns, kap, k, n, ns, ns))
    rc, out = run_lean(src, pd)
    ax = axioms(out, "%s.block_statement" % ns)
    errs = len(re.findall(r"\berror\b", out))
    ok = rc == 0 and errs == 0 and ax in STD
    rows.append("block %-6s   n=%-5d k=%-4d Lean: %-18s q=%d/%d  statement matches: %s  axioms: %s  -> %s"
                % (t, n, k, ns, qn, qd, rc == 0 and errs == 0, ax, "OK" if ok else "FAIL"))
    print(rows[-1], flush=True)
    if not ok:
        print(out[-1500:])

nok = sum(1 for r in rows if r.endswith("OK"))
rows.append("ALL %d OK %d" % (len(rows), nok))
print(rows[-1])
if not want:
    open(ROOT + "/v2/verify_readback2.txt", "w").write("\n".join(rows) + "\n")
