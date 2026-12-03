#!/usr/bin/env python3
"""Per-sector summary of all kernel-checked theorems: Mat_posDef/sector_statement (certificate and link),
B_posDef and null_statement, with CPU time, peak memory and source size; and the four block tests.
Reads v2/summary.tsv, the build logs and v2/logs/null_e1438_test.log (the first, hand-run e1438 modules)."""
import os, re, glob, json, sys, importlib.util
spec = importlib.util.spec_from_file_location("orch", os.path.join(os.path.dirname(os.path.abspath(__file__)), "orch.py"))
o = importlib.util.module_from_spec(spec); spec.loader.exec_module(o)
ROOT = o.ROOT
summ = {}
for line in open(ROOT + "/v2/summary.tsv"):
    f = line.rstrip("\n").split("\t")
    if len(f) >= 5:
        summ[(f[0], f[1])] = f
# hand-run test build of e1438 (wall seconds and KB, from /usr/bin/time -f "%e s %M KB")
for line in open(ROOT + "/v2/logs/null_e1438_test.log"):
    m = re.match(r"\S+ (\S+) ([\d.]+) s (\d+) KB", line)
    if m and ("e1438", m.group(1)) not in summ:
        summ[("e1438", m.group(1))] = ["e1438", m.group(1), "user=%ss" % m.group(2), "maxrss=%dMB" % (int(m.group(3)) // 1024), "exit=0"]

def stat(pd, mod):
    f = summ.get((pd, mod))
    if not f: return None
    return float(f[2].split("=")[1].rstrip("s")), int(f[3].split("=")[1].rstrip("MB"))

def axioms(pd, mod):
    cands = [q for q in glob.glob("%s/certs/logs/%s_%s*.log" % (ROOT, pd, mod)) if re.search(r"_%s\d?\.log$" % mod, q)]
    if not cands: return ""
    p = max(cands, key=os.path.getmtime)
    m = re.findall(r"'[^']+' (?:depends on axioms: \[[^\]]*\]|does not depend on any axioms)", open(p, errors="replace").read())
    return m[-1] if m else ""

def short(a):
    return "std" if "propext, Classical.choice, Quot.sound" in a else ("none" if "does not depend" in a else (a or "—"))

def group(pd, mods):
    cpu = sum((stat(pd, m) or (0, 0))[0] for m in mods)
    mem = max([(stat(pd, m) or (0, 0))[1] for m in mods] or [0])
    return cpu, mem

def cnt(d, pre):
    return len([p for p in glob.glob("%s/%s[0-9]*.lean" % (d, pre))])

rows = []; tot = [0, 0, 0, 0]; size_tot = [0, 0, 0]
for s in sorted(o.SECTORS, key=lambda s: (s[5], s[3])):
    label, kind, types, n, k, run = s
    name = o.lname(label); pd = o.PILOT.get(label, name)
    d = "%s/certs/Cert/%s" % (ROOT, pd)
    K, KB, NS, NK = cnt(d, "C"), cnt(d, "BC"), cnt(d, "NS"), cnt(d, "NK")
    pd_cpu, pd_mem = group(pd, ["V", "All"] + ["D%d" % c for c in range(K)] + ["C%d" % c for c in range(K)])
    ln_cpu, ln_mem = group(pd, ["LV", "Link"] + ["L%d" % c for c in range(K)] + ["K%d" % c for c in range(K)])
    b_cpu, b_mem = group(pd, ["BV", "BAll"] + ["BD%d" % c for c in range(KB)] + ["BC%d" % c for c in range(KB)])
    n_cpu, n_mem = group(pd, ["NV", "NData", "NCh", "NAll"] + ["NS%d" % c for c in range(NS)] + ["NT%d" % c for c in range(NS)] + ["NK%d" % g for g in range(NK)])
    sz_b = sum(os.path.getsize(p) for p in glob.glob(d + "/B*.lean"))
    sz_n = sum(os.path.getsize(p) for p in glob.glob(d + "/N*.lean"))
    sz_a = sum(os.path.getsize(p) for p in glob.glob(d + "/*.lean")) - sz_b - sz_n
    for i, v in enumerate((pd_cpu, ln_cpu, b_cpu, n_cpu)): tot[i] += v
    for i, v in enumerate((sz_a, sz_b, sz_n)): size_tot[i] += v
    rows.append("| %s | %s | %d | %d | %s | %d | %d | %d | %d | %d | %.1f | %.1f | %.1f | %s | %s | %s | %s |" % (
        label.replace("|", "\\|"), run, n, k, pd, round(pd_cpu), round(ln_cpu), round(b_cpu), round(n_cpu),
        max(pd_mem, ln_mem, b_mem, n_mem), sz_a / 1e6, sz_b / 1e6, sz_n / 1e6,
        short(axioms(pd, "All")), short(axioms(pd, "Link")), short(axioms(pd, "BAll")), short(axioms(pd, "NAll"))))
out = ["| Sector | Run | n | k | Lean dir | PD cpu s | link cpu s | B cpu s | null cpu s | peak MB | test .lean MB | B .lean MB | null .lean MB | Mat_posDef | sector_statement | B_posDef | null_statement |",
       "|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|"] + rows
out.append("")
out.append("Total CPU: test certificates %.1f h, link %.1f h, B ≻ 0 %.1f h, null vectors %.1f h. Source: %.0f MB + %.0f MB (B) + %.0f MB (null). "
           "'std' = depends on axioms [propext, Classical.choice, Quot.sound]. CPU times are per module, summed (user seconds; wall seconds "
           "for the first hand-run e1438 null modules); the B and null figures exclude the Python generators. PD cpu is 0 for the two "
           "pilot sectors e83s and e1438, whose test certificates were built on 2 December."
           % (tot[0] / 3600, tot[1] / 3600, tot[2] / 3600, tot[3] / 3600, size_tot[0] / 1e6, size_tot[1] / 1e6, size_tot[2] / 1e6))
out.append("")
out.append("## Block tests (q = 2/3)")
out.append("")
out.append("| Block | n | k | Lean dir | link cpu s | peak MB | .lean MB | Mat_posDef | block_statement |")
out.append("|---|---|---|---|---|---|---|---|---|")
for pd, t in (("b141s", "mmm"), ("b252s", "pmm"), ("b462s", "ppm"), ("b856s", "ppp")):
    d = "%s/certs/Cert/%s" % (ROOT, pd)
    info = json.load(open(d + "/link_info.json"))
    K = cnt(d, "C")
    cpu = 0.0; mem = 0
    for m in ["LV", "Link"] + ["L%d" % c for c in range(K)] + ["K%d" % c for c in range(K)]:
        p = "%s/certs/logs/%s_%s.log" % (ROOT, pd, m)
        mm = re.search(r"([\d.]+) s (\d+) KB", open(p).read()) if os.path.exists(p) else None
        if mm: cpu += float(mm.group(1)); mem = max(mem, int(mm.group(2)) // 1024)
    size = sum(os.path.getsize(p) for p in glob.glob(d + "/*.lean"))
    out.append("| %s | %d | %d | %s | %d | %d | %.1f | %s | %s |" % (t, info["n"], info["k"], pd, round(cpu), mem, size / 1e6,
               short(axioms(pd, "All")), short(axioms(pd, "Link"))))
out.append("")
out.append("Block link CPU is wall seconds per module (the block certificates themselves were built on 2 December).")
print("\n".join(out))
