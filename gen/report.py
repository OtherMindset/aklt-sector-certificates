#!/usr/bin/env python3
"""Summarize the v2 sector certificates: per sector, the axioms of Mat_posDef and sector_statement
(read from the build logs), chunk counts, CPU time, peak memory and file sizes."""
import os, re, glob, json, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import importlib.util
spec = importlib.util.spec_from_file_location("orch", os.path.join(os.path.dirname(os.path.abspath(__file__)), "orch.py"))
o = importlib.util.module_from_spec(spec); spec.loader.exec_module(o)
ROOT = o.ROOT
rows = []
summ = {}
for line in open(ROOT + "/v2/summary.tsv"):
    f = line.rstrip("\n").split("\t")
    if len(f) < 5: continue
    summ[(f[0], f[1])] = f            # last entry wins (retries)
def stat(pd, mod):
    f = summ.get((pd, mod))
    if not f: return None
    u = float(f[2].split("=")[1].rstrip("s")); r = int(f[3].split("=")[1].rstrip("MB"))
    return u, r, f[4], f[5] if len(f) > 5 else ""
def axioms(pd, mod):
    cands = [q for q in glob.glob("%s/certs/logs/%s_%s*.log" % (ROOT, pd, mod)) if re.search(r"_%s\d?\.log$" % mod, q)]
    if not cands: return ""
    p = max(cands, key=os.path.getmtime)        # the latest build of that module
    m = re.findall(r"'[^']+' (?:depends on axioms: \[[^\]]*\]|does not depend on any axioms)", open(p, errors="replace").read())
    return m[-1] if m else ""
tot_pd = tot_ln = 0
for s in sorted(o.SECTORS, key=lambda s: (s[5], s[3])):
    label, kind, types, n, k, run = s
    name = o.lname(label); pd = o.PILOT.get(label, name)
    d = "%s/certs/Cert/%s" % (ROOT, pd)
    K = len(glob.glob(d + "/C*.lean"))
    pdcpu = sum((stat(pd, m) or (0,))[0] for m in ["V", "All"] + ["D%d" % c for c in range(K)] + ["C%d" % c for c in range(K)])
    lncpu = sum((stat(pd, m) or (0,))[0] for m in ["LV", "Link"] + ["L%d" % c for c in range(K)] + ["K%d" % c for c in range(K)])
    mem = max([(stat(pd, m) or (0, 0))[1] for m in ["V", "All", "LV", "Link"] + ["C%d" % c for c in range(K)] + ["K%d" % c for c in range(K)]] or [0])
    size = sum(os.path.getsize(p) for p in glob.glob(d + "/*.lean"))
    ax_all = axioms(pd, "All"); ax_link = axioms(pd, "Link")
    info = {}
    if os.path.exists(d + "/link_info.json"): info = json.load(open(d + "/link_info.json"))
    tot_pd += pdcpu; tot_ln += lncpu
    rows.append((label, run, n, k, pd, K, round(pdcpu), round(lncpu), mem, round(size / 1e6, 1), ax_all, ax_link, info.get("sha256_link", "")))
out = ["| Sector | Run | n | k | Lean dir | chunks | PD cpu s | link cpu s | peak MB | .lean MB | Mat_posDef | sector_statement |",
       "|---|---|---|---|---|---|---|---|---|---|---|---|"]
for r in rows:
    short = lambda a: ("std" if "propext, Classical.choice, Quot.sound" in a else ("none" if "does not depend" in a else (a or "—")))
    out.append("| %s | %s | %d | %d | %s | %d | %d | %d | %d | %.1f | %s | %s |" % (r[0].replace("|", "\\|"), r[1], r[2], r[3], r[4], r[5], r[6], r[7], r[8], r[9], short(r[10]), short(r[11])))
out.append("")
out.append("Total CPU: certificates %.1f h, link %.1f h. 'std' = depends on axioms [propext, Classical.choice, Quot.sound]." % (tot_pd / 3600, tot_ln / 3600))
print("\n".join(out))
json.dump(rows, open(ROOT + "/v2/report_rows.json", "w"), indent=1)
