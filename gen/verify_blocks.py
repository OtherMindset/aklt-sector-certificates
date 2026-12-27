"""Check the Lean results of all spin blocks of the 22 large kagome sectors.

For every block that su2split expects, the result record su2-split/lean-blocks/<block>.json must exist,
say ok, carry the block's expected n and k, and report that each main statement depends only on
[propext, Classical.choice, Quot.sound]. The readback and source-hash files must exist, the readback must
show the same axioms, and the files must be committed. Per sector, the blocks must add up to the
sector's M = 0 dimension and nullity: each spin-J block has one M = 0 state, so n = sum of n_J and
k = sum of k_J (su2split.expected gives the M = 0 weight multiplicities and the highest-weight ones).

usage: python3 gen/verify_blocks.py [--json out.json]
"""
import os, sys, json, subprocess, argparse
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import orch_blocks as O
import su2split as S

a = argparse.ArgumentParser()
a.add_argument("--json")
args = a.parse_args()

STD = O.STD
blocks = O.all_blocks()
tracked = set(subprocess.run(["git", "ls-files", "su2-split/lean-blocks"], cwd=O.REPO, capture_output=True,
                             text=True).stdout.split())
problems, rows = [], []
tot_mod = tot_sec = 0
peak = 0
for b in blocks:
    name = b["name"]
    base = os.path.join(O.RES, name)
    files = {ext: base + ext for ext in (".json", ".readback.txt", ".sha256")}
    miss = [ext for ext, p in files.items() if not os.path.exists(p)]
    if miss:
        problems.append("%s: missing %s" % (name, miss))
        continue
    untracked = [ext for ext, p in files.items() if os.path.relpath(p, O.REPO) not in tracked]
    if untracked:
        problems.append("%s: not committed %s" % (name, untracked))
    r = json.load(open(files[".json"]))
    mains = ["Mat_posDef", "sector_statement", "B_posDef"] + (["null_statement"] if b["k"] > 0 else [])
    if not r.get("ok"):
        problems.append("%s: not ok" % name)
    if (r.get("n"), r.get("k")) != (b["n"], b["k"]):
        problems.append("%s: n,k %s vs expected %s" % (name, (r.get("n"), r.get("k")), (b["n"], b["k"])))
    for th in mains:
        line = r.get("axioms", {}).get(th, "")
        if line != "'Cert.%s.%s' depends on axioms: %s" % (name, th, STD):
            problems.append("%s: axioms of %s: %r" % (name, th, line))
    rb = open(files[".readback.txt"]).read()
    for th in mains[1:]:
        if ("'Cert.%s.%s' depends on axioms: %s" % (name, th, STD)) not in rb:
            problems.append("%s: readback axioms of %s" % (name, th))
    nsrc = sum(1 for l in open(files[".sha256"]) if l.strip())
    tot_mod += r.get("modules", 0)
    tot_sec += r.get("build_seconds", 0)
    peak = max(peak, r.get("peak_mb", 0))
    rows.append(dict(block=name, sector=b["sector"], J=b["J"], n=b["n"], k=b["k"], modules=r.get("modules"),
                     sources=nsrc, build_s=r.get("build_seconds"), peak_mb=r.get("peak_mb"),
                     code_commit=r.get("code_commit")))

# per-sector dimension check
sectors = {}
for kind, ts in O.LARGE:
    n_s, k_s, m, kj = S.expected(kind, *ts)
    label = O.label_of(kind, ts)
    bl = [b for b in blocks if b["sector"] == label]
    dn = sum(b["n"] for b in bl)
    dk = sum(b["k"] for b in bl)
    ok = all(any(r["block"] == b["name"] for r in rows) for b in bl)
    sectors[label] = dict(blocks=len(bl), n=n_s, k=k_s, sum_n=dn, sum_k=dk, all_blocks_checked=ok)
    if dn != n_s or dk != k_s:
        problems.append("sector %s: dimensions %d,%d vs %d,%d" % (label, dn, dk, n_s, k_s))
    if not ok:
        problems.append("sector %s: not all blocks checked" % label)

print("blocks expected %d, results %d; sectors %d" % (len(blocks), len(rows), len(sectors)))
print("modules %d, build time %.1f h, peak %d MB" % (tot_mod, tot_sec / 3600, peak))
for label, s in sectors.items():
    print("  %-14s blocks %3d  n %5d = %5d  k %4d = %4d  %s" % (label, s["blocks"], s["n"], s["sum_n"], s["k"],
                                                            s["sum_k"], "ok" if s["all_blocks_checked"] else "INCOMPLETE"))
print("problems: %d" % len(problems))
for p in problems[:40]:
    print("  " + p)
if args.json:
    json.dump(dict(blocks=rows, sectors=sectors, problems=problems, modules=tot_mod,
                   build_hours=round(tot_sec / 3600, 2), peak_mb=peak), open(args.json, "w"), indent=1)
sys.exit(1 if problems else 0)
