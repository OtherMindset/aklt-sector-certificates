#!/usr/bin/env python3
"""Emit the null-vector modules of one SU(2) spin block (see PDCert/NullP.lean).

usage: nullgen_piv.py PDNAME LINKJSON
Writes certs/Cert/PDNAME/{NPData, NPE<g>, NPG<g>P<p>, NPG<g>, NPAll}.lean and nullp_info.json. The columns of V (link["V"])
are split into groups with disjoint supports (greedy colouring); each group is checked chunk by chunk by
PDCert.Null.nchunkOK. Pivot rows (link["piv"]) give linear independence. Everything is checked exactly in
Python first.
"""
import sys, os, json, re, glob
sys.set_int_max_str_digits(0)
ROOT = os.environ.get("CERT_ROOT", "/home/claude/lean7-sectors")
pd, lj = sys.argv[1], sys.argv[2]
STEPS_MAX = int(os.environ.get("NULLP_STEPS_MAX", 6_000))    # row positions read by one chunk theorem
d = os.path.join(ROOT, "certs", "Cert", pd); mod = "Cert.%s" % pd
L = json.load(open(lj)); n, k, rho = L["n"], L["k"], L["rho"]
Bl, Cl, V, piv = L["Bz_lower"], L["Cz_lower"], L["V"], L["piv"]
assert k > 0, "no null vectors in this block"
assert len(Bl) == n and all(len(Bl[i]) == i + 1 for i in range(n))
assert len(Cl) == n and all(len(Cl[i]) == i + 1 for i in range(n))
cols = [[(j, V[j][l]) for j in range(n) if V[j][l] != 0] for l in range(k)]
assert all(cols), "a column of V is zero"
# exact pre-check: (rho B - C) V = 0
for l in range(k):
    for i in range(n):
        tb = sum(s * Bl[max(i, j)][min(i, j)] for j, s in cols[l])
        tc = sum(s * Cl[max(i, j)][min(i, j)] for j, s in cols[l])
        assert rho * tb == tc, ("not a null vector", l, i)
# pivots
assert len(piv) == k
for l, p in enumerate(piv):
    assert 0 <= p < n and V[p][l] != 0 and all(V[p][l2] == 0 for l2 in range(k) if l2 != l), ("bad pivot", l, p)
# greedy colouring by shared rows
groups = []          # list of (set of rows, list of columns)
for l in range(k):
    rows = {j for j, _ in cols[l]}
    for g in groups:
        if not (g[0] & rows):
            g[0].update(rows); g[1].append(l); break
    else:
        groups.append([set(rows), [l]])
G = len(groups)
gents = [sorted((j, l, s) for l in g[1] for j, s in cols[l]) for g in groups]
for E in gents:
    assert all(E[i][0] < E[i + 1][0] for i in range(len(E) - 1))
# chunks of rows by work (row i of a chunk reads about i + 1 positions)
chunks = []
a = 0
while a < n:
    e, steps = a, 0
    while e < n and (e == a or steps + e + 1 <= STEPS_MAX):
        steps += e + 1; e += 1
    chunks.append((a, e - a)); a = e

HDR = "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\nnamespace %s\nopen PDCert PDCert.SoundS PDCert.Null PDCert.NullP\n\n" % mod
KL = len(glob.glob(d + "/L[0-9]*.lean"))
with open(os.path.join(d, "NPData.lean"), "w") as f:
    for c in range(KL):
        f.write("import %s.L%d\n" % (mod, c))
    f.write("import PDCert.NullP\n\n" + HDR)
    Lb = sorted(int(x) for x in re.findall(r"chunkOKS \d+ \d+ \d+ \d+ \d+ (\d+) M",
                                           "".join(open(q).read() for q in glob.glob(d + "/C[0-9]*.lean"))))
    starts = Lb + [n]
    assert len(starts) == KL + 1 and starts[0] == 0
    refs = [(c, r) for c in range(KL) for r in range(starts[c + 1] - starts[c])]
    assert len(refs) == n
    f.write("/-- The link's `Bz` and `Cz` as flat lists of references to the row data (equal by `rfl`). -/\n")
    f.write("noncomputable def pBz : List (List Int) := [" + ", ".join("LB%d.getD %d []" % cr for cr in refs) + "]\n\n")
    f.write("noncomputable def pCz : List (List Int) := [" + ", ".join("LC%d.getD %d []" % cr for cr in refs) + "]\n\n")
    f.write("/-- `k` zeros. -/\ndef pz : List Int := List.replicate %d 0\n\n" % k)
    f.write("/-- The chunks of rows `(first row, row count)`, the same for every group. -/\n")
    f.write("def pcs : List (Nat × Nat) := [" + ", ".join("(%d, %d)" % c for c in chunks) + "]\n\n")
    f.write("theorem pcs_cover : coverOK 0 %d pcs = true := by decide +kernel\n\n" % n)
    f.write("end %s\n" % mod)
CH_PER = int(os.environ.get("NULLP_CHUNKS_PER_FILE", 10))   # chunk theorems per module (bounds memory)
for f in glob.glob(d + "/NPG*.lean"):
    os.remove(f)
nparts = (len(chunks) + CH_PER - 1) // CH_PER
for g, E in enumerate(gents):
    with open(os.path.join(d, "NPE%d.lean" % g), "w") as f:
        f.write("import %s.NPData\n\n" % mod + HDR)
        f.write("/-- Group %d: columns %s of `V`, with disjoint supports. Entries `(j, l, s)`, `V j l = s`. -/\n"
                % (g, ", ".join(map(str, groups[g][1]))))
        f.write("def pE%d : List Ent := [\n  " % g + ",\n  ".join("(%d, %d, %d)" % e for e in E) + "]\n\n")
        f.write("theorem pE%d_incr : incr (pE%d.map (·.1)) = true := by decide +kernel\n\nend %s\n" % (g, g, mod))
    for part in range(nparts):
        with open(os.path.join(d, "NPG%dP%d.lean" % (g, part)), "w") as f:
            f.write("import %s.NPE%d\n\n" % (mod, g) + HDR)
            for c in range(part * CH_PER, min(len(chunks), (part + 1) * CH_PER)):
                a, cnt = chunks[c]
                f.write("theorem pE%d_c%d : nchunkOK %d %d pz pE%d pBz pCz %d %d = true := by decide +kernel\n\n"
                        % (g, c, rho, k, g, a, cnt))
            f.write("end %s\n" % mod)
    with open(os.path.join(d, "NPG%d.lean" % g), "w") as f:
        f.write("".join("import %s.NPG%dP%d\n" % (mod, g, part) for part in range(nparts)) + "\n" + HDR)
        f.write("theorem pE%d_ok : GrpOK %d %d %d pz pBz pCz (pE%d, pcs) :=\n" % (g, rho, k, n, g))
        f.write("  ⟨pE%d_incr, pcs_cover, LAll.mem (P := fun c => nchunkOK %d %d pz pE%d pBz pCz c.1 c.2 = true) (l := pcs)\n    " % (g, rho, k, g))
        f.write("".join("⟨pE%d_c%d, " % (g, c) for c in range(len(chunks))) + "trivial" + "⟩" * len(chunks) + "⟩\n")
        f.write("\n#print axioms pE%d_ok\n\nend %s\n" % (g, mod))
with open(os.path.join(d, "NPAll.lean"), "w") as f:
    f.write("import %s.Link\n" % mod + "".join("import %s.NPG%d\n" % (mod, g) for g in range(G)) + "\n" + HDR)
    f.write("/-- The groups. -/\ndef pgs : List Grp := [" + ", ".join("(pE%d, pcs)" % g for g in range(G)) + "]\n\n")
    f.write("/-- The entries of `V`, all groups. -/\ndef nvE : List Ent := flat pgs\n\n")
    f.write("/-- Pivot rows: for column `l`, a row where only column `l` of `V` is nonzero. -/\n")
    f.write("def ppiv : List Nat := [" + ", ".join(map(str, piv)) + "]\n\n")
    f.write("theorem ppiv_ok : pivOK %d %d nvE ppiv = true := by decide +kernel\n\n" % (n, k))
    f.write("theorem prows_ok : nvE.all (fun e => Nat.blt e.1 %d) = true := by decide +kernel\n\n" % n)
    f.write("theorem pgs_ok : ∀ g ∈ pgs, GrpOK %d %d %d pz pBz pCz g :=\n" % (rho, k, n))
    f.write("  LAll.mem (P := fun g => GrpOK %d %d %d pz pBz pCz g) (l := pgs)\n    " % (rho, k, n))
    f.write("".join("⟨pE%d_ok, " % g for g in range(G)) + "trivial" + "⟩" * G + "\n")
    f.write("\n/-- **`k` exact null vectors of `ρ B − C`** (`B = Bz`, `C = Cz/ρ`, the same `Bz`, `Cz` as `sector_statement`):\n"
            "the `n × k` integer matrix `V j l = vval j l nvE` satisfies `(ρ B − C) V = 0`, and its columns are\n"
            "linearly independent. -/\n")
    f.write("theorem null_statement :\n"
            "    (∀ i, i < %d → ∀ m, m < %d →\n"
            "      sumTo (fun j => vval j m nvE * ((%d : Int) * symOf Bz i j - symOf Cz i j)) %d = 0) ∧\n"
            "    (∀ c : Nat → Int, (∀ i, i < %d → sumTo (fun l => c l * vval i l nvE) %d = 0) → ∀ l, l < %d → c l = 0) := by\n"
            % (n, k, rho, n, n, k, k))
    f.write("  have hr : ∀ e ∈ nvE, e.1 < %d := by\n" % n)
    f.write("    intro e he\n    have := List.all_eq_true.mp prows_ok e he\n    simpa [Nat.blt_eq] using this\n")
    f.write("  have h := null_block %d %d %d pz pBz pCz pgs ppiv pgs_ok hr ppiv_ok\n" % (rho, k, n))
    f.write("  rwa [show pBz = Bz from rfl, show pCz = Cz from rfl] at h\n\n")
    f.write("#print axioms null_statement\n\nend %s\n" % mod)
info = dict(pd=pd, n=n, k=k, groups=G, parts=nparts, group_sizes=[len(g[1]) for g in groups], chunks=chunks,
            max_abs=max(abs(s) for c in cols for _, s in c), max_nnz=max(len(c) for c in cols))
json.dump(info, open(os.path.join(d, "nullp_info.json"), "w"))
print("NULLP_OK", json.dumps(info))
