#!/usr/bin/env python3
"""Emit the null-vector modules of one SU(2) spin block for PDCert/NullZ.lean (one pass per chunk of rows).

usage: nullgen_z.py PDNAME LINKJSON
Writes certs/Cert/PDNAME/{NZData, NZC<p>, NZAll}.lean and nullz_info.json, after checking exactly in Python
that (rho B - C) V = 0 and that the pivot rows are pivots.
  R     the rows of V with an entry, increasing, as entries (j, 0, 1)
  keys  column l of V as a list of (index into R, value)
  NULLZ_STEPS_MAX   work per chunk theorem (row positions + |R| per row), default 15000
  NULLZ_CHUNKS_PER_FILE  chunk theorems per module, default 8
"""
import sys, os, json, re, glob
sys.set_int_max_str_digits(0)
ROOT = os.environ.get("CERT_ROOT", "/home/claude/lean7-sectors")
pd, lj = sys.argv[1], sys.argv[2]
STEPS_MAX = int(os.environ.get("NULLZ_STEPS_MAX", 15_000))
CH_PER = int(os.environ.get("NULLZ_CHUNKS_PER_FILE", 8))
d = os.path.join(ROOT, "certs", "Cert", pd); mod = "Cert.%s" % pd
L = json.load(open(lj)); n, k, rho = L["n"], L["k"], L["rho"]
Bl, Cl, V, piv = L["Bz_lower"], L["Cz_lower"], L["V"], L["piv"]
assert k > 0, "no null vectors in this block"
assert len(Bl) == n and all(len(Bl[i]) == i + 1 for i in range(n))
assert len(Cl) == n and all(len(Cl[i]) == i + 1 for i in range(n))
cols = [[(j, V[j][l]) for j in range(n) if V[j][l] != 0] for l in range(k)]
assert all(cols), "a column of V is zero"
for l in range(k):
    for i in range(n):
        tb = sum(s * Bl[max(i, j)][min(i, j)] for j, s in cols[l])
        tc = sum(s * Cl[max(i, j)][min(i, j)] for j, s in cols[l])
        assert rho * tb == tc, ("not a null vector", l, i)
assert len(piv) == k
for l, p in enumerate(piv):
    assert 0 <= p < n and V[p][l] != 0 and all(V[p][l2] == 0 for l2 in range(k) if l2 != l), ("bad pivot", l, p)
R = sorted({j for c in cols for j, _ in c})
ridx = {j: r for r, j in enumerate(R)}
keys = [[(ridx[j], s) for j, s in c] for c in cols]
W = len(R)
chunks = []
a = 0
while a < n:
    e, steps = a, 0
    while e < n and (e == a or steps + e + 1 + W <= STEPS_MAX):
        steps += e + 1 + W; e += 1
    chunks.append((a, e - a)); a = e

HDR = "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\nnamespace %s\nopen PDCert PDCert.SoundS PDCert.Null PDCert.NullP PDCert.NullZ\n\n" % mod
KL = len(glob.glob(d + "/L[0-9]*.lean"))
for f in glob.glob(d + "/NZ*.lean"):
    os.remove(f)
with open(os.path.join(d, "NZData.lean"), "w") as f:
    for c in range(KL):
        f.write("import %s.L%d\n" % (mod, c))
    f.write("import PDCert.NullZ\n\n" + HDR)
    Lb = sorted(int(x) for x in re.findall(r"chunkOKS \d+ \d+ \d+ \d+ \d+ (\d+) M",
                                           "".join(open(q).read() for q in glob.glob(d + "/C[0-9]*.lean"))))
    starts = Lb + [n]
    assert len(starts) == KL + 1 and starts[0] == 0
    refs = [(c, r) for c in range(KL) for r in range(starts[c + 1] - starts[c])]
    assert len(refs) == n
    f.write("/-- The link's `Bz` and `Cz` as flat lists of references to the row data (equal by `rfl`). -/\n")
    f.write("noncomputable def zBz : List (List Int) := [" + ", ".join("LB%d.getD %d []" % cr for cr in refs) + "]\n\n")
    f.write("noncomputable def zCz : List (List Int) := [" + ", ".join("LC%d.getD %d []" % cr for cr in refs) + "]\n\n")
    f.write("/-- The rows of `V` that carry an entry, increasing (as entries `(j, 0, 1)`). -/\n")
    f.write("def zE : List Ent := [" + ", ".join("(%d, 0, 1)" % j for j in R) + "]\n\n")
    f.write("/-- Column `l` of `V`: `(r, s)` means `V (R r) l = s`. -/\n")
    f.write("def zkeys : List (List (Nat × Int)) := [\n  " +
            ",\n  ".join("[" + ", ".join("(%d, %d)" % rs for rs in key) + "]" for key in keys) + "]\n\n")
    f.write("/-- The chunks of rows `(first row, row count)`. -/\n")
    f.write("def zcs : List (Nat × Nat) := [" + ", ".join("(%d, %d)" % c for c in chunks) + "]\n\n")
    f.write("theorem zcs_cover : coverOK 0 %d zcs = true := by decide +kernel\n\n" % n)
    f.write("theorem zE_incr : incr (zE.map (·.1)) = true := by decide +kernel\n\n")
    f.write("end %s\n" % mod)
nparts = (len(chunks) + CH_PER - 1) // CH_PER
for part in range(nparts):
    with open(os.path.join(d, "NZC%d.lean" % part), "w") as f:
        f.write("import %s.NZData\n\n" % mod + HDR)
        for c in range(part * CH_PER, min(len(chunks), (part + 1) * CH_PER)):
            a, cnt = chunks[c]
            # stated with the pair's projections, exactly as `LAll.mem` will ask for it (no defeq work at assembly)
            f.write("theorem zc%d : zchunkOK %d (%d, %d).2 zE zkeys zBz zCz (%d, %d).1 = true := by decide +kernel\n\n"
                    % (c, rho, a, cnt, a, cnt))
        f.write("end %s\n" % mod)
with open(os.path.join(d, "NZAll.lean"), "w") as f:
    f.write("import %s.Link\n" % mod + "".join("import %s.NZC%d\n" % (mod, p) for p in range(nparts)) + "\n" + HDR)
    f.write("/-- The entries of `V`. -/\ndef nvE : List Ent := kents zE 0 zkeys\n\n")
    f.write("/-- Pivot rows: for column `l`, a row where only column `l` of `V` is nonzero. -/\n")
    f.write("def zpiv : List Nat := [" + ", ".join(map(str, piv)) + "]\n\n")
    f.write("theorem zkeys_len : zkeys.length = %d := by decide +kernel\n\n" % k)
    f.write("theorem zpiv_ok : pivOK %d zkeys.length nvE zpiv = true := by decide +kernel\n\n" % n)
    f.write("theorem zrows_ok : nvE.all (fun e => Nat.blt e.1 %d) = true := by decide +kernel\n\n" % n)
    f.write("theorem zchunks_ok : ∀ c ∈ zcs, zchunkOK %d c.2 zE zkeys zBz zCz c.1 = true := by\n  intro c hc\n" % rho)
    for c in range(len(chunks)):
        f.write("  rcases List.mem_cons.mp hc with rfl | hc\n  · exact zc%d\n" % c)
    f.write("  exact absurd hc List.not_mem_nil\n\n")
    f.write("/-- **`k` exact null vectors of `ρ B − C`** (`B = Bz`, `C = Cz/ρ`, the same `Bz`, `Cz` as `sector_statement`):\n"
            "the `n × k` integer matrix `V j l = vval j l nvE` satisfies `(ρ B − C) V = 0`, and its columns are\n"
            "linearly independent. -/\n")
    f.write("theorem null_statement :\n"
            "    (∀ i, i < %d → ∀ m, m < %d →\n"
            "      sumTo (fun j => vval j m nvE * ((%d : Int) * symOf Bz i j - symOf Cz i j)) %d = 0) ∧\n"
            "    (∀ c : Nat → Int, (∀ i, i < %d → sumTo (fun l => c l * vval i l nvE) %d = 0) → ∀ l, l < %d → c l = 0) := by\n"
            % (n, k, rho, n, n, k, k))
    f.write("  have hr : ∀ e ∈ nvE, e.1 < %d := by\n" % n)
    f.write("    intro e he\n    have := List.all_eq_true.mp zrows_ok e he\n    simpa [Nat.blt_eq] using this\n")
    f.write("  have h := null_blockZ %d %d zE zkeys zBz zCz zcs zpiv zE_incr zchunks_ok zcs_cover hr zpiv_ok\n" % (rho, n))
    f.write("  rw [zkeys_len] at h\n")
    f.write("  rwa [show zBz = Bz from rfl, show zCz = Cz from rfl] at h\n\n")
    f.write("#print axioms null_statement\n\nend %s\n" % mod)
info = dict(pd=pd, n=n, k=k, R=W, nnz=sum(len(c) for c in cols), chunks=len(chunks), parts=nparts,
            max_abs=max(abs(s) for c in cols for _, s in c))
json.dump(info, open(os.path.join(d, "nullz_info.json"), "w"))
print("NULLZ_OK", json.dumps(info))
