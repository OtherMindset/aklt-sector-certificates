#!/usr/bin/env python3
"""Emit the key-wise null-vector modules for one sector (see PDCert/NullK.lean).

usage: nullgen2.py PDNAME LINKJSON
Writes certs/Cert/PDNAME/{NV, NData, NS<c>, NT<c>, NCh, NK<g>, NAll}.lean and null_info.json.
Checks (ρ Bz − Cz) V = 0 exactly in Python first, and every segment against the rows.
"""
import sys, os, json, re, glob
sys.set_int_max_str_digits(0)
ROOT = "/home/claude/lean7-sectors"
pd, lj = sys.argv[1], sys.argv[2]
DATA_MAX = int(os.environ.get("NULL_DATA_MAX", 2_600_000))     # bytes of segment data per chunk
STEPS_MAX = int(os.environ.get("NULL_STEPS_MAX", 60_000))      # row positions walked by one T1 check
KEYS_PER = int(os.environ.get("NULL_KEYS_PER", 8))              # keys per T2 module
d = os.path.join(ROOT, "certs", "Cert", pd); mod = "Cert.%s" % pd
L = json.load(open(lj)); n, k, rho = L["n"], L["k"], L["rho"]
Bl, Cl, V = L["Bz_lower"], L["Cz_lower"], L["V"]
assert len(Bl) == n and all(len(Bl[i]) == i + 1 for i in range(n))
assert len(Cl) == n and all(len(Cl[i]) == i + 1 for i in range(n))
E = sorted((j, l, V[j][l]) for j in range(n) for l in range(k) if V[j][l] != 0)
assert len(set(e[0] for e in E)) == len(E), "a row of V has two nonzero entries"
assert set(e[1] for e in E) == set(range(k)), "a column of V is zero"
assert all(e[2] in (1, -1) for e in E), "an entry of V is not ±1"
J = [e[0] for e in E]
# exact pre-check: rho * sum s B = sum s C for every key and row
for l in range(k):
    S = [(j, s) for (j, ll, s) in E if ll == l]
    for i in range(n):
        tb = sum(s * Bl[max(i, j)][min(i, j)] for j, s in S)
        tc = sum(s * Cl[max(i, j)][min(i, j)] for j, s in S)
        assert rho * tb == tc, ("not a null vector", l, i)

def lit(x):
    return "p! %d" % x if x >= 0 else "n! %d" % (-x - 1)

# chunks of rows: bounded data and bounded T1 work
def row_bytes(i):
    return sum(len(lit(Bl[i][j])) + len(lit(Cl[i][j])) + 4 for j in J if j < i)
chunks = []
a = 0
while a < n:
    e, data, steps = a, 0, 0
    while e < n:
        rb, rs = row_bytes(e), e + 1
        if e > a and (data + rb > DATA_MAX or steps + rs > STEPS_MAX):
            break
        data += rb; steps += rs; e += 1
    chunks.append((a, e - a))
    a = e

HDR = "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\nnamespace %s\n\n" % mod
MAC = 'local macro "p!" k:num : term => `(Int.ofNat (nat_lit $k))\nlocal macro "n!" k:num : term => `(Int.negSucc (nat_lit $k))\n\n'

# old null modules of the earlier design
for f in glob.glob(d + "/N[0-9]*.lean") + [d + "/NAll.lean"]:
    if os.path.exists(f):
        os.remove(f)
for f in glob.glob(d + "/NS[0-9]*.lean") + glob.glob(d + "/NT[0-9]*.lean") + glob.glob(d + "/NK[0-9]*.lean"):
    os.remove(f)

with open(os.path.join(d, "NV.lean"), "w") as f:
    f.write("import PDCert.NullK\n\n" + HDR)
    f.write("/-- The sparse null-space basis: entries `(j, l, s)` with `V j l = s`, rows `j` increasing. -/\n")
    f.write("def nvE : List PDCert.Null.Ent := [\n  " + ",\n  ".join("(%d, %d, %d)" % e for e in E) + "]\n\n")
    f.write("end %s\n" % mod)

KL = len(glob.glob(d + "/L[0-9]*.lean"))
with open(os.path.join(d, "NData.lean"), "w") as f:
    for c in range(KL):
        f.write("import %s.L%d\n" % (mod, c))
    f.write("import PDCert.NullK\n\n" + HDR)
    Lb = sorted(int(x) for x in re.findall(r"chunkOKS \d+ \d+ \d+ \d+ \d+ (\d+) M",
                                           "".join(open(q).read() for q in glob.glob(d + "/C[0-9]*.lean"))))
    starts = Lb + [n]
    assert len(starts) == KL + 1 and starts[0] == 0
    refs = [(c, r) for c in range(KL) for r in range(starts[c + 1] - starts[c])]
    assert len(refs) == n
    f.write("/-- The link's `Bz` and `Cz` as flat lists of references to the row data (equal by `rfl`). -/\n")
    f.write("noncomputable def nBz : List (List Int) := [" + ", ".join("LB%d.getD %d []" % cr for cr in refs) + "]\n\n")
    f.write("noncomputable def nCz : List (List Int) := [" + ", ".join("LC%d.getD %d []" % cr for cr in refs) + "]\n\n")
    f.write("end %s\n" % mod)

sizes = []
for c, (a, cnt) in enumerate(chunks):
    e = a + cnt
    cols = []
    for j in J:
        rows = range(max(a, j + 1), e)
        cols.append("(%d, [%s], [%s])" % (j, ", ".join(lit(Bl[i][j]) for i in rows), ", ".join(lit(Cl[i][j]) for i in rows)))
    body = "import PDCert.NullK\n\n" + HDR + MAC
    body += "/-- Rows %d … %d: for every column `j` of the null vectors, the entries below the diagonal. -/\n" % (a, e - 1)
    body += "noncomputable def nsg%d : List PDCert.NullK.SegJ := [\n  " % c + ",\n  ".join(cols) + "]\n\nend %s\n" % mod
    open(os.path.join(d, "NS%d.lean" % c), "w").write(body)
    sizes.append(len(body))
    with open(os.path.join(d, "NT%d.lean" % c), "w") as f:
        f.write("import %s.NData\nimport %s.NS%d\n\n" % (mod, mod, c) + HDR)
        f.write("theorem t1_%d : PDCert.NullK.t1OK nBz nCz %d %d nsg%d = true := by decide +kernel\n\n" % (c, a, cnt, c))
        f.write("#print axioms t1_%d\n\nend %s\n" % (c, mod))

with open(os.path.join(d, "NCh.lean"), "w") as f:
    for c in range(len(chunks)):
        f.write("import %s.NS%d\n" % (mod, c))
    f.write("\n" + HDR)
    f.write("/-- The chunks of rows `(a, cnt, segments)`. -/\n")
    f.write("noncomputable def nchs : List (Nat × Nat × List PDCert.NullK.SegJ) := [" +
            ", ".join("(%d, %d, nsg%d)" % (a, cnt, c) for c, (a, cnt) in enumerate(chunks)) + "]\n\n")
    f.write("end %s\n" % mod)

groups = [list(range(g, min(g + KEYS_PER, k))) for g in range(0, k, KEYS_PER)]
for g, ms in enumerate(groups):
    with open(os.path.join(d, "NK%d.lean" % g), "w") as f:
        f.write("import %s.NData\nimport %s.NV\nimport %s.NCh\n\n" % (mod, mod, mod) + HDR)
        for m in ms:
            f.write("theorem t2_%d : PDCert.NullK.t2OK %d %d nvE nBz nCz nchs = true := by decide +kernel\n\n" % (m, rho, m))
        f.write("#print axioms t2_%d\n\nend %s\n" % (ms[-1], mod))

with open(os.path.join(d, "NAll.lean"), "w") as f:
    f.write("import %s.Link\nimport %s.NV\nimport %s.NData\nimport %s.NCh\n" % (mod, mod, mod, mod))
    for c in range(len(chunks)):
        f.write("import %s.NT%d\n" % (mod, c))
    for g in range(len(groups)):
        f.write("import %s.NK%d\n" % (mod, g))
    f.write("\n" + HDR + "open PDCert PDCert.SoundS PDCert.Null PDCert.NullK PDCert.Link\n\n")
    f.write("def CListAll (P : Nat × Nat × List SegJ → Prop) : List (Nat × Nat × List SegJ) → Prop\n"
            "  | [] => True\n  | a :: l => P a ∧ CListAll P l\n\n")
    f.write("theorem CListAll.mem {P : Nat × Nat × List SegJ → Prop} : ∀ {l : List (Nat × Nat × List SegJ)}, "
            "CListAll P l → ∀ c ∈ l, P c\n"
            "  | [], _, c, h => by simp at h\n  | _ :: _, ⟨ha, hl⟩, c, h => by\n"
            "    rcases List.mem_cons.mp h with h | h\n    · subst h; exact ha\n    · exact CListAll.mem hl c h\n\n")
    f.write("def KListAll (P : Nat → Prop) : List Nat → Prop\n  | [] => True\n  | a :: l => P a ∧ KListAll P l\n\n")
    f.write("theorem KListAll.mem {P : Nat → Prop} : ∀ {l : List Nat}, KListAll P l → ∀ m ∈ l, P m\n"
            "  | [], _, m, h => by simp at h\n  | _ :: _, ⟨ha, hl⟩, m, h => by\n"
            "    rcases List.mem_cons.mp h with h | h\n    · subst h; exact ha\n    · exact KListAll.mem hl m h\n\n")
    f.write("theorem nt1_ok : ∀ ch ∈ nchs, t1OK nBz nCz ch.1 ch.2.1 ch.2.2 = true :=\n"
            "  CListAll.mem (P := fun ch => t1OK nBz nCz ch.1 ch.2.1 ch.2.2 = true)\n    ⟨" +
            ", ".join("t1_%d" % c for c in range(len(chunks))) + ", trivial⟩\n\n")
    f.write("def nkeys : List Nat := [%s]\n\n" % ", ".join(str(m) for m in range(k)))
    f.write("theorem nkeys_eq : nkeys = List.range %d := by decide +kernel\n\n" % k)
    f.write("theorem nt2_ok : ∀ m, m < %d → t2OK %d m nvE nBz nCz nchs = true := by\n" % (k, rho))
    f.write("  intro m hm\n  have hm' : m ∈ nkeys := by rw [nkeys_eq]; exact List.mem_range.mpr hm\n")
    f.write("  exact KListAll.mem (P := fun m => t2OK %d m nvE nBz nCz nchs = true) (l := nkeys)\n    ⟨" % rho +
            ", ".join("t2_%d" % m for m in range(k)) + ", trivial⟩ m hm'\n\n")
    f.write("theorem nrows_len : ∀ i, i < %d → (nBz.getD i []).length = i + 1 := by\n" % n)
    f.write("  obtain ⟨h1, h2⟩ := catLB_rows _ _ _ _ _ _ _ _ lchs lch0 lchunks_ok ladj_ok\n")
    f.write("  have hlen : (catLB (lch0 :: lchs)).length = %d := by rw [h1]; exact llen_ok\n" % n)
    f.write("  intro i hi\n  have := h2 i (by rw [hlen]; exact hi)\n")
    f.write("  rw [show nBz = catLB (lch0 :: lchs) from rfl]\n  rw [this, show lch0.a = 0 from rfl]; omega\n\n")
    f.write("theorem nsupp_ok : suppOK %d %d nvE = true := by decide +kernel\n\n" % (n, k))
    f.write("theorem nincr_ok : incr (nvE.map (·.1)) = true := by decide +kernel\n\n")
    f.write("theorem nlt_ok : nvE.all (fun e => Nat.blt e.1 %d) = true := by decide +kernel\n\n" % n)
    f.write("theorem nunit_ok : unitOK nvE = true := by decide +kernel\n\n")
    f.write("theorem nadj_ok : chAdj 0 %d nchs = true := by decide +kernel\n\n" % n)
    f.write("/-- **`k` exact null vectors of `ρ B − C`** (`B = Bz`, `C = Cz/ρ`): the columns of the sparse matrix `nvE`\n"
            "(nonzero entries `±1`, distinct rows, every column `< k` used), for the same `Bz`, `Cz` as `sector_statement`. -/\n")
    f.write("theorem null_statement : suppOK %d %d nvE = true ∧ ∀ i, i < %d → ∀ m, m < %d →\n"
            "    esum m (fun j => (%d : Int) * symOf Bz i j - symOf Cz i j) nvE = 0 :=\n" % (n, k, n, k, rho))
    f.write("  ⟨nsupp_ok, by\n")
    f.write("    have hEn : ∀ e ∈ nvE, e.1 < %d := by\n" % n)
    f.write("      intro e he\n      have := List.all_eq_true.mp nlt_ok e he\n      simpa [Nat.blt_eq] using this\n")
    f.write("    have h := null_of_keys %d %d %d nvE nBz nCz nchs nrows_len (incr_pairwise _ nincr_ok) hEn nunit_ok\n"
            "      nadj_ok nt1_ok nt2_ok\n" % (rho, k, n))
    f.write("    rwa [show nBz = Bz from rfl, show nCz = Cz from rfl] at h⟩\n\n")
    f.write("#print axioms null_statement\n\nend %s\n" % mod)

info = dict(pd=pd, n=n, k=k, entries=len(E), chunks=[list(c) for c in chunks], groups=len(groups),
            seg_bytes=sum(sizes), seg_max=max(sizes))
json.dump(info, open(os.path.join(d, "null_info.json"), "w"))
print("NULLGEN2_OK", json.dumps(info), flush=True)
