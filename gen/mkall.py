#!/usr/bin/env python3
"""Emit certs/Cert/NAME/All.lean: the final theorem PosDefZ (symOf M) n for a chunked certificate
built with PDCert.Fast.chunkOKS, from the chunk theorems C<k>.lean (parsed)."""
import sys, os, re, glob
ROOT = os.environ.get("CERT_ROOT", "/home/claude/lean7-sectors")
name = sys.argv[1]
d = os.path.join(ROOT, "certs", "Cert", name)
mod = "Cert.%s" % name
files = sorted(glob.glob(os.path.join(d, "C*.lean")), key=lambda p: int(re.search(r"C(\d+)\.lean$", p).group(1)))
recs = []
params = None
for p in files:
    s = open(p).read()
    m = re.search(r"theorem chunk(\d+) : PDCert\.Fast\.chunkOKS (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) M(\d+) U(\d+) Vseg(\d+) V\n\s*(\[[^\]]*\])\n\s*(\[[^\]]*\]) = true", s)
    if not m:
        raise SystemExit("not a chunkOKS chunk: %s" % p)
    k, n, c, w, beta, s2, a = (int(m.group(i)) for i in range(1, 8))
    if params is None: params = (n, c, w, beta, s2)
    assert params == (n, c, w, beta, s2)
    recs.append((k, a, m.group(11), m.group(12)))
n, c, w, beta, s2 = params
K = len(recs)
with open(os.path.join(d, "All.lean"), "w") as f:
    for k, *_ in recs:
        f.write("import %s.C%d\n" % (mod, k))
    f.write("import PDCert.SoundS\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\nnamespace %s\nopen PDCert PDCert.SoundS\n\n" % mod)
    f.write("/-- The chunk records (rows, packed factor rows, reversed rows, states). -/\n")
    k0, a0, sIn0, sOut0 = recs[0]
    f.write("noncomputable def ch0 : Chunk := ⟨%d, M%d, U%d, Vseg%d,\n    %s,\n    %s⟩\n\n" % (a0, k0, k0, k0, sIn0, sOut0))
    f.write("noncomputable def chs : List Chunk := [\n")
    f.write(",\n".join("  ⟨%d, M%d, U%d, Vseg%d,\n    %s,\n    %s⟩" % (a, k, k, k, sIn, sOut) for (k, a, sIn, sOut) in recs[1:]))
    f.write("]\n\n")
    f.write("/-- The matrix (lower triangle, rows in order). -/\nnoncomputable def Mat : List (List Int) := catM (ch0 :: chs)\n\n")
    f.write("def ListAll (P : Chunk → Prop) : List Chunk → Prop\n  | [] => True\n  | a :: l => P a ∧ ListAll P l\n\n")
    f.write("theorem ListAll.mem {P : Chunk → Prop} : ∀ {l : List Chunk}, ListAll P l → ∀ ch ∈ l, P ch\n")
    f.write("  | [], _, ch, h => by simp at h\n")
    f.write("  | _ :: _, ⟨ha, hl⟩, ch, h => by\n    rcases List.mem_cons.mp h with h | h\n    · subst h; exact ha\n    · exact ListAll.mem hl ch h\n\n")
    f.write("theorem chunks_ok : ∀ ch ∈ ch0 :: chs, PDCert.Fast.chunkOKS %d %d %d %d %d ch.a ch.M ch.U ch.Vseg V ch.sIn ch.sOut = true :=\n" % (n, c, w, beta, s2))
    f.write("  ListAll.mem (P := fun ch => PDCert.Fast.chunkOKS %d %d %d %d %d ch.a ch.M ch.U ch.Vseg V ch.sIn ch.sOut = true)\n" % (n, c, w, beta, s2))
    f.write("    ⟨" + ", ".join("chunk%d" % k for k, *_ in recs) + ", trivial⟩\n\n")
    f.write("theorem linked_ok : linked (List.replicate %d 0) (ch0 :: chs) = true := by decide +kernel\n\n" % n)
    f.write("theorem len_ok : (catM (ch0 :: chs)).length = %d := by decide +kernel\n\n" % n)
    f.write("theorem V_ok : catV (ch0 :: chs) = V := by decide +kernel\n\n")
    f.write("theorem params_ok : (Nat.blt 0 %d && Nat.blt 0 %d && Nat.blt (Nat.mul %d (Nat.mul 4 (Nat.mul %d %d))) (Nat.shiftLeft 1 %d)) = true := by decide +kernel\n\n" % (c, n, n, beta, beta, w))
    f.write("/-- **The matrix is positive definite** (over integer vectors). -/\n")
    f.write("theorem Mat_posDef : PosDefZ (symOf Mat) %d :=\n" % n)
    f.write("  posDef_of_chunks %d %d %d %d %d V ch0 chs params_ok chunks_ok linked_ok rfl rfl len_ok V_ok\n\n" % (n, c, w, beta, s2))
    f.write("#print axioms Mat_posDef\n\nend %s\n" % mod)
# append All to build.sh if missing
b = os.path.join(d, "build.sh")
sb = open(b).read()
if "run All" not in sb:
    open(b, "a").write("[ -z \"$CHUNKS\" ] && run All\n")
print("wrote", os.path.join(d, "All.lean"), "chunks", K)
