#!/usr/bin/env python3
"""Positive-definiteness certificate for a sector's B (= Bz), on the link's own data.

usage: bcert.py PDNAME LINKJSON
Writes certs/Cert/PDNAME/{BV, BD<k>, BC<k>, BAll}.lean. The chunk theorems check the rows LB<k>
(the link's Bz data, from L<k>.lean), so BAll can state `PosDefZ (symOf Bz) n` for the same `Bz`
that appears in `sector_statement`. Chunk boundaries are the link's (read from the C<k>.lean files).
"""
import sys, os, re, glob, json, time
sys.set_int_max_str_digits(0)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pdcert import scaled_cert
from kron import kron_pack

ROOT = os.environ.get("CERT_ROOT", "/home/claude/lean7-sectors")
pd, lj = sys.argv[1], sys.argv[2]
t0 = time.time()
d = os.path.join(ROOT, "certs", "Cert", pd)
mod = "Cert.%s" % pd
L = json.load(open(lj)); n = L["n"]; Bl = L["Bz_lower"]
M = [[Bl[max(i, j)][min(i, j)] for j in range(n)] for i in range(n)]
starts = {}
for p in glob.glob(d + "/C*.lean"):
    m = re.search(r"chunkOKS (\d+) \d+ \d+ \d+ \d+ (\d+) M(\d+) ", open(p).read())
    starts[int(m.group(3))] = int(m.group(2))
K = len(starts); bounds = [starts[c] for c in range(K)] + [n]
assert bounds[0] == 0 and all(bounds[c] < bounds[c + 1] for c in range(K))
# the L<k> rows must be exactly these rows
for c in range(K):
    assert os.path.exists(os.path.join(d, "L%d.lean" % c))

c_, s2, Lf, Ef = scaled_cert(M)
# L L^T does not change if the columns of L are permuted. Put the column with the most distinct values first
# and the next one last, so that the packed rows U i (lowest digit: column 0) and V j (lowest digit: column
# n-1) differ in their low 64 bits; the kernel caches computations under a hash of those bits.
dist = [len(set(r[j] for r in Lf)) for j in range(n)]
order = sorted(range(n), key=lambda j: -dist[j])
perm = list(range(n))
if n >= 2:   # (a 1 x 1 block has nothing to reorder)
    c0 = order[0]; perm[0], perm[c0] = perm[c0], perm[0]
    c1 = next(j for j in order[1:] if perm.index(j) != 0)
    p1 = perm.index(c1); perm[n - 1], perm[p1] = perm[p1], perm[n - 1]
Lf = [[r[perm[j]] for j in range(n)] for r in Lf]
w, beta, U, V = kron_pack(n, Lf)
assert n * 4 * beta * beta < (1 << w)
E = [[int(Ef[i, j]) for j in range(i + 1)] for i in range(n)]
S = {n: [0] * n}; acc = [0] * n
for i in range(n - 1, -1, -1):
    row = E[i]
    if not (sum(abs(x) for x in row[:i]) + acc[i] < row[i]):
        raise SystemExit("row %d fails" % i)
    acc = [acc[j] + abs(row[j]) for j in range(i)]
    S[i] = acc
assert S[0] == []
assert n < 8 or (len(set(u & ((1 << 64) - 1) for u in U)) > n // 2 and len(set(v & ((1 << 64) - 1) for v in V)) > n // 2), "packed rows look alike"

def nl(x): return "(nat_lit 0x%x)" % x
hdr = "import PDCert.Fast\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\nnamespace %s\n\n" % mod
with open(os.path.join(d, "BV.lean"), "w") as f:
    f.write(hdr)
    for k in range(K):
        f.write("noncomputable def BVseg%d : List Nat :=\n[" % k + ",\n ".join(nl(x) for x in V[bounds[k]:bounds[k + 1]]) + "]\n\n")
    f.write("noncomputable def BV : List Nat :=\n[" + ",\n ".join(nl(x) for x in V) + "]\n\n")
    f.write("end %s\n" % mod)
for k in range(K):
    lo, hi = bounds[k], bounds[k + 1]
    with open(os.path.join(d, "BD%d.lean" % k), "w") as f:
        f.write(hdr)
        f.write("noncomputable def BU%d : List Nat :=\n[" % k + ",\n ".join(nl(x) for x in U[lo:hi]) + "]\n\n")
        f.write("end %s\n" % mod)
    with open(os.path.join(d, "BC%d.lean" % k), "w") as f:
        f.write("import %s.BV\nimport %s.BD%d\nimport %s.L%d\n\nset_option maxRecDepth 100000\n\nnamespace %s\n\n" % (mod, mod, k, mod, k, mod))
        f.write("theorem bchunk%d : PDCert.Fast.chunkOKS %d %d %d %d %d %d LB%d BU%d BVseg%d BV\n    [%s]\n    [%s] = true := by decide +kernel\n\n"
                % (k, n, c_, w, beta, s2, lo, k, k, k, ", ".join(str(x) for x in S[hi]), ", ".join(str(x) for x in S[lo])))
        f.write("#print axioms bchunk%d\n\nend %s\n" % (k, mod))
with open(os.path.join(d, "BAll.lean"), "w") as f:
    f.write("import %s.Link\n" % mod)
    for k in range(K):
        f.write("import %s.BC%d\n" % (mod, k))
    f.write("import PDCert.SoundS\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\nnamespace %s\nopen PDCert PDCert.SoundS PDCert.Link\n\n" % mod)
    f.write("/-- Chunks of the certificate for `B`; their rows are the link's `Bz` rows `LB<k>`. -/\n")
    f.write("noncomputable def bch0 : Chunk := ⟨0, LB0, BU0, BVseg0,\n    [%s],\n    [%s]⟩\n\n" % (", ".join(str(x) for x in S[bounds[1]]), ", ".join(str(x) for x in S[0])))
    f.write("noncomputable def bchs : List Chunk := [\n" + ",\n".join(
        "  ⟨%d, LB%d, BU%d, BVseg%d,\n    [%s],\n    [%s]⟩" % (bounds[k], k, k, k, ", ".join(str(x) for x in S[bounds[k + 1]]), ", ".join(str(x) for x in S[bounds[k]]))
        for k in range(1, K)) + "]\n\n")
    f.write("theorem bchunks_ok : ∀ ch ∈ bch0 :: bchs, PDCert.Fast.chunkOKS %d %d %d %d %d ch.a ch.M ch.U ch.Vseg BV ch.sIn ch.sOut = true :=\n" % (n, c_, w, beta, s2))
    f.write("  ListAll.mem (P := fun ch => PDCert.Fast.chunkOKS %d %d %d %d %d ch.a ch.M ch.U ch.Vseg BV ch.sIn ch.sOut = true)\n" % (n, c_, w, beta, s2))
    f.write("    ⟨" + ", ".join("bchunk%d" % k for k in range(K)) + ", trivial⟩\n\n")
    f.write("theorem blinked_ok : linked (List.replicate %d 0) (bch0 :: bchs) = true := by decide +kernel\n\n" % n)
    f.write("theorem blen_ok : (catM (bch0 :: bchs)).length = %d := by decide +kernel\n\n" % n)
    f.write("theorem bV_ok : catV (bch0 :: bchs) = BV := by decide +kernel\n\n")
    f.write("theorem bparams_ok : (Nat.blt 0 %d && Nat.blt 0 %d && Nat.blt (Nat.mul %d (Nat.mul 4 (Nat.mul %d %d))) (Nat.shiftLeft 1 %d)) = true := by decide +kernel\n\n" % (c_, n, n, beta, beta, w))
    f.write("theorem B_posDef_cat : PosDefZ (symOf (catM (bch0 :: bchs))) %d :=\n" % n)
    f.write("  posDef_of_chunks %d %d %d %d %d BV bch0 bchs bparams_ok bchunks_ok blinked_ok rfl rfl blen_ok bV_ok\n\n" % (n, c_, w, beta, s2))
    f.write("/-- The rows of this certificate are the link's `Bz` rows. -/\ntheorem bM_eq : catM (bch0 :: bchs) = Bz := rfl\n\n")
    f.write("/-- **`B` is positive definite**, for the same `Bz` as in `sector_statement`. -/\n")
    f.write("theorem B_posDef : PosDefZ (symOf Bz) %d := by\n  rw [← bM_eq]; exact B_posDef_cat\n\n" % n)
    f.write("#print axioms B_posDef\n\n")
    f.write("end %s\n" % mod)
info = dict(pd=pd, n=n, K=K, c=c_, s2=s2, w=w, beta=beta, gen_s=round(time.time() - t0, 1))
print("BCERT_OK", json.dumps(info), flush=True)
