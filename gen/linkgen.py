#!/usr/bin/env python3
"""Emit the Lean link modules for one sector (see PDCert/Link.lean).

usage: linkgen.py PDNAME LINKJSON MJSON
  PDNAME  the certificate directory certs/Cert/PDNAME (chunk files C<k>.lean, data D<k>.lean, All.lean)
Writes certs/Cert/PDNAME/{LV, L<k>, K<k>, Link}.lean after checking the identity
  g*M = t2d*(qnr*Bz - qd*Cz) + kap*Y*Y^T   (lower triangle; qnr = qn*rho, kap = qd*rho*t2n)
exactly in Python first.
"""
import sys, os, re, glob, json, hashlib
sys.set_int_max_str_digits(0)
from flint import fmpz_mat

ROOT = os.environ.get("CERT_ROOT", "/home/claude/lean7-sectors")
pd, lj, mj = sys.argv[1], sys.argv[2], sys.argv[3]
d = os.path.join(ROOT, "certs", "Cert", pd)
mod = "Cert.%s" % pd
L = json.load(open(lj)); M = json.load(open(mj))["M"]
n, k = L["n"], L["k"]
qn, qd, rho, t2n, t2d, g = L["qn"], L["qd"], L["rho"], L["t2n"], L["t2d"], L["g"]
qnr, kap = qn * rho, qd * rho * t2n
tq, tc = t2d * qnr, t2d * qd
Bz, Cz, Y = L["Bz_lower"], L["Cz_lower"], L["Y"]
assert len(M) == n and len(Bz) == n and len(Cz) == n and len(Y) == n and all(len(r) == k for r in Y)

# exact pre-check of the identity on the lower triangle
Yf = fmpz_mat(n, k, [v for r in Y for v in r]); G = Yf * Yf.transpose()
bad = 0
for i in range(n):
    for j in range(i + 1):
        if g * M[i][j] != t2d * (qnr * Bz[i][j] - qd * Cz[i][j]) + kap * int(G[i, j]):
            bad += 1
assert bad == 0, "identity fails at %d entries" % bad
del G
print("identity holds exactly on all %d lower-triangle entries" % (n * (n + 1) // 2), flush=True)

# chunk starts from the certificate
starts = {}
for p in glob.glob(d + "/C*.lean"):
    m = re.search(r"chunkOKS (\d+) \d+ \d+ \d+ \d+ (\d+) M(\d+) ", open(p).read())
    assert int(m.group(1)) == n
    starts[int(m.group(3))] = int(m.group(2))
K = len(starts)
bounds = [starts[c] for c in range(K)] + [n]
assert bounds[0] == 0 and all(bounds[c] < bounds[c + 1] for c in range(K))

# packing of Y
# k + 2 digits per row: salts beta+i+1 (lowest) and beta-i-1 (highest) around Y_i + beta
beta = max(1 + max((abs(v) for r in Y for v in r), default=0), n + 2)
kk = k + 2
w = 1
while not (kk * 4 * beta * beta < (1 << w)):
    w += 1
U = []; V = []
for i, r in enumerate(Y):
    ds = [beta + i + 1] + [v + beta for v in r] + [beta - i - 1]
    assert all(0 <= x < 2 * beta for x in ds) and len(ds) == kk
    U.append(sum(x << (w * l) for l, x in enumerate(ds)))
    V.append(sum(x << (w * (kk - 1 - l)) for l, x in enumerate(ds)))
assert len(set(u & ((1 << 64) - 1) for u in U)) == n and len(set(v & ((1 << 64) - 1) for v in V)) == n

def lit(v):
    v = int(v); return ("p! %d" % v) if v >= 0 else ("n! %d" % (-v - 1))
def nl(x): return "(nat_lit 0x%x)" % x
hdr = "import PDCert.Link\n\nset_option maxRecDepth 100000\n\nnamespace %s\n\n" % mod
macros = "local macro \"p!\" k:num : term => `(Int.ofNat (nat_lit $k))\nlocal macro \"n!\" k:num : term => `(Int.negSucc (nat_lit $k))\n\n"

with open(os.path.join(d, "LV.lean"), "w") as f:
    f.write(hdr)
    for c in range(K):
        f.write("noncomputable def LVseg%d : List Nat :=\n[" % c + ",\n ".join(nl(x) for x in V[bounds[c]:bounds[c + 1]]) + "]\n\n")
    # one flat list for the columns: the kernel walks it once per row, and a chain of `++` is much slower to walk
    f.write("noncomputable def LV : List Nat :=\n[" + ",\n ".join(nl(x) for x in V) + "]\n\n")
    f.write("end %s\n" % mod)
for c in range(K):
    lo, hi = bounds[c], bounds[c + 1]
    with open(os.path.join(d, "L%d.lean" % c), "w") as f:
        f.write(hdr + macros)
        f.write("noncomputable def LB%d : List (List Int) :=\n[" % c + ",\n ".join("[" + ", ".join(lit(Bz[i][j]) for j in range(i + 1)) + "]" for i in range(lo, hi)) + "]\n\n")
        f.write("noncomputable def LC%d : List (List Int) :=\n[" % c + ",\n ".join("[" + ", ".join(lit(Cz[i][j]) for j in range(i + 1)) + "]" for i in range(lo, hi)) + "]\n\n")
        f.write("noncomputable def LU%d : List Nat :=\n[" % c + ",\n ".join(nl(x) for x in U[lo:hi]) + "]\n\n")
        f.write("end %s\n" % mod)
    with open(os.path.join(d, "K%d.lean" % c), "w") as f:
        f.write("import %s.D%d\nimport %s.L%d\nimport %s.LV\n\nset_option maxRecDepth 100000\n\nnamespace %s\n\n" % (mod, c, mod, c, mod, mod))
        f.write("theorem lchunk%d : PDCert.Link.lchunkOK %d %d %d %d %d %d %d %d M%d LB%d LC%d LU%d LVseg%d LV = true := by decide +kernel\n\n"
                % (c, k, w, beta, g, tq, tc, kap, lo, c, c, c, c, c))
        f.write("#print axioms lchunk%d\n\nend %s\n" % (c, mod))

params = "%d %d %d %d %d %d %d" % (k, w, beta, g, tq, tc, kap)
with open(os.path.join(d, "Link.lean"), "w") as f:
    f.write("import %s.All\n" % mod)
    for c in range(K):
        f.write("import %s.K%d\n" % (mod, c))
    f.write("\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\nnamespace %s\nopen PDCert PDCert.SoundS PDCert.Link\n\n" % mod)
    isblock = L.get("kind") == "block"
    SN = "block_statement" if isblock else "sector_statement"
    if isblock:
        f.write("/-! Block test %s (parity types %s, q = %d/%d): n = %d, k = %d. Data: `Bz` = the Gram matrix `G`, `Cz` = `C` (lower\n"
                "triangles), `Y = G V` (n × k, packed in `LU`), `V` an exact basis of the null space of `C - G`; `rho = 1`.\n"
                "`tq = t2d * qn`, `tc = t2d * qd`, `kap = qd * t2n`, `t2d = %d`, `t2n = %d`, `g = %d`. -/\n\n"
                % (L["label"], ",".join(L["types"]), qn, qd, n, k, t2d, t2n, g))
    else:
     f.write("/-! Sector %s %s: n = %d, k = %d. Data: `Bz`, `Cz` (lower triangles), `Y` (n × k, packed in `LU` between two salt digits).\n"
            "`tq = t2d * qn * rho` (qn = %d), `tc = t2d * qd` (qd = %d), `kap = qd * rho * t2n`, `t2d = %d`, `t2n = %d`, `g = %d`,\n"
            "`rho` (%d bits) = %d. -/\n\n" % (L["kind"], ",".join(L["types"]), n, k, qn, qd, t2d, t2n, g, rho.bit_length(), rho))
    f.write("noncomputable def lch0 : LChunk := ⟨0, M0, LB0, LC0, LU0, LVseg0⟩\n\n")
    f.write("noncomputable def lchs : List LChunk := [\n" + ",\n".join("  ⟨%d, M%d, LB%d, LC%d, LU%d, LVseg%d⟩" % (bounds[c], c, c, c, c, c) for c in range(1, K)) + "]\n\n")
    f.write("/-- The sector's `B` (`Bz`) and `rho * C` (`Cz`), lower triangles. -/\n")
    f.write("noncomputable def Bz : List (List Int) := catLB (lch0 :: lchs)\nnoncomputable def Cz : List (List Int) := catLC (lch0 :: lchs)\n\n")
    f.write("def LListAll (P : LChunk → Prop) : List LChunk → Prop\n  | [] => True\n  | a :: l => P a ∧ LListAll P l\n\n")
    f.write("theorem LListAll.mem {P : LChunk → Prop} : ∀ {l : List LChunk}, LListAll P l → ∀ ch ∈ l, P ch\n")
    f.write("  | [], _, ch, h => by simp at h\n  | _ :: _, ⟨ha, hl⟩, ch, h => by\n    rcases List.mem_cons.mp h with h | h\n    · subst h; exact ha\n    · exact LListAll.mem hl ch h\n\n")
    f.write("theorem lchunks_ok : ∀ ch ∈ lch0 :: lchs, lchunkOK %s ch.a ch.M ch.Bs ch.Cs ch.U ch.Vseg LV = true :=\n" % params)
    f.write("  LListAll.mem (P := fun ch => lchunkOK %s ch.a ch.M ch.Bs ch.Cs ch.U ch.Vseg LV = true)\n" % params)
    f.write("    ⟨" + ", ".join("lchunk%d" % c for c in range(K)) + ", trivial⟩\n\n")
    f.write("theorem ladj_ok : ladj (lch0 :: lchs) = true := by decide +kernel\n\n")
    f.write("theorem lV_ok : catLV (lch0 :: lchs) = LV := by decide +kernel\n\n")
    f.write("theorem lM_eq : catLM (lch0 :: lchs) = Mat := rfl\n\n")
    f.write("theorem lparams_ok : (Nat.blt 0 %d && Nat.blt %d %d && Nat.blt (Nat.mul (%d + 2) (Nat.mul 4 (Nat.mul %d %d))) (Nat.shiftLeft 1 %d)) = true := by decide +kernel\n\n"
            % (g, n, beta, k, beta, beta, w))
    f.write("theorem llen_ok : (catLM (lch0 :: lchs)).length = %d := by rw [lM_eq]; exact len_ok\n\n" % n)
    f.write("/-- **Positive definiteness of the sector's test matrix** (scaled by `qd * rho * t2d > 0`):\n"
            "`tq B - tc (rho C) + kap Y Yᵀ` (`tq = t2d qn rho`, `tc = t2d qd`), with `Y` the `n × k` matrix decoded from `LU`. -/\n")
    f.write("theorem sector_posDef : PosDefZ (fun i j => (%d : Int) * symOf Bz i j - (%d : Int) * symOf Cz i j\n"
            "    + (%d : Int) * sumTo (fun l => Yd %d %d %d (catLU (lch0 :: lchs)) i l * Yd %d %d %d (catLU (lch0 :: lchs)) j l) %d) %d :=\n"
            % (tq, tc, kap, w, beta, k, w, beta, k, k, n))
    f.write("  posDef_link %d %s LV lch0 lchs lparams_ok lchunks_ok ladj_ok rfl llen_ok lV_ok (by rw [lM_eq]; exact Mat_posDef)\n\n" % (n, params))
    if isblock:
        f.write("/-- **The block's rank-lift test**, in integer form: some integer `n × k` matrix `Y` makes\n"
                "`tq G - tc C + kap Y Yᵀ` positive definite (`tq = t2d qn`, `tc = t2d qd`); dividing by `qd t2d` gives\n"
                "`q G - C + Y' Y'ᵀ ≻ 0` with `q = qn/qd`, `Y' = 2^J Y` (`t2n/t2d = 4^J`). -/\n")
    else:
        f.write("/-- **Statement A(b) for this sector**, in integer form: some integer `n × k` matrix `Y` makes\n"
                "`tq B - tc (rho C) + kap Y Yᵀ` positive definite (`tq = t2d qn rho`, `tc = t2d qd`); dividing by `qd rho t2d` gives\n"
                "`q B - C + Y' Y'ᵀ ≻ 0` with `q = qn/qd`, `Y' = 2^J Y` (`t2n/t2d = 4^J`). -/\n")
    f.write("theorem %s : ∃ Y : Nat → Nat → Int, PosDefZ (fun i j => (%d : Int) * symOf Bz i j - (%d : Int) * symOf Cz i j\n"
            "    + (%d : Int) * sumTo (fun l => Y i l * Y j l) %d) %d :=\n  ⟨_, sector_posDef⟩\n\n" % (SN, tq, tc, kap, k, n))
    f.write("#print axioms %s\n\nend %s\n" % (SN, mod))

info = dict(pd=pd, n=n, k=k, K=K, w=w, beta=beta, J=L["J"], g=g, t2n=t2n, t2d=t2d, qn=qn, qd=qd, tq=tq, tc=tc, kap=kap, rho_bits=rho.bit_length(),
            sha256_link=hashlib.sha256(open(lj, "rb").read()).hexdigest(), sha256_M=hashlib.sha256(open(mj, "rb").read()).hexdigest())
json.dump(info, open(os.path.join(d, "link_info.json"), "w"), indent=1)
print("LINKGEN_OK", json.dumps(info), flush=True)
