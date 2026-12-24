#!/usr/bin/env python3
"""Dump one SU(2) spin block of a kagome sector for the Lean pipeline (same formats as dump_sector2.py).

usage: dump_block.py KIND T1,T2[,T3] J OUT_M.json OUT_link.json
The block (B_J, rho C_J) comes from split_iter in su2-split/su2split.py, the code of the Arb run (its
SHA-256 is recorded). The null basis V is FLINT's exact nullspace of rho B_J - C_J with each column divided
by its gcd; it keeps a pivot row per column (a row where only that column is nonzero), listed as "piv".
Writes M (g*M = t2d*(qn*rho*Bz - qd*Cz) + qd*rho*t2n*Y*Y^T) and the link data; Y is the normalized lift
Bz V R with R R^T = 2 (V^T Bz V)^(-1) (R from a 256-bit Cholesky factor), rounded to integers at scale 2^s, not Bz V.
"""
import sys, os, json, math, hashlib
from functools import reduce
from math import gcd
sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
SPLIT = os.path.join(HERE, "..", "su2-split")
sys.path.insert(0, SPLIT)
import numpy as np
import su2split as S
from flint import fmpz_mat

kind = sys.argv[1]; ts = tuple(sys.argv[2].split(",")); Jw = int(sys.argv[3]); out, linkout = sys.argv[4], sys.argv[5]
code_sha = {f: hashlib.sha256(open(os.path.join(SPLIT, f), "rb").read()).hexdigest() for f in ("su2split.py", "builder.py")}
n_s, k_s, m_exp, kJ_exp = S.expected(kind, *ts)
qn, qd = (49, 1600) if kind == "pair" else (1, 20)
for J, BJ, CJ, rho in S.split_iter(kind, *ts, Js=[Jw], log=lambda *a: None):
    if J == Jw:
        break
else:
    raise SystemExit("no block J=%d" % Jw)
rho = int(rho)
Bz, Cz = S.to_fmpz(BJ), S.to_fmpz(CJ); n = Bz.nrows()
assert Bz == Bz.transpose() and Cz == Cz.transpose()
X, k = (Bz * rho - Cz).nullspace()
assert n == m_exp[J] and k == kJ_exp.get(J, 0), ("block size or null count differs from the characters", n, m_exp[J], k, kJ_exp.get(J))
cols = []
for l in range(k):
    c = [int(X[i, l]) for i in range(n)]
    g = reduce(gcd, c); cols.append([v // g for v in c])
V = fmpz_mat(n, k, [cols[l][i] for i in range(n) for l in range(k)])
assert (Bz * rho - Cz) * V == fmpz_mat(n, k, [0] * (n * k)) if k else True
piv = []
for l in range(k):
    p = next((i for i in range(n) if cols[l][i] != 0 and all(cols[l2][i] == 0 for l2 in range(k) if l2 != l)), None)
    assert p is not None, ("no pivot row for column", l)
    piv.append(p)
bits = lambda A: max(abs(int(A[i, j])).bit_length() for i in range(A.nrows()) for j in range(A.ncols()))
print("block", kind, ts, "J", J, "n", n, "k", k, "rho bits", rho.bit_length(), "Bz bits", bits(Bz), "Cz bits", bits(Cz),
      "V bits", bits(V) if k else 0, "max nnz/col", max((sum(1 for v in c if v) for c in cols), default=0), flush=True)
if k:
    # Normalized rank-lift: Y Y^T ~ 2 B V G^{-1} V^T B (G = V^T B V) whatever the conditioning of V. (The raw
    # Y = B V of dump_sector2.py makes the test matrix ill-conditioned here.) Any integer Y is valid.
    BV = Bz * V
    G = V.transpose() * BV
    # R with R R^T = 2 G^{-1}: R = sqrt(2) L^{-T}, L the Cholesky factor of G, in 256-bit arithmetic (cond(G)
    # reaches 4e14, beyond a double-precision G^{-1/2}); then Y = B V R by exact integer products, rounded to 40 bits.
    import mpmath as mp
    mp.mp.prec = 256
    Lc = mp.cholesky(mp.matrix([[int(G[i, j]) for j in range(k)] for i in range(k)]))
    R = mp.inverse(Lc).T * mp.sqrt(2)
    rmax = max(abs(R[i, j]) for i in range(k) for j in range(k))
    p = 100 - int(mp.floor(mp.log(rmax, 2)))
    Rint = fmpz_mat(k, k, [int(mp.nint(R[i, j] * mp.mpf(2) ** p)) for i in range(k) for j in range(k)])
    Yx = BV * Rint
    t = max(abs(int(Yx[i, j])).bit_length() for i in range(n) for j in range(k)) - 40
    if t > 0:
        half = 1 << (t - 1)
        Yi = [[(int(Yx[i, l]) + half) >> t for l in range(k)] for i in range(n)]
    else:
        Yi = [[int(Yx[i, l]) << (-t) for l in range(k)] for i in range(n)]
    s = p - t
    Ym = fmpz_mat(n, k, [v for r in Yi for v in r])
    print("lift: 256-bit Cholesky of G (k %d), R scale 2^%d, Y scale 2^%d, Y bits %d" %
          (k, p, s, max(abs(v) for r in Yi for v in r).bit_length()), flush=True)
    Js = -s
    t2n, t2d = (4 ** Js, 1) if Js >= 0 else (1, 4 ** (-Js))
    M = (Bz * (qn * rho) - Cz * qd) * t2d + (Ym * Ym.transpose()) * (qd * rho * t2n)
else:
    Yi = None; Js = 0; t2n, t2d = 1, 1
    M = Bz * (qn * rho) - Cz * qd
ent = [int(M[i, j]) for i in range(n) for j in range(n)]
g = reduce(gcd, ent)
Ml = [[int(M[i, j]) // g for j in range(n)] for i in range(n)]
print("scale J", Js, "M bits", max(abs(v) for row in Ml for v in row).bit_length(), "gcd bits", g.bit_length(), flush=True)
json.dump({"n": n, "k": k, "J": Js, "M": Ml}, open(out, "w"))
link = {"kind": kind, "types": list(ts), "spin": J, "sector_n": n_s, "sector_k": k_s, "n": n, "k": k, "qn": qn, "qd": qd,
        "rho": rho, "J": Js, "t2n": t2n, "t2d": t2d, "g": g, "code_sha256": code_sha,
        "formula": "g*M = t2d*(qn*rho*Bz - qd*Cz) + qd*rho*t2n*Y*Y^T; B = Bz, C = Cz/rho, Y ~ 2^s Bz V R, R R^T = 2 (V^T Bz V)^(-1), rounded (V integer basis of ker(rho*Bz - Cz))",
        "Bz_lower": [[int(Bz[i, j]) for j in range(i + 1)] for i in range(n)],
        "Cz_lower": [[int(Cz[i, j]) for j in range(i + 1)] for i in range(n)],
        "Y": Yi if k else [[] for i in range(n)],
        "V": [[cols[l][i] for l in range(k)] for i in range(n)],
        "piv": piv}
json.dump(link, open(linkout, "w"))
for p in (out, linkout):
    print("sha256", os.path.basename(p), hashlib.sha256(open(p, "rb").read()).hexdigest(), flush=True)
print("DUMP_OK", flush=True)
