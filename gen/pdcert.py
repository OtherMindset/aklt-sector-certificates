#!/usr/bin/env python3
"""Certificate generator for PDCert (integer LL^T + strictly diagonally dominant remainder).

Given an integer symmetric matrix M (n x n), find c = 2^(2t) and an integer lower-triangular L with
E = c*M - L L^T strictly diagonally dominant with positive diagonal. Checks the certificate exactly
(flint fmpz_mat) and emits Lean source.
"""
import sys, math, random, argparse
sys.set_int_max_str_digits(0)
import numpy as np
from flint import fmpz_mat

def to_fmpz(A):
    n, m = len(A), len(A[0])
    return fmpz_mat(n, m, [int(v) for row in A for v in row])

def exact_check(M, L, c):
    """Return (ok, min margin) for E = c M - L L^T strictly diagonally dominant."""
    n = len(M)
    Mf = to_fmpz(M); Lf = to_fmpz(L)
    E = Mf * c - Lf * Lf.transpose()
    ok = True; worst = None
    for i in range(n):
        row = [int(E[i, j]) for j in range(n)]
        d = row[i]; off = sum(abs(v) for j, v in enumerate(row) if j != i)
        marg = d - off
        if worst is None or marg < worst: worst = marg
        if marg <= 0: ok = False
    return ok, worst

def float_chol_cert(M, shift_frac=0.5, t_min=None, dense=False, seed=12345):
    """Float64 shifted Cholesky of the diagonally scaled matrix, rounded to integers at scale 2^t;
    t is the smallest value (found by bisection) for which the exact check passes. Returns (c, L, t, margin)."""
    n = len(M)
    Mi = [[int(v) for v in row] for row in M]
    e = [(abs(Mi[i][i]).bit_length() + 1) // 2 for i in range(n)]
    def fl(x, sh):
        b = abs(x).bit_length()
        if b > 900:
            return math.ldexp(float(x >> (b - 900)), b - 900 - sh)
        return math.ldexp(float(x), -sh)
    Ms = np.array([[fl(Mi[i][j], e[i] + e[j]) for j in range(n)] for i in range(n)])
    lam = np.linalg.eigvalsh(Ms)
    lmin = lam[0]
    if lmin <= 0:
        raise ValueError("matrix not positive definite in floating point (lmin=%g)" % lmin)
    s = shift_frac * lmin
    Lf = np.linalg.cholesky(Ms - s * np.eye(n))
    if dense:
        # random Householder reflection: L Q with Q orthogonal, so (LQ)(LQ)^T = L L^T; makes every
        # entry of the factor generic (no zero padding), which avoids kernel hash collisions
        rng = np.random.default_rng(seed)
        v = rng.standard_normal(n); v /= np.linalg.norm(v)
        Lf = Lf - 2.0 * np.outer(Lf @ v, v)
    ncol = (lambda i: n) if dense else (lambda i: i + 1)
    mant = [[math.frexp(Lf[i, j]) for j in range(ncol(i))] for i in range(n)]
    def build(t):
        L = [[0] * ncol(i) for i in range(n)]
        for i in range(n):
            for j in range(ncol(i)):
                m, ex = mant[i][j]
                v = int(m * (1 << 53))
                sh = ex - 53 + t + e[i]
                L[i][j] = (v << sh) if sh >= 0 else (v >> (-sh)) if v >= 0 else -((-v) >> (-sh))
        return L
    cache = {}
    def test(t):
        if t not in cache:
            L = build(t); c = 1 << (2 * t)
            Lfull = [row + [0] * (n - len(row)) for row in L]
            ok, marg = exact_check(Mi, Lfull, c)
            cache[t] = (ok, L, c, marg)
        return cache[t][0]
    # find an upper bound, then bisect for the smallest passing t (assumes monotonicity; verified at the end)
    hi = 0
    while not test(hi):
        hi = 2 * hi + 4
        if hi > 400: raise RuntimeError("no certificate found")
    lo = -1
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if test(mid): hi = mid
        else: lo = mid
    ok, L, c, marg = cache[hi]
    assert ok
    return c, L, hi, marg

def scaled_cert(M, shift_frac=0.5, dense=True, seed=12345):
    """Like float_chol_cert, but searches the coarsest factor: L' = round(2^p * diag(2^e) * Lf);
    if p >= 0: c = 4^p, s2 = 0; else c = 1, s2 = -2p, and E = c M - 2^s2 L' L'^T.
    Returns (c, s2, L', E as fmpz_mat)."""
    n = len(M)
    Mi = [[int(v) for v in row] for row in M]
    e = [(abs(Mi[i][i]).bit_length() + 1) // 2 for i in range(n)]
    def fl(x, sh):
        b = abs(x).bit_length()
        if b > 900:
            return math.ldexp(float(x >> (b - 900)), b - 900 - sh)
        return math.ldexp(float(x), -sh)
    Ms = np.array([[fl(Mi[i][j], e[i] + e[j]) for j in range(n)] for i in range(n)])
    lmin = np.linalg.eigvalsh(Ms)[0]
    if lmin <= 0: raise ValueError("not PD in floating point")
    Lf = np.linalg.cholesky(Ms - shift_frac * lmin * np.eye(n))
    if dense:
        rng = np.random.default_rng(seed)
        v = rng.standard_normal(n); v /= np.linalg.norm(v)
        Lf = Lf - 2.0 * np.outer(Lf @ v, v)
    mant = [[math.frexp(Lf[i, j]) for j in range(n)] for i in range(n)]
    Mf = to_fmpz(Mi)
    emin = min(e)
    def build(p):
        L = [[0] * n for i in range(n)]
        for i in range(n):
            for j in range(n):
                m, ex = mant[i][j]
                v = int(m * (1 << 53)); sh = ex - 53 + p + e[i]
                L[i][j] = (v << sh) if sh >= 0 else (v >> (-sh)) if v >= 0 else -((-v) >> (-sh))
        return L
    def test(p):
        L = build(p)
        c, s2 = (1 << (2 * p), 0) if p >= 0 else (1, -2 * p)
        Lq = to_fmpz(L)
        E = Mf * c - (Lq * Lq.transpose()) * (1 << s2)
        ok = all(int(E[i, i]) > sum(abs(int(E[i, j])) for j in range(n) if j != i) for i in range(n))
        return ok, (c, s2, L, E)
    # p such that the smallest-diagonal rows keep ~20 bits: start there and bisect
    lo = -emin - 8          # surely fails (entries ~ 2^-8 or less)
    hi = lo + 16
    while True:
        ok, res = test(hi)
        if ok: break
        lo, hi = hi, hi + 16
    best = res
    while hi - lo > 1:
        mid = (lo + hi) // 2
        ok, res = test(mid)
        if ok: hi, best = mid, res
        else: lo = mid
    return best

def lit(v):
    v = int(v)
    return ("p! %d" % v) if v >= 0 else ("n! %d" % (-v - 1))

def lean_list(rows):
    return "[" + ",\n ".join("[" + ", ".join(lit(v) for v in r) + "]" for r in rows) + "]"

def emit_lean(path, n, c, M, L, name="pd", checker="PDCert.check", tactic="decide +kernel", imports=("PDCert.Basic",), nothm=False):
    Mlow = [[int(M[i][j]) for j in range(i + 1)] for i in range(n)]
    with open(path, "w") as f:
        for im in imports:
            f.write("import %s\n" % im)
        f.write("\nset_option maxRecDepth 100000\n\nnamespace Bench\n\n")
        f.write("local macro \"p!\" k:num : term => `(Int.ofNat (nat_lit $k))\n")
        f.write("local macro \"n!\" k:num : term => `(Int.negSucc (nat_lit $k))\n\n")
        f.write("noncomputable def M : List (List Int) :=\n%s\n\n" % lean_list(Mlow))
        f.write("noncomputable def L : List (List Int) :=\n%s\n\n" % lean_list(L))
        if not nothm:
            f.write("theorem %s : %s %d %d M L = true := by %s\n\n" % (name, checker, n, c, tactic))
            f.write("#print axioms %s\n\n" % name)
        f.write("end Bench\n")

def synth(n, kind, seed):
    rng = random.Random(seed)
    if kind == "small":
        A = [[rng.randint(-3, 3) for _ in range(n)] for _ in range(n)]
    elif kind == "big":
        A = [[rng.randint(-(1 << 47), 1 << 47) for _ in range(n)] for _ in range(n)]
    else:
        raise ValueError(kind)
    Af = to_fmpz(A)
    P = Af * Af.transpose()
    M = [[int(P[i, j]) + (1 if i == j else 0) for j in range(n)] for i in range(n)]
    return M

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("n", type=int)
    ap.add_argument("kind")
    ap.add_argument("out")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--checker", default="PDCert.check")
    ap.add_argument("--tactic", default="decide +kernel")
    ap.add_argument("--nothm", action="store_true")
    a = ap.parse_args()
    M = synth(a.n, a.kind, a.seed)
    c, L, t, marg = float_chol_cert(M)
    maxM = max(abs(v) for r in M for v in r).bit_length()
    maxL = max(abs(v) for r in L for v in r).bit_length()
    print("n=%d kind=%s c=2^%d maxbits(M)=%d maxbits(L)=%d margin_bits=%d" % (a.n, a.kind, 2 * t, maxM, maxL, marg.bit_length()))
    emit_lean(a.out, a.n, c, M, L, checker=a.checker, tactic=a.tactic, nothm=a.nothm)
