# Test for the cross-lattice (4.6.12, spin 3/2) spin-block certificates (Long Table aklt-gaps, item cross-s3/2).
# Rebuilds the seven SU(2) highest-weight blocks of the pencil B = diag(N^T Gb N, N^T Gbp N), C = [[0, N^T X N], [., 0]]
# exactly (the construction of gen/dump_cross.py), and checks: exact SU(2) equivariance; block sizes; that the
# blocks' integer matrices are the ones encoded in the Lean data (SHA-256 of the lower triangles of Bz and Cz, after
# removing the common gcd); the null counts k_J (exact rank) and sum (2J+1) k_J = 256; and, in floating point only,
# that the largest pencil eigenvalue below 1 is 0.19973845 (spin 1) and below 1/5 in every block. Exits non-zero on failure.
import sys, json, hashlib
from math import comb, gcd
from functools import reduce, lru_cache
import numpy as np
from flint import fmpz_mat


def gram(verts, edges, free):
    nv = len(verts); vi = {v: i for i, v in enumerate(verts)}; nxt = [0] * nv
    def port(v):
        i = vi[v]; p = 3 * i + nxt[i]; nxt[i] += 1; return p
    bonds = [(port(u), port(w)) for (u, w) in edges]; fp = [port(v) for v in free]
    assert all(c == 3 for c in nxt)
    nf, nb, cols = len(free), len(bonds), []
    for f in range(2 ** nf):
        base = 0
        for k in range(nf):
            if (f >> (nf - 1 - k)) & 1: base |= 1 << fp[k]
        d = {}
        for ch in range(2 ** nb):
            bits, sg = base, 1
            for k, (p, q) in enumerate(bonds):
                if (ch >> k) & 1: bits |= 1 << q; sg = -sg
                else: bits |= 1 << p
            w = tuple(sum((bits >> (3 * i + s)) & 1 for s in range(3)) for i in range(nv))
            d[w] = d.get(w, 0) + sg
        cols.append(d)
    W = {}
    for d in cols:
        for w in d:
            x = 1
            for wv in w: x *= 3 // comb(3, wv)
            W[w] = x
    return [[sum(c * cb.get(w, 0) * W[w] for w, c in ca.items()) for cb in cols] for ca in cols]


Lv = ['b1', 'b2', 'b3', 'b4', 't1', 't2', 't3', 't4']
Le = [('b1', 'b2'), ('b2', 'b3'), ('b3', 'b4'), ('b4', 'b1'), ('t1', 't2'), ('t2', 't3'), ('t3', 't4'), ('t4', 't1'), ('b1', 't1')]
Lf = ['b2', 'b3', 't2', 't3', 'b4', 't4']
Cv = ['bl', 'br', 'tr', 'tl']; Ce = [('bl', 'br'), ('br', 'tr'), ('tr', 'tl'), ('tl', 'bl')]; Cf = ['bl', 'tl', 'br', 'tr']
GLp, GCp = gram(Lv, Le, Lf), gram(Cv, Ce, Cf)
mL = max(abs(v) for r in GLp for v in r); mC = max(abs(v) for r in GCp for v in r)
BOUND = 16 * mL * mC * mL
assert 64 * 64 * BOUND < 2 ** 62           # no int64 overflow below
GL = np.array(GLp, dtype=np.int64); GC = np.array(GCp, dtype=np.int64); GR = GL
gl, gc, gr = GL.reshape((2,) * 12), GC.reshape((2,) * 8), GR.reshape((2,) * 12)
EP = np.array([[0, 1], [-1, 0]], dtype=np.int64); E4 = (EP,) * 4
X = np.einsum('abcdefABCDEF,ghijklmn,opqrstuvwxyz,eg,fh,my,nz->abcdijopqrstABCDEFkluvwx', gl, gc, gr, *E4, optimize='greedy').reshape(4096, 4096)
gE = np.einsum('abcdefABCDEF,ghijGHIJ,eg,fh,EG,FH->abcdijABCDIJ', gl, gc, *E4, optimize='greedy').reshape(64, 64)
gF = np.einsum('klmnKLMN,uvwxyzUVWXYZ,my,nz,MY,NZ->kluvwxKLUVWX', gc, gr, *E4, optimize='greedy').reshape(64, 64)
Gb, Gbp = np.kron(gE, GR), np.kron(GL, gF)
assert max(int(np.abs(M).max()) for M in (X, Gb, Gbp)) <= BOUND

ar = np.arange(4096)
def commutes(M, up):
    A = np.zeros_like(M); B = np.zeros_like(M)
    for i in range(12):
        bit = 1 << (11 - i); hi = ar[(ar & bit) != 0]; lo = hi ^ bit
        if up: A[hi, :] += M[lo, :]; B[:, lo] += M[:, hi]
        else: A[lo, :] += M[hi, :]; B[:, hi] += M[:, lo]
    return bool((A == B).all())
ok_su2 = all(commutes(M, u) for M in (Gb, Gbp, X) for u in (True, False))
print("SU(2) equivariance exact:", ok_su2)

@lru_cache(None)
def rec(a, b, top):
    if a >= b: return [((), ())]
    out = []
    if top:
        for arcs, fr in rec(a + 1, b, True): out.append((arcs, (a,) + fr))
    for c in range(a + 1, b, 2):
        for ia, fa in rec(a + 1, c, False):
            for ib, fb in rec(c + 1, b, top): out.append((((a, c),) + ia + ib, fa + fb))
    return out
HW = {}
for arcs, fr in rec(0, 12, True):
    vec = {sum(1 << (11 - p) for p in fr): 1}
    for (p, q) in arcs:
        nv = {}
        for s, c in vec.items():
            nv[s | (1 << (11 - q))] = nv.get(s | (1 << (11 - q)), 0) + c
            nv[s | (1 << (11 - p))] = nv.get(s | (1 << (11 - p)), 0) - c
        vec = nv
    HW.setdefault(len(fr) // 2, []).append(vec)
hd = [len(HW[j]) for j in range(7)]
ok_hw = hd == [132, 297, 275, 154, 54, 11, 1]
for j in HW:
    for v in HW[j]:
        out = {}
        for s, c in v.items():
            for i in range(12):
                if not s & (1 << (11 - i)): out[s | (1 << (11 - i))] = out.get(s | (1 << (11 - i)), 0) + c
        ok_hw = ok_hw and all(x == 0 for x in out.values())
print("highest-weight dims", hd, "S+ N = 0:", ok_hw)

def sandwich(A, N):
    out = [[0] * len(N) for _ in N]
    for b, v in enumerate(N):
        ks = list(v); col = A[:, ks] @ np.array([v[k] for k in ks], dtype=np.int64)
        for a, u in enumerate(N): out[a][b] = sum(c * int(col[s]) for s, c in u.items())
    return out

H = {0: 'd820169a93636b9786119273132b7afc63fc1b0a3b9c40f40362b3d0b4d2a8d3',
     1: '0aa4049fcb905d69ee74e4447f251a7c9f3daef606bcb0d29449c3ada06d0c6f',
     2: 'bd211718e804a647bc62e09f5ba94e440b0d0ab898e2ffc98036919c1d815491',
     3: '1b607d90157d71005ab0a0b1091eff163d18da08e1b4fcec822ddae653d18d7e',
     4: '715f109a6a199b8a7940a7c3e2b42b986eb12b593078a7ce45e7d07950a7de40',
     5: 'd3f48375c4501ad5383701ba37c87ac2b947b8236a65d9368c3b5a077817dc11',
     6: '73514eb4ea26fe7a5e60f1932ca2d896f7626342fcbf191cedde6b7b5b02dd04'}
KX = [14, 28, 20, 7, 1, 0, 0]
ok, top = ok_su2 and ok_hw, []
for J in range(7):
    N = HW[J]; h = len(N); n = 2 * h
    Gh, Gp, Xh = sandwich(Gb, N), sandwich(Gbp, N), sandwich(X, N)
    B = [[0] * n for _ in range(n)]; C = [[0] * n for _ in range(n)]
    for i in range(h):
        for j in range(h):
            B[i][j], B[h + i][h + j], C[i][h + j], C[h + j][i] = Gh[i][j], Gp[i][j], Xh[i][j], Xh[i][j]
    g0 = reduce(gcd, [v for r in B + C for v in r])
    B = [[v // g0 for v in r] for r in B]; C = [[v // g0 for v in r] for r in C]
    hsh = hashlib.sha256(json.dumps([[r[:i + 1] for i, r in enumerate(B)], [r[:i + 1] for i, r in enumerate(C)]],
                                    separators=(',', ':')).encode()).hexdigest()
    k = n - (fmpz_mat(B) - fmpz_mat(C)).rank()
    sc = 2.0 ** -max(abs(v) for r in B for v in r).bit_length()
    Lc = np.linalg.inv(np.linalg.cholesky(np.array(B, dtype=float) * sc))
    mu = np.sort(np.linalg.eigvalsh(Lc @ (np.array(C, dtype=float) * sc) @ Lc.T))[::-1]
    t = float(mu[k]); top.append(t)
    good = hsh == H[J] and k == KX[J] and t < 0.2
    ok = ok and good
    print("J=%d n=%d k=%d data hash %s  largest eigenvalue below 1 (float) %.10f  %s" % (J, n, k, "matches" if hsh == H[J] else "DIFFERS", t, "ok" if good else "FAIL"))
s256 = sum((2 * J + 1) * KX[J] for J in range(7))
ok = ok and s256 == 256 and abs(max(top) - 0.19973845) < 1e-8 and top.index(max(top)) == 1
print("sum (2J+1) k_J =", s256, "; float eta =", "%.10f" % max(top), "in spin", top.index(max(top)))
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
