#!/usr/bin/env python3
"""Dump the seven SU(2) spin blocks of the cross-lattice (4.6.12, spin 3/2) Pomata-Wei test for the Lean pipeline.

usage: dump_cross.py OUTDIR [--q 1/5] [--only J ...]

Writes OUTDIR/cross_j<J>_M.json and OUTDIR/cross_j<J>_link.json for J = 0..6 in the formats of gen/dump_block.py,
so that chunks.py, mkall.py, linkgen.py, bcert.py and nullgen_kz.py produce the Lean sources unchanged, and
OUTDIR/cross_blocks.json (a summary: sizes, null counts, hashes, float exploration).

The construction of the matrices is the one of the Long Table posts #mwsho9jl-gqcfud / #mwshmxzw-sgn2l3 (aklt-gaps,
item cross-s3/2), ported with exact integer arithmetic (Python integers; int64 only where a bound proved below
2^62 shows no overflow can occur):
  * L = two 4-cycles joined by an edge, C = a 4-cycle, R = mirror of L (arXiv:1911.01410v2, Fig. "cross", hexgap.tex
    lines 767-793); G_L, G_C, G_R the Gram matrices of the AKLT maps from the free virtual qubits of each cluster
    (spin-3/2 site = symmetric subspace of 3 qubits, Gram weight 1/C(3,w), scaled by 3 per vertex), bond singlets
    inside each cluster;
  * ran E' is spanned by the 4096 states with singlets on the two L-C bonds and the 12 other free qubits as labels
    (L: 4, C: 2, R: 6); ran F' likewise with singlets on the two C-R bonds (labels L: 6, C: 2, R: 4);
    Gb, Gbp = their Gram matrices, X = the cross Gram (all 4096 x 4096 integer);
  * Gb, Gbp commute with S+ and S- of the 12 label qubits and X intertwines them (checked exactly here);
  * highest-weight bases N_J (non-crossing partial matchings of the 12 labels, unmatched labels up; S+ N_J = 0
    checked exactly), h_J = 132, 297, 275, 154, 54, 11, 1 = C(12, 6-J) - C(12, 5-J).
Per block J the pencil is  B = Ghat_J = diag(N^T Gb N, N^T Gbp N),  C = Hhat_J = [[0, N^T X N], [N^T X^T N, 0]]
(order n = 2 h_J, integers, rho = 1, both divided by the gcd of all their entries). Its generalized eigenvalues are
+-sigma, sigma the cosines of the principal angles between ran E' and ran F' in that block; eigenvalue 1 = the
intersection. eta (arXiv:1911.01410, Sec. II, property 2) is the largest sigma in (0, 1).
The null basis V is FLINT's exact nullspace of B - C, each column divided by its gcd, with a pivot row per column.
M and Y are built exactly as in dump_block.py: g*M = t2d*(qn*rho*Bz - qd*Cz) + qd*rho*t2n*Y*Y^T with Y ~ 2^s Bz V R,
R R^T = 2 (V^T Bz V)^(-1) (256-bit Cholesky), rounded to 40 bits; any integer Y is valid for the Lean statement.
"""
import sys, os, json, math, hashlib, argparse, time
from math import comb, gcd
from functools import reduce, lru_cache
sys.set_int_max_str_digits(0)
import numpy as np
from flint import fmpz_mat

ap = argparse.ArgumentParser()
ap.add_argument("outdir")
ap.add_argument("--q", default="1/5")
ap.add_argument("--only", nargs="*", type=int)
a = ap.parse_args()
qn, qd = (int(x) for x in a.q.split("/"))
assert 0 < qn < qd and gcd(qn, qd) == 1
os.makedirs(a.outdir, exist_ok=True)
t00 = time.time()
code_sha = hashlib.sha256(open(os.path.abspath(__file__), "rb").read()).hexdigest()
LIM = 1 << 62


def gram(verts, edges, free):
    """Exact Gram matrix (Python ints) of the AKLT map from the free virtual qubits of one cluster.
    Ports: 3 virtual qubits per vertex, used in order by the listed bonds, then by the free list."""
    nv = len(verts); vi = {v: i for i, v in enumerate(verts)}; nxt = [0] * nv

    def port(v):
        i = vi[v]; p = 3 * i + nxt[i]; nxt[i] += 1; return p
    bonds = [(port(u), port(w)) for (u, w) in edges]; fp = [port(v) for v in free]
    assert all(c == 3 for c in nxt), "every vertex has degree 3 (bonds + free legs)"
    nf = len(free); nb = len(bonds); cols = []
    for f in range(2 ** nf):
        base = 0
        for k in range(nf):
            if (f >> (nf - 1 - k)) & 1:
                base |= 1 << fp[k]
        d = {}
        for ch in range(2 ** nb):
            bits = base; sg = 1
            for k, (p, q) in enumerate(bonds):
                if (ch >> k) & 1:
                    bits |= 1 << q; sg = -sg
                else:
                    bits |= 1 << p
            # symmetrization at each site: the state depends only on the Hamming weight of each vertex's 3 qubits
            w = tuple(sum((bits >> (3 * i + s)) & 1 for s in range(3)) for i in range(nv))
            d[w] = d.get(w, 0) + sg
        cols.append(d)
    W = {}
    for d in cols:
        for w in d:
            if w not in W:
                x = 1
                for wv in w:
                    x *= 3 // comb(3, wv)      # 3/C(3,w) in {3,1,1,3}: Dicke weight 1/C(3,w), scaled by 3 per vertex
                W[w] = x
    N = len(cols)
    G = [[sum(c * cols[b].get(w, 0) * W[w] for w, c in cols[a_].items()) for b in range(N)] for a_ in range(N)]
    return G


# ---- clusters, from the figure of arXiv:1911.01410v2 (hexgap.tex lines 767-793)
Lv = ['b1', 'b2', 'b3', 'b4', 't1', 't2', 't3', 't4']
Le = [('b1', 'b2'), ('b2', 'b3'), ('b3', 'b4'), ('b4', 'b1'), ('t1', 't2'), ('t2', 't3'), ('t3', 't4'), ('t4', 't1'), ('b1', 't1')]
Lf = ['b2', 'b3', 't2', 't3', 'b4', 't4']          # last two: the legs to C (Lb4-Cbl, Lt4-Ctl)
Cv = ['bl', 'br', 'tr', 'tl']
Ce = [('bl', 'br'), ('br', 'tr'), ('tr', 'tl'), ('tl', 'bl')]
Cf = ['bl', 'tl', 'br', 'tr']                      # bl, tl: legs to L; br, tr: legs to R
GLp = gram(Lv, Le, Lf); GCp = gram(Cv, Ce, Cf)
for G in (GLp, GCp):
    assert all(G[i][j] == G[j][i] for i in range(len(G)) for j in range(len(G)))
mL = max(abs(v) for r in GLp for v in r); mC = max(abs(v) for r in GCp for v in r)
BOUND = 16 * mL * mC * mL                          # bound on |entries| of X, Gb, Gbp and every partial sum below
assert 64 * 64 * BOUND < LIM, ("int64 bound fails", BOUND)
GL = np.array(GLp, dtype=np.int64); GC = np.array(GCp, dtype=np.int64); GR = GL   # R = mirror image of L
gl = GL.reshape((2,) * 12); gc = GC.reshape((2,) * 8); gr = GR.reshape((2,) * 12)
EP = np.array([[0, 1], [-1, 0]], dtype=np.int64)  # singlet on an inter-cluster bond
E4 = (EP, EP, EP, EP)
# Each output entry below is a signed sum of at most 16 products (one Gram entry per cluster), since each EP
# contraction picks one term: |entry| and every partial sum <= BOUND < 2^62 / 4096.
X = np.einsum('abcdefABCDEF,ghijklmn,opqrstuvwxyz,eg,fh,my,nz->abcdijopqrstABCDEFkluvwx', gl, gc, gr, *E4,
              optimize='greedy').reshape(4096, 4096)
gE = np.einsum('abcdefABCDEF,ghijGHIJ,eg,fh,EG,FH->abcdijABCDIJ', gl, gc, *E4, optimize='greedy').reshape(64, 64)
gF = np.einsum('klmnKLMN,uvwxyzUVWXYZ,my,nz,MY,NZ->kluvwxKLUVWX', gc, gr, *E4, optimize='greedy').reshape(64, 64)
Gb = np.kron(gE, GR); Gbp = np.kron(GL, gF)
for M_ in (X, Gb, Gbp):
    assert int(np.abs(M_).max()) <= BOUND
assert (Gb == Gb.T).all() and (Gbp == Gbp.T).all()
print("Grams: max|G_L| = %d, max|G_C| = %d, bound %d (%d bits); max|X| = %d, max|Gb| = %d, max|Gbp| = %d"
      % (mL, mC, BOUND, BOUND.bit_length(), int(np.abs(X).max()), int(np.abs(Gb).max()), int(np.abs(Gbp).max())), flush=True)

# ---- exact SU(2) equivariance on the 12 label qubits (qubit 0 = most significant bit; bit 1 = spin up)
ar = np.arange(4096)


def commutes(M_, up):
    A = np.zeros_like(M_); B = np.zeros_like(M_)
    for i in range(12):
        bit = 1 << (11 - i); has = (ar & bit) != 0
        hi = ar[has]; lo = hi ^ bit
        if up:   # S+ : |lo> -> |hi>
            A[hi, :] += M_[lo, :]; B[:, lo] += M_[:, hi]
        else:    # S- : |hi> -> |lo>
            A[lo, :] += M_[hi, :]; B[:, hi] += M_[:, lo]
    return bool((A == B).all())


su2 = {nm: commutes(M_, True) and commutes(M_, False) for nm, M_ in (("Gb", Gb), ("Gbp", Gbp), ("X", X))}
print("S+ and S- commute with Gb, Gbp and intertwine X (exact):", su2, flush=True)
assert all(su2.values())


# ---- highest-weight bases
@lru_cache(None)
def rec(a_, b_, top):
    if a_ >= b_:
        return [((), ())]
    out = []
    if top:
        for arcs, fr in rec(a_ + 1, b_, True):
            out.append((arcs, (a_,) + fr))
    for c in range(a_ + 1, b_, 2):
        for ia, fa in rec(a_ + 1, c, False):
            for ib, fb in rec(c + 1, b_, top):
                out.append((((a_, c),) + ia + ib, fa + fb))
    return out


HW = {}
for arcs, fr in rec(0, 12, True):
    base = 0
    for p in fr:
        base |= 1 << (11 - p)
    vec = {base: 1}
    for (p, q) in arcs:                 # singlet (|0_p 1_q> - |1_p 0_q>) on each arc
        nv = {}
        for s, c in vec.items():
            nv[s | (1 << (11 - q))] = nv.get(s | (1 << (11 - q)), 0) + c
            nv[s | (1 << (11 - p))] = nv.get(s | (1 << (11 - p)), 0) - c
        vec = nv
    HW.setdefault(len(fr) // 2, []).append(vec)
hdims = [len(HW[j]) for j in range(7)]
assert hdims == [comb(12, 6 - j) - (comb(12, 5 - j) if j < 6 else 0) for j in range(7)], hdims
assert sum((2 * j + 1) * h for j, h in enumerate(hdims)) == 4096


def kills(v):
    out = {}
    for s_, c in v.items():
        for i in range(12):
            bit = 1 << (11 - i)
            if not s_ & bit:
                out[s_ | bit] = out.get(s_ | bit, 0) + c
    return all(x == 0 for x in out.values())


assert all(kills(v) for j in HW for v in HW[j])
assert all(bin(s).count("1") == 6 + j for j in HW for v in HW[j] for s in v)   # weight Sz = j
print("highest-weight dims h_J:", hdims, "(= C(12,6-J) - C(12,5-J)); S+ N_J = 0 and Sz = J exactly", flush=True)


def sandwich(A, N, Np):
    """N^T A Np exactly: int64 column sums (<= 64 terms of <= BOUND), then Python ints."""
    out = [[0] * len(Np) for _ in range(len(N))]
    for b, v in enumerate(Np):
        ks = list(v.keys()); w = np.array([v[k] for k in ks], dtype=np.int64)
        col = A[:, ks] @ w
        for a_, u in enumerate(N):
            out[a_][b] = sum(c * int(col[s]) for s, c in u.items())
    return out


summary = dict(q=[qn, qd], code_sha256=code_sha, max_GL=mL, max_GC=mC, su2=su2, hw_dims=hdims, blocks={})
Js = a.only if a.only else list(range(7))
for J in Js:
    t0 = time.time()
    N = HW[J]; h = len(N); n = 2 * h
    Gh = sandwich(Gb, N, N); Gp = sandwich(Gbp, N, N); Xh = sandwich(X, N, N)
    Bfull = [[0] * n for _ in range(n)]; Cfull = [[0] * n for _ in range(n)]
    for i in range(h):
        for j in range(h):
            Bfull[i][j] = Gh[i][j]; Bfull[h + i][h + j] = Gp[i][j]
            Cfull[i][h + j] = Xh[i][j]; Cfull[h + j][i] = Xh[i][j]
    g0 = reduce(gcd, [v for r in Bfull for v in r] + [v for r in Cfull for v in r])
    Bz = fmpz_mat(n, n, [v // g0 for r in Bfull for v in r]); Cz = fmpz_mat(n, n, [v // g0 for r in Cfull for v in r])
    assert Bz == Bz.transpose() and Cz == Cz.transpose()
    rho = 1
    Xn, k = (Bz * rho - Cz).nullspace()
    cols = []
    for l in range(k):
        c = [int(Xn[i, l]) for i in range(n)]
        gg = reduce(gcd, c); cols.append([v // gg for v in c])
    V = fmpz_mat(n, k, [cols[l][i] for i in range(n) for l in range(k)]) if k else None
    if k:
        assert (Bz * rho - Cz) * V == fmpz_mat(n, k, [0] * (n * k))
    piv = []
    for l in range(k):
        p = next((i for i in range(n) if cols[l][i] != 0 and all(cols[l2][i] == 0 for l2 in range(k) if l2 != l)), None)
        assert p is not None, ("no pivot row for column", l)
        piv.append(p)
    bits = lambda A: max(abs(int(A[i, j])).bit_length() for i in range(A.nrows()) for j in range(A.ncols()))
    # float exploration only (not part of any certificate): the cosines sigma in this block
    scale = 2.0 ** (-max(bits(Bz), 1))
    Bf = np.array([[float(int(Bz[i, j])) * scale for j in range(n)] for i in range(n)])
    Cf_ = np.array([[float(int(Cz[i, j])) * scale for j in range(n)] for i in range(n)])
    Lc = np.linalg.cholesky(Bf); Li = np.linalg.inv(Lc)
    mu = np.sort(np.linalg.eigvalsh(Li @ Cf_ @ Li.T))[::-1]
    sig_top = [float(x) for x in mu[k:k + 3]]
    print("block J=%d: h %d, n %d, k %d, gcd %d, Bz bits %d, Cz bits %d, V bits %d; float: mu_k..: %s, |mu - 1| at k-1: %.1e"
          % (J, h, n, k, g0, bits(Bz), bits(Cz), bits(V) if k else 0, ["%.10f" % x for x in sig_top],
             abs(mu[k - 1] - 1) if k else 0.0), flush=True)
    if k:
        BV = Bz * V
        G = V.transpose() * BV
        import mpmath as mp
        mp.mp.prec = 256
        Lm = mp.cholesky(mp.matrix([[int(G[i, j]) for j in range(k)] for i in range(k)]))
        R = mp.inverse(Lm).T * mp.sqrt(2)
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
        Js_ = -s
        t2n, t2d = (4 ** Js_, 1) if Js_ >= 0 else (1, 4 ** (-Js_))
        M = (Bz * (qn * rho) - Cz * qd) * t2d + (Ym * Ym.transpose()) * (qd * rho * t2n)
    else:
        Yi = None; Js_ = 0; t2n, t2d = 1, 1
        M = Bz * (qn * rho) - Cz * qd
    ent = [int(M[i, j]) for i in range(n) for j in range(n)]
    g = reduce(gcd, ent)
    Ml = [[int(M[i, j]) // g for j in range(n)] for i in range(n)]
    name = "cross_j%d" % J
    out = os.path.join(a.outdir, name + "_M.json"); linkout = os.path.join(a.outdir, name + "_link.json")
    json.dump({"n": n, "k": k, "J": Js_, "M": Ml}, open(out, "w"))
    link = {"kind": "cross", "types": ["4.6.12", "spin-3/2", "J%d" % J], "spin": J, "sector_n": 4096, "sector_k": 256,
            "n": n, "k": k, "qn": qn, "qd": qd, "rho": rho, "J": Js_, "t2n": t2n, "t2d": t2d, "g": g,
            "code_sha256": {"dump_cross.py": code_sha}, "gcd_removed": g0,
            "formula": "g*M = t2d*(qn*rho*Bz - qd*Cz) + qd*rho*t2n*Y*Y^T; rho = 1; Bz = diag(N^T Gb N, N^T Gbp N)/gcd, "
                       "Cz = [[0, N^T X N], [N^T X^T N, 0]]/gcd (spin-J highest-weight block of the cross-lattice pencil); "
                       "Y ~ 2^s Bz V R, R R^T = 2 (V^T Bz V)^(-1), rounded (V integer basis of ker(Bz - Cz))",
            "Bz_lower": [[int(Bz[i, j]) for j in range(i + 1)] for i in range(n)],
            "Cz_lower": [[int(Cz[i, j]) for j in range(i + 1)] for i in range(n)],
            "Y": Yi if k else [[] for i in range(n)],
            "V": [[cols[l][i] for l in range(k)] for i in range(n)],
            "piv": piv}
    json.dump(link, open(linkout, "w"))
    rec_ = dict(name=name, J=J, h=h, n=n, k=k, gcd_removed=g0, Bz_bits=bits(Bz), Cz_bits=bits(Cz), M_bits=max(abs(v) for r in Ml for v in r).bit_length(),
                scaleJ=Js_, float_mu_below_1=sig_top, seconds=round(time.time() - t0, 1))
    for pth in (out, linkout):
        rec_["sha256_" + os.path.basename(pth)] = hashlib.sha256(open(pth, "rb").read()).hexdigest()
    summary["blocks"][name] = rec_
    print("  wrote %s (%.1f s): %s" % (name, time.time() - t0, json.dumps({kk: vv for kk, vv in rec_.items() if kk.startswith("sha")})), flush=True)
if not a.only:
    tot = sum((2 * b["J"] + 1) * b["k"] for b in summary["blocks"].values())
    summary["sum_2J1_k"] = tot
    print("sum over J of (2J+1) k_J =", tot, "(paper, Table I: rank E^F = 2^8 = 256)", flush=True)
    assert tot == 256
    top = max((b["float_mu_below_1"][0], b["name"]) for b in summary["blocks"].values())
    summary["float_eta"] = top
    print("float exploration: largest pencil eigenvalue below 1 = %.10f in %s (paper: 0.1997384500)" % top, flush=True)
json.dump(summary, open(os.path.join(a.outdir, "cross_blocks.json" if not a.only else "cross_blocks_partial.json"), "w"), indent=1)
print("DUMP_OK %.1f s" % (time.time() - t00), flush=True)
