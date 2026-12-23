# SU(2) highest-weight split of the kagome certificate's sector forms.
# Builds, for each total spin J, exact integer forms B_J, C_J on the highest-weight vectors of spin J
# of a sector's index space, using the builder's Kronecker structure (no N x N sector matrix is formed).
# Index space of a sector = X (x) Y with
#   triple (t1,t2)|t3 : X = A(t1) (x) A(t2)  (external frames),  Y = Z (x) C(t3)  (hub leg z, private frame)
#   pair   t1-t2      : X = A(t1),                                Y = J (x) Z (x) C(t2)
# and B = sum_tau K_tau (x) LB_tau,  C = (1/rho) sum_tau K_tau (x) LC_tau  (tau = hub-leg labels).
import sys, numpy as np
from fractions import Fraction
from math import gcd
from functools import reduce
from itertools import product
sys.path.insert(0, '/home/claude/su2')
from builder import *            # gm, GL, MH, ext, cL, Ch, basis, td, Rm, build, pd, NP, FM, O, Mo, hb
from flint import fmpz_mat, fmpq_mat, fmpz, fmpq

def lcmm(xs): return reduce(lambda a, b: a*b//gcd(a, b), xs, 1)

# ---------- raising / lowering derivations on monomial coordinates ----------
def ef(tuples, degs):
    """e = sum_x u_x d/dv_x (raises S^z), f = sum_x v_x d/du_x; columns = source tuple."""
    ix = {t: n for n, t in enumerate(tuples)}; d = len(tuples)
    E = np.zeros((d, d), dtype=object); F = np.zeros((d, d), dtype=object); E[:] = 0; F[:] = 0
    for t, n in ix.items():
        for x, dg in enumerate(degs):
            e = t[x]
            if e > 0:
                t2 = list(t); t2[x] = e - 1; E[ix[tuple(t2)], n] += e
            if e < dg:
                t2 = list(t); t2[x] = e + 1; F[ix[tuple(t2)], n] += dg - e
    return E, F
E81, F81 = ef(ext, [2, 2, 2, 2])
E324, F324 = ef(cL, [2, 2, 1, 2, 2, 1])
EZ, FZ = ef([(z,) for z in range(3)], [2])

def to_fmpz(a): a = np.asarray(a, dtype=object); return fmpz_mat(a.shape[0], a.shape[1], [int(x) for x in a.flatten()])
def to_np(m): return np.array([[int(m[i, j]) for j in range(m.ncols())] for i in range(m.nrows())], dtype=object).reshape(m.nrows(), m.ncols())

def frame_action(S, E):
    """Matrix A (integer) with S A = E S, S a full-column-rank frame; asserts exactness."""
    Sq = fmpq_mat(to_fmpz(S)); St = Sq.transpose()
    A = (St*Sq).solve(St*fmpq_mat(to_fmpz(E))*Sq)
    assert Sq*A == fmpq_mat(to_fmpz(E))*Sq, "frame not invariant"
    vals = [A[i, j] for i in range(A.nrows()) for j in range(A.ncols())]
    assert all(v.q == 1 for v in vals), "non-integer frame action"
    return np.array([int(v.p) for v in vals], dtype=object).reshape(A.nrows(), A.ncols())

class Space:
    """A representation of sl2 on Z^d: raising E, lowering F (d x d integer), doubled weights w."""
    def __init__(self, E, F, w):
        self.E = np.asarray(E, dtype=object); self.F = np.asarray(F, dtype=object); self.w = np.array(w); self.d = len(w)
    def tensor(self, other):
        I1 = np.eye(self.d, dtype=object); I2 = np.eye(other.d, dtype=object)
        return Space(np.kron(self.E, I2) + np.kron(I1, other.E), np.kron(self.F, I2) + np.kron(I1, other.F),
                     (self.w[:, None] + other.w[None, :]).flatten())
    def adapted(self):
        """Columns: chains f^r hw for hw a basis of highest-weight vectors of each weight lam >= 0.
        Returns T (d x d integer, invertible), labels[(lam)] -> array pos[mu, r] of column indices."""
        cols = []; pos = {}
        for lam in sorted(set(int(x) for x in self.w if x >= 0), reverse=True):
            I = np.where(self.w == lam)[0]; J = np.where(self.w == lam + 2)[0]
            if len(J):
                X, nul = to_fmpz(self.E[np.ix_(J, I)]).nullspace()
                hws = [[int(X[i, k]) for i in range(len(I))] for k in range(nul)]
            else:
                hws = [[1 if i == k else 0 for i in range(len(I))] for k in range(len(I))]
            if not hws: continue
            P = np.zeros((len(hws), lam + 1), dtype=int)
            for mu, h in enumerate(hws):
                g = reduce(gcd, [abs(x) for x in h if x]); v = np.zeros(self.d, dtype=object); v[:] = 0
                v[I] = [x//g for x in h]
                for r in range(lam + 1):
                    P[mu, r] = len(cols); cols.append(v)
                    v = self.F.dot(v)
                assert not any(v), "chain did not terminate"
            pos[lam] = P
        T = np.array(cols, dtype=object).T
        assert T.shape == (self.d, self.d), ("adapted basis size", T.shape, self.d)
        assert to_fmpz(T).rank() == self.d
        return T, pos

def coupling(l1, l2, L):
    """Integer c_r, r = 0..p, with sum_r c_r x_r (x) y_{p-r} highest weight of weight L (doubled units)."""
    p = (l1 + l2 - L)//2; c = [Fraction(1)]
    for r in range(p):
        c.append(-c[-1]*Fraction((p - r)*(l2 - p + r + 1), (r + 1)*(l1 - r)))
    den = lcmm([x.denominator for x in c]); ci = [int(x*den) for x in c]; g = reduce(gcd, [abs(x) for x in ci])
    return [x//g for x in ci]

def shift_of(M, wr, wc):
    """Weight shift of a weight-homogeneous operator M (rows weight wr, cols wc): the unique wr-wc on its support."""
    nz = np.nonzero(np.vectorize(bool)(M))
    if len(nz[0]) == 0: return None
    s = set((wr[nz[0]] - wc[nz[1]]).tolist()); assert len(s) == 1, ("not homogeneous", s); return s.pop()

def transform(T, M):
    Tz = to_fmpz(T); return to_np(Tz.transpose()*to_fmpz(M)*Tz)

# ---------- the sector's factor data ----------
def sector_data(kind, t1, t2, t3=None):
    d1 = td(t1); tl = t3 or t2; Rz, rho = Rm(tl); Rn = NP(Rz); del Rz; dl = td(tl)
    SC, SA1 = basis(tl)[0], basis(t1)[1]
    A1 = Space(frame_action(SA1, E81), frame_action(SA1, F81), d1['wa'])
    Cs = Space(frame_action(SC, E324), frame_action(SC, F324), dl['wc'])
    Zs = Space(EZ, FZ, [2*(1 - z) for z in range(3)])
    dC = len(dl['wc']); Gc = np.asarray(dl['Gc'], dtype=object)
    terms = []   # (K, LB, LC) in X and Y index coordinates
    if kind == 'triple':
        d2 = td(t2); SA2 = basis(t2)[1]
        A2 = Space(frame_action(SA2, E81), frame_action(SA2, F81), d2['wa'])
        X = A1.tensor(A2); Y = Zs.tensor(Cs)
        for i, i2, j, j2 in product(range(3), repeat=4):
            K = np.kron(np.asarray(d1['D'][i][i2], dtype=object), np.asarray(d2['D'][j][j2], dtype=object))
            if not K.any(): continue
            Mb = np.array([[Mo[hb(i, j, z), hb(i2, j2, z2)] for z2 in range(3)] for z in range(3)], dtype=object)
            rr = np.array([c*27 + hb(i, j, z) for z in range(3) for c in range(dC)])
            cc = np.array([c*27 + hb(i2, j2, z) for z in range(3) for c in range(dC)])
            LB = np.kron(Mb, Gc); LC = Rn[np.ix_(rr, cc)]
            if not (LB.any() or LC.any()): continue
            terms.append((K, LB, LC))
    else:
        X = A1; Y = Zs.tensor(Zs).tensor(Cs)       # Y index (j, z, c)
        for i, i2 in product(range(3), repeat=2):
            K = np.asarray(d1['D'][i][i2], dtype=object)
            if not K.any(): continue
            Mb = np.array([[Mo[hb(i, j, z), hb(i2, j2, z2)] for j2 in range(3) for z2 in range(3)]
                           for j in range(3) for z in range(3)], dtype=object)
            rr = np.array([c*27 + hb(i, j, z) for j in range(3) for z in range(3) for c in range(dC)])
            cc = np.array([c*27 + hb(i2, j, z) for j in range(3) for z in range(3) for c in range(dC)])
            LB = np.kron(Mb, Gc); LC = Rn[np.ix_(rr, cc)]
            terms.append((K, LB, LC))
    return dict(X=X, Y=Y, terms=terms, rho=int(rho))

def split(kind, t1, t2, t3=None, Js=None, log=print, full=False):
    """Exact blocks {J: (BJ, CJnum)} with C_J = CJnum/rho, on highest-weight vectors of spin J."""
    out = {}; rho = None
    for J, BJ, CJ, rho in split_iter(kind, t1, t2, t3, Js, log, full): out[J] = (BJ, CJ)
    return out, rho

def split_iter(kind, t1, t2, t3=None, Js=None, log=print, full=False):
    """Yields (J, BJ, CJnum, rho) one spin at a time (memory: one block pair at a time)."""
    sd = sector_data(kind, t1, t2, t3); X, Y, terms, rho = sd['X'], sd['Y'], sd['terms'], sd['rho']
    TX, pX = X.adapted(); TY, pY = Y.adapted()
    wXa = np.zeros(X.d, dtype=int); wYa = np.zeros(Y.d, dtype=int)
    for lam, P in pX.items():
        for r in range(lam + 1): wXa[P[:, r]] = lam - 2*r
    for lam, P in pY.items():
        for r in range(lam + 1): wYa[P[:, r]] = lam - 2*r
    tt = []
    for K, LB, LC in terms:
        Kt = transform(TX, K); sX = shift_of(Kt, wXa, wXa)
        if sX is None: continue
        LBt = transform(TY, LB); LCt = transform(TY, LC)
        tt.append((sX, Kt, LBt, LCt))
    log("factor dims X=%d Y=%d, terms=%d, rho bits=%d" % (X.d, Y.d, len(tt), rho.bit_length()))
    mx = {l: P.shape[0] for l, P in pX.items()}; my = {l: P.shape[0] for l, P in pY.items()}
    allJ = sorted(set(l1 + l2 - 2*p for l1 in mx for l2 in my for p in range(min(l1, l2) + 1)))
    for L in (allJ if Js is None else [2*J for J in Js]):
        blocks = [(l1, l2, coupling(l1, l2, L)) for l1 in sorted(mx) for l2 in sorted(my)
                  if abs(l1 - l2) <= L <= l1 + l2 and (l1 + l2 - L) % 2 == 0]
        if not blocks: continue
        offs = []; o = 0
        for l1, l2, c in blocks: offs.append(o); o += mx[l1]*my[l2]
        m = o; BJ = np.zeros((m, m), dtype=object); CJ = np.zeros((m, m), dtype=object); BJ[:] = 0; CJ[:] = 0
        for bi, (l1, l2, c) in enumerate(blocks):
            p = len(c) - 1
            for bj, (k1, k2, cp) in enumerate(blocks):
                if bj < bi and not full: continue
                pp = len(cp) - 1; colsP = []; rowsQB = []; rowsQC = []
                for sX, Kt, LBt, LCt in tt:
                    for r in range(p + 1):
                        # x weight l1-2r, x' weight k1-2r'; need (l1-2r)-(k1-2r') = sX
                        t2r = sX - (l1 - 2*r) + k1
                        if t2r % 2: continue
                        rp = t2r//2
                        if rp < 0 or rp > pp: continue
                        P = Kt[np.ix_(pX[l1][:, r], pX[k1][:, rp])]
                        if not P.any(): continue
                        a = c[r]*cp[rp]
                        QB = LBt[np.ix_(pY[l2][:, p - r], pY[k2][:, pp - rp])]
                        QC = LCt[np.ix_(pY[l2][:, p - r], pY[k2][:, pp - rp])]
                        if not (QB.any() or QC.any()): continue
                        colsP.append((P*a).flatten()); rowsQB.append(QB.flatten()); rowsQC.append(QC.flatten())
                if not colsP: continue
                nT = len(colsP); m1, m1p, m2, m2p = mx[l1], mx[k1], my[l2], my[k2]
                Pm = fmpz_mat(nT, m1*m1p, [int(x) for v in colsP for x in v]).transpose()
                for rowsQ, acc in ((rowsQB, BJ), (rowsQC, CJ)):
                    R = Pm*fmpz_mat(nT, m2*m2p, [int(x) for v in rowsQ for x in v])
                    Rb = np.array([int(x) for x in R.entries()], dtype=object).reshape(m1, m1p, m2, m2p).transpose(0, 2, 1, 3).reshape(m1*m2, m1p*m2p)
                    acc[offs[bi]:offs[bi] + m1*m2, offs[bj]:offs[bj] + m1p*m2p] = Rb
                    if bj > bi and not full: acc[offs[bj]:offs[bj] + m1p*m2p, offs[bi]:offs[bi] + m1*m2] = Rb.T
        log("J=%d m=%d" % (L//2, m))
        yield L//2, BJ, CJ, rho
        del BJ, CJ

# ---------- characters: expected block sizes m_J and null counts k_J ----------
from collections import Counter
def _rep(j2): return Counter({m: 1 for m in range(-j2, j2 + 1, 2)})
def _mul(a, b):
    c = Counter()
    for x, u in a.items():
        for y, v in b.items(): c[x + y] += u*v
    return c
def _sym2(a, sgn):
    sq = _mul(a, a); dd = Counter({2*x: u for x, u in a.items()})
    return Counter({k: (sq[k] + sgn*dd.get(k, 0))//2 for k in sq if sq[k] + sgn*dd.get(k, 0)})
_V1, _Vh = _rep(2), _rep(1); _pl, _ml = _sym2(_V1, 1), _sym2(_V1, -1); _pp, _mp = _mul(_pl, _Vh), _mul(_ml, _Vh)
CHE = {'pp': _sym2(_pl, 1), 'pm': _sym2(_pl, -1), 'mp': _sym2(_ml, 1), 'mm': _sym2(_ml, -1), 'x': _mul(_pl, _ml)}
CHL = {'pp': _sym2(_pp, 1), 'pm': _sym2(_pp, -1), 'mp': _sym2(_mp, 1), 'mm': _sym2(_mp, -1), 'x': _mul(_pp, _mp)}
def hw_mults(ch): return {s2//2: ch.get(s2, 0) - ch.get(s2 + 2, 0) for s2 in range(0, max(ch) + 1, 2) if ch.get(s2, 0) - ch.get(s2 + 2, 0)}
def expected(kind, t1, t2, t3=None):
    if kind == 'triple':
        ch = _mul(_mul(_mul(CHE[t1], CHE[t2]), _V1), CHL[t3]); kc = _mul(_mul(CHE[t1], CHE[t2]), CHE[t3])
    else:
        ch = _mul(_mul(CHE[t1], _mul(_V1, _V1)), CHL[t2]); kc = _mul(_mul(CHE[t1], CHE[t2]), _V1)
    return ch[0], kc[0], hw_mults(ch), hw_mults(kc)

# ---------- certification of one block (Arb ball arithmetic, as the builder's own test) ----------
from flint import arb_mat, ctx
def certify_block(BJ, CJ, rho, qn, qd, k_exp):
    Bf, Cf = to_fmpz(BJ), to_fmpz(CJ); m = Bf.nrows()
    sym = (Bf == Bf.transpose()) and (Cf == Cf.transpose())
    Zb, nul = (Bf*rho - Cf).nullspace()
    Zi = fmpz_mat(m, nul, [Zb[i, j] for i in range(m) for j in range(nul)]) if nul else None
    res = dict(m=m, k=nul, k_exp=k_exp, sym=sym, bits=max(abs(int(x)).bit_length() for x in BJ.flatten()))
    for prec in ((384, 768) if m > 1000 else (192, 384, 768)):
        ctx.prec = prec
        posB = pd(arb_mat(Bf))
        try:
            if nul:
                Z = arb_mat(Zi); BZ = arb_mat(Bf)*Z; W = (Z.transpose()*BZ).inv()
                T = arb_mat(Bf*(qn*rho) - Cf*qd) + (BZ*W*(2*qd*rho))*BZ.transpose()
            else:
                T = arb_mat(Bf*(qn*rho) - Cf*qd)
            lift = pd(T); del T
        except ZeroDivisionError:
            lift = False
        res.update(prec=prec, B_posdef=bool(posB), lift_ok=bool(lift))
        if posB and lift: break
    ctx.prec = 192
    return res
