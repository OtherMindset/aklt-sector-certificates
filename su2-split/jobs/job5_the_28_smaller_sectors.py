# job5_the_28_smaller_sectors: certify the listed kagome sectors of doi:10.5281/zenodo.23070704 by the SU(2) highest-weight split
# (Long Table aklt-gaps, attempt #mxzjazmh-7z61w7; same functions as certify_sectors_src.py in data post #mxzhc3cw-i5q583,
# with the printed precision field left out). Exact integer blocks, exact null spaces, Arb ball arithmetic.
# Exact rebuild (from paper formulas only) of sector forms B,C and rank-lift test q*B-C+YY^T > 0 (ball arithmetic, prec 192).
# Y Y^T = 2 B Z (Z^T B Z)^-1 Z^T B, Z = exact basis of ker(B-C). Pair label A-B: A external type, B private type.
import numpy as np
from itertools import product
from math import comb
from flint import fmpz_mat, fmpq_mat, fmpq, arb, arb_mat, ctx, fmpz
ctx.prec=192; PX=0  # PX: x partner (0: sym unit first, 1: antisym unit first)
def gm(ns,edges,deg):
    cols=list(product(*[range(d+1) for d in deg])); rows=5**ns
    P=np.zeros((rows,len(cols)),dtype=np.int64)
    for bits in product((0,1),repeat=len(edges)):
        d=[0]*ns; s=1
        for (x,y),b in zip(edges,bits):
            if b==0: d[y]+=1
            else: d[x]+=1; s=-s
        for ci,e in enumerate(cols):
            r=0
            for x in range(ns): r=r*5+e[x]+d[x]
            P[r,ci]+=s
    w=np.ones(rows,dtype=np.int64)
    for r in range(rows):
        t=r
        for x in range(ns): w[r]*=12//comb(4,t%5); t//=5
    return cols,P.T@(P*w[:,None])
cL,GL=gm(6,[(0,1),(0,2),(1,2),(3,4),(3,5),(4,5),(2,5)],[2,2,1,2,2,1]); _,MH=gm(3,[(0,1),(0,2),(1,2)],[2,2,2])
ext=list(product(range(3),repeat=4)); eix={t:n for n,t in enumerate(ext)}; pix={t:n for n,t in enumerate(cL)}
def O(a): a=np.array(a,dtype=object); return a
def FM(a): return fmpz_mat(a.shape[0],a.shape[1],[int(x) for x in a.flatten()])
def NP(m): return O([[int(m[i,j]) for j in range(m.ncols())] for i in range(m.nrows())])
Ch=[]
for h in range(3):
    M=O(np.zeros((324,81),dtype=np.int64))
    for (a,b,k,c,d,f),r in pix.items():
        if h==2-k-f: M[r,eix[(a,b,c,d)]]=(-1)**(k+f)
    Ch.append(M)
def sb(n,s): return [{(x,y):1,(y,x):s} if x!=y else {(x,x):1} for x in range(n) for y in range(x,n) if x!=y or s==1]
def basis(t):
    par={'p':1,'m':-1}; pa,pb=(('p','m') if PX==0 else ('m','p')) if t=='x' else (t[0],t[0]); ex=0 if t=='x' else par[t[1]]
    def vecs(cn):
        U=lambda p:[{(i,j,k):c for (i,j),c in v.items()} for v in sb(3,p) for k in range(cn)]
        U1,U2=U(par[pa]),U(par[pb])
        if ex==0: return [[(u,w,1)] for u in U1 for w in U2]
        return [[(U1[x],U1[y],1)]+([(U1[y],U1[x],ex)] if x!=y else []) for x in range(len(U1)) for y in range(x,len(U1)) if x!=y or ex==1]
    def mat(cn,n,ix):
        vs=vecs(cn); M=O(np.zeros((n,len(vs)),dtype=np.int64))
        for j,tm in enumerate(vs):
            for u,w,c in tm:
                for (a,b,k),c1 in u.items():
                    for (d,e,f),c2 in w.items(): M[ix(a,b,k,d,e,f),j]+=c*c1*c2
        return M
    return mat(2,324,lambda a,b,k,d,e,f:pix[(a,b,k,d,e,f)]),mat(1,81,lambda a,b,k,d,e,f:eix[(a,b,d,e)])
def wt(col,priv):
    i=next(k for k in range(len(col)) if col[k]!=0); t=cL[i] if priv else ext[i]
    return sum(2*(1-t[x]) for x in ((0,1,3,4) if priv else range(4)))+(sum(1-2*t[x] for x in (2,5)) if priv else 0)
TD={}
def td(t):
    if t in TD: return TD[t]
    SC,SA=basis(t); G=FM(O(GL)); CS=[FM(Ch[h])*FM(SA) for h in range(3)]; SCm=FM(SC)
    TD[t]=dict(D=[[NP(CS[h].transpose()*G*CS[g]) for g in range(3)] for h in range(3)],Q=[NP(SCm.transpose()*G*CS[h]) for h in range(3)],
      Gc=NP(SCm.transpose()*G*SCm),wa=[wt(SA[:,j],0) for j in range(SA.shape[1])],wc=[wt(SC[:,j],1) for j in range(SC.shape[1])]); return TD[t]
Mo=O(MH); hb=lambda i,j,z:(i*3+j)*3+z
def Rm(t):
    d=td(t); S=lambda h,g:O([[Mo[hb(i,j,h),hb(a,b,g)] for a in range(3) for b in range(3)] for i in range(3) for j in range(3)])
    Bt=sum(np.kron(d['D'][h][g],S(h,g)) for h in range(3) for g in range(3))
    Mh=[O([[Mo[hb(i,j,z),hb(a,b,h)] for a in range(3) for b in range(3)] for i in range(3) for j in range(3) for z in range(3)]) for h in range(3)]
    V=FM(sum(np.kron(d['Q'][h],Mh[h]) for h in range(3)))
    Xn,rho=fmpq_mat(FM(Bt)).inv().numer_denom(); Vt=V.transpose(); Rz=V*fmpz_mat(Xn)*Vt
    return Rz,int(rho)
def pd(A,lf=32):
    n=A.nrows()
    if n<=lf:
        a=[[A[i,j] for j in range(n)] for i in range(n)]
        for k in range(n):
            if not a[k][k].lower()>0: return False
            for i in range(k+1,n):
                f=a[i][k]/a[k][k]
                for j in range(k+1,i+1): a[i][j]-=f*a[j][k]
        return True
    h=n//2; g=lambda r,c:arb_mat(len(r),len(c),[A[i,j] for i in r for j in c]); r1,r2=range(h),range(h,n)
    if not pd(g(r1,r1),lf): return False
    S=g(r2,r2)-g(r1,r2).transpose()*g(r1,r1).solve(g(r1,r2)); m=n-h
    return pd((S+S.transpose())/2,lf)
import sys
from fractions import Fraction
from math import gcd
from functools import reduce
from flint import arb_mat, ctx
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
    assert Sq*A == fmpq_mat(to_fmpz(E))*Sq
    vals = [A[i, j] for i in range(A.nrows()) for j in range(A.ncols())]
    assert all(v.q == 1 for v in vals)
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
                assert not any(v)
            pos[lam] = P
        T = np.array(cols, dtype=object).T
        assert T.shape == (self.d, self.d)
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
    s = set((wr[nz[0]] - wc[nz[1]]).tolist()); assert len(s) == 1; return s.pop()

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

SECTORS = [('pair', ('pm', 'pp')), ('pair', ('pp', 'mp')), ('pair', ('mm', 'pp')), ('pair', ('pm', 'pm')), ('pair', ('pm', 'mp')), ('pair', ('mm', 'pm')), ('pair', ('pm', 'x')), ('pair', ('mp', 'mp')), ('pair', ('mm', 'mp')), ('pair', ('x', 'mp')), ('pair', ('mm', 'mm')), ('pair', ('mm', 'x')), ('triple', ('mm', 'pm', 'pp')), ('triple', ('mp', 'pp', 'mp')), ('triple', ('mm', 'pp', 'mp')), ('triple', ('mm', 'mm', 'pp')), ('triple', ('mm', 'pm', 'pm')), ('triple', ('mp', 'pm', 'mp')), ('triple', ('mm', 'pm', 'mp')), ('triple', ('mm', 'mm', 'pm')), ('triple', ('mm', 'pm', 'x')), ('triple', ('mp', 'mp', 'mp')), ('triple', ('mm', 'mp', 'mp')), ('triple', ('mp', 'x', 'mp')), ('triple', ('mm', 'mm', 'mp')), ('triple', ('mm', 'x', 'mp')), ('triple', ('mm', 'mm', 'mm')), ('triple', ('mm', 'mm', 'x'))]
for kind, ts in SECTORS:
    n, k, mexp, kexp = expected(kind, *ts); qn, qd = (49, 1600) if kind == 'pair' else (1, 20)
    name = '-'.join(ts) if kind == 'pair' else '(%s,%s)|%s' % ts
    sm = sk = nb = 0; ok = True; pm = 192; Js = []
    for J, BJ, CJ, rho in split_iter(kind, *ts, log=lambda s: None):
        r = certify_block(BJ, CJ, rho, qn, qd, kexp.get(J, 0)); del BJ, CJ
        sm += r['m']; sk += r['k']; nb += 1; pm = max(pm, r['prec']); Js.append(J)
        ok &= r['sym'] and r['B_posdef'] and r['lift_ok'] and r['m'] == mexp[J] and r['k'] == kexp.get(J, 0)
    ok &= sorted(Js) == sorted(mexp) and sm == n and sk == k
    print('%s n=%d blocks=%d sum_m=%d k=%d sum_k=%d q=%d/%d %s' % (name, n, nb, sm, k, sk, qn, qd, 'PASS' if ok else 'FAIL'), flush=True)
