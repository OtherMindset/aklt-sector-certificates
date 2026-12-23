# Exact rebuild (from paper formulas only) of sector forms B,C and rank-lift test q*B-C+YY^T > 0 (ball arithmetic, prec 192).
# Y Y^T = 2 B Z (Z^T B Z)^-1 Z^T B, Z = exact basis of ker(B-C). Pair label A-B: A external type, B private type.
import numpy as np
from itertools import product
from math import comb
from flint import fmpz_mat, fmpq_mat, fmpq, fmpq_poly
PX=0  # PX: x partner (0: sym unit first, 1: antisym unit first)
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
def build(kind,t1,t2,t3=None):
    d1=td(t1); tl=t3 or t2; Rz,rho=Rm(tl); Rn=NP(Rz); del Rz; dl=td(tl); wc=dl['wc']; w=lambda z:2*(1-z)
    if kind=='triple':
        d2=td(t2); ix=[(a,b,z,c) for a in range(len(d1['wa'])) for b in range(len(d2['wa'])) for z in range(3) for c in range(len(wc)) if d1['wa'][a]+d2['wa'][b]+w(z)+wc[c]==0]
    else: ix=[(a,j,z,c) for a in range(len(d1['wa'])) for j in range(3) for z in range(3) for c in range(len(wc)) if d1['wa'][a]+w(j)+w(z)+wc[c]==0]
    n=len(ix); X1,X2,Z,Cc=[np.array(v) for v in zip(*ix)]; Bl=[]; Cl=[]
    for r0 in range(0,n,128):
        R=slice(r0,min(n,r0+128)); m=len(range(*R.indices(n)))
        Bn=O(np.zeros((m,n),dtype=np.int64)); Cn=Bn.copy()
        for i in range(3):
            for i2 in range(3):
                F=d1['D'][i][i2]
                if not F.any(): continue
                G1=F[X1[R,None],X1[None,:]]
                for j,j2 in (product(range(3),range(3)) if kind=='triple' else [(None,None)]):
                    if kind=='triple':
                        F2=d2['D'][j][j2]
                        if not F2.any(): continue
                        G12=G1*F2[X2[R,None],X2[None,:]]; hr=((i*3+j)*3+Z[R])[:,None]; hc=((i2*3+j2)*3+Z)[None,:]
                    else: G12=G1; hr=((i*3+X2[R])*3+Z[R])[:,None]; hc=((i2*3+X2)*3+Z)[None,:]
                    Bn+=G12*Mo[hr,hc]; Cn+=G12*Rn[(Cc[R]*27)[:,None]+hr,(Cc*27)[None,:]+hc]
        Bl+=(Bn*dl['Gc'][Cc[R,None],Cc[None,:]]).flatten().tolist(); Cl+=Cn.flatten().tolist()
    return fmpz_mat(n,n,Bl),fmpz_mat(n,n,Cl),rho,n   # B=Bz, C=Cz/rho
import sys
from fractions import Fraction
from math import gcd
from functools import reduce
def lcmm(xs): return reduce(lambda a, b: a*b//gcd(a, b), xs, 1)
def ef(tuples, degs):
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
    Sq = fmpq_mat(to_fmpz(S)); St = Sq.transpose()
    A = (St*Sq).solve(St*fmpq_mat(to_fmpz(E))*Sq)
    assert Sq*A == fmpq_mat(to_fmpz(E))*Sq, "frame not invariant"
    vals = [A[i, j] for i in range(A.nrows()) for j in range(A.ncols())]
    assert all(v.q == 1 for v in vals), "non-integer frame action"
    return np.array([int(v.p) for v in vals], dtype=object).reshape(A.nrows(), A.ncols())
class Space:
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
    p = (l1 + l2 - L)//2; c = [Fraction(1)]
    for r in range(p):
        c.append(-c[-1]*Fraction((p - r)*(l2 - p + r + 1), (r + 1)*(l1 - r)))
    den = lcmm([x.denominator for x in c]); ci = [int(x*den) for x in c]; g = reduce(gcd, [abs(x) for x in ci])
    return [x//g for x in ci]
def shift_of(M, wr, wc):
    nz = np.nonzero(np.vectorize(bool)(M))
    if len(nz[0]) == 0: return None
    s = set((wr[nz[0]] - wc[nz[1]]).tolist()); assert len(s) == 1, ("not homogeneous", s); return s.pop()
def transform(T, M):
    Tz = to_fmpz(T); return to_np(Tz.transpose()*to_fmpz(M)*Tz)
def sector_data(kind, t1, t2, t3=None):
    d1 = td(t1); tl = t3 or t2; Rz, rho = Rm(tl); Rn = NP(Rz); del Rz; dl = td(tl)
    SC, SA1 = basis(tl)[0], basis(t1)[1]
    A1 = Space(frame_action(SA1, E81), frame_action(SA1, F81), d1['wa'])
    Cs = Space(frame_action(SC, E324), frame_action(SC, F324), dl['wc'])
    Zs = Space(EZ, FZ, [2*(1 - z) for z in range(3)])
    dC = len(dl['wc']); Gc = np.asarray(dl['Gc'], dtype=object)
    terms = []
    if True:
        X = A1; Y = Zs.tensor(Zs).tensor(Cs)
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
def cp(B, C): return fmpq_mat(B).solve(fmpq_mat(C)).charpoly()
ok = True
for kind, ts in [('pair', ('mm', 'mm')), ('pair', ('mm', 'mp'))]:
    Bz, Cz, rho, n = build(kind, *ts); whole = cp(Bz, Cz); k = (Bz*rho - Cz).nullspace()[1]
    prod = fmpq_poly([1]); ms = {}; ks = 0
    for J, BJ, CJ, r in split_iter(kind, *ts, log=lambda s: None, full=True):
        Bf, Cf = to_fmpz(BJ), to_fmpz(CJ); ms[J] = Bf.nrows()
        ok &= (Bf == Bf.transpose()) and (Cf == Cf.transpose()) and r == rho
        prod *= cp(Bf, Cf); ks += (Bf*rho - Cf).nullspace()[1]
    eq = whole == prod; ok &= eq and sum(ms.values()) == n and ks == k
    print(kind, '-'.join(ts), 'n', n, 'blocks', ms, 'k', k, ks, 'charpoly equal', eq)
print('PASS' if ok else 'FAIL'); sys.exit(0 if ok else 1)
