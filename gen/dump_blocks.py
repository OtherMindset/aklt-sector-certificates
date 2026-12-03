# Block-angle tests, parity types mmm, pmm, ppm, ppp (q-symmetric 'p' / q-antisymmetric 'm' exchange of the two exterior sites
# of each up triangle), M=0 sector.  Independent rebuild from eq.(P)/Lemma vbs; e-basis, metric W=diag(1/c_k).
# Pencil: C v = lam G v on ran A (product of three 27-dim triangle ground spaces).  Output: orders, nullity of
# C-G (exact), floating estimate of largest eigenvalue below 1, rank-lift PD test (Arb ball Cholesky check).
import numpy as np, time, math
from math import comb, lcm, gcd
from itertools import product
from fractions import Fraction as Fr
from functools import reduce
from flint import fmpz_mat, fmpq_mat, fmpq, arb, arb_mat, ctx
c=[comb(4,k) for k in range(5)]
mono=list(product(range(3),repeat=3)); mi={t:n for n,t in enumerate(mono)}
# Psi: (125 x 27) coefficients of omega_01 omega_02 omega_12 * u^(2-i)v^i monomial, rows = v-exponents (e basis)
P=np.zeros((125,27),dtype=object)
for col,(i0,i1,i2) in enumerate(mono):
    poly={(i0,i1,i2):1}
    for (x,y) in [(0,1),(0,2),(1,2)]:
        new={}
        for k,v in poly.items():
            a=list(k);a[y]+=1;a=tuple(a);new[a]=new.get(a,0)+v
            b=list(k);b[x]+=1;b=tuple(b);new[b]=new.get(b,0)-v
        poly=new
    for k,v in poly.items(): P[k[0]*25+k[1]*5+k[2],col]+=v
Pn=[[int(P[r,s]) for s in range(27)] for r in range(125)]
def W3(r): return Fr(1,c[r//25]*c[(r//5)%5]*c[r%5])
# check: every column lies in ker P_e for the three edges (P in e basis: c_k c_l / C(8,s))
def Pe(a,b,vec):
    out=[Fr(0)]*125
    for t in product(range(5),repeat=3):
        v=vec[t[0]*25+t[1]*5+t[2]]
        if v==0: continue
        s=t[a]+t[b]
        for k in range(5):
            l=s-k
            if 0<=l<=4:
                o=list(t);o[a]=k;o[b]=l
                out[o[0]*25+o[1]*5+o[2]]+=v*Fr(c[k]*c[l],comb(8,s))
    return out
bad=sum(any(any(Pe(a,b,[Pn[r][s] for r in range(125)])) for (a,b) in [(0,1),(0,2),(1,2)]) for s in range(27))
print("columns outside some edge kernel:",bad)
# Gram g=Psi^T W Psi (27x27), N=g^-1;  K = (W Psi) N (W Psi)^T on the three T0 sites
g=fmpq_mat(27,27)
for s in range(27):
    for t in range(27):
        v=sum(Fr(Pn[r][s]*Pn[r][t])*W3(r) for r in range(125) if Pn[r][s] and Pn[r][t])
        g[s,t]=fmpq(v.numerator,v.denominator)
WP=fmpq_mat(125,27,[fmpq(Pn[r][s])*fmpq(W3(r).numerator,W3(r).denominator) for r in range(125) for s in range(27)])
K=WP*g.inv()*WP.transpose()
Kn,Kd=K.numer_denom(); Kd=int(Kd)
Kn=np.array([int(v) for v in Kn.entries()],dtype=object).reshape(125,125)
Kt=Kn.reshape(5,5,5,5,5,5).transpose(0,3,1,4,2,5).reshape(25,25,25)   # [p1,p2,p3], p=(a,a')
# per-triangle exterior-traced forms R[a,a'][s,s']=sum_{x,y}(144/(c_x c_y))Psi[(a,x,y),s]Psi[(a',x,y),s']
R=np.zeros((5,5,27,27),dtype=object)
for a in range(5):
    for a2 in range(5):
        for x in range(5):
            for y in range(5):
                R[a,a2]+=(144//(c[x]*c[y]))*np.outer(P[a*25+x*5+y,:],P[a2*25+x*5+y,:])
Gint=sum((12//c[a])*R[a,a] for a in range(5))   # triangle Gram * (144*12)
def basis(par):
    vs=[];ms=[]
    for ia in range(3):
        for ix in range(3):
            for iy in range(ix,3):
                if par=='m' and ix==iy: continue
                v=np.zeros(27,dtype=object); v[mi[(ia,ix,iy)]]+=1
                if ix!=iy: v[mi[(ia,iy,ix)]]+=1 if par=='p' else -1
                vs.append(v); ms.append(3-ia-ix-iy)
    return np.array(vs,dtype=object).T,ms
Tb={q:basis(q) for q in 'pm'}
Rt={q:np.array([[Tb[q][0].T.dot(R[a,b]).dot(Tb[q][0]) for b in range(5)] for a in range(5)],dtype=object) for q in 'pm'}
gt={q:Tb[q][0].T.dot(Gint).dot(Tb[q][0]) for q in 'pm'}
def fm(A): A=np.asarray(A,dtype=object); return fmpz_mat(A.shape[0],A.shape[1],[int(v) for v in A.ravel()])
def nm(M): return np.array([int(v) for v in M.entries()],dtype=object).reshape(M.nrows(),M.ncols())
for mmm in ("mmm","pmm","ppm","ppp"):
 qs=list(mmm); ms=[Tb[q][1] for q in qs]; S=[len(m) for m in ms]; U=[s*s for s in S]
 idx=[(i,j,k) for i in range(S[0]) for j in range(S[1]) for k in range(S[2]) if ms[0][i]+ms[1][j]+ms[2][k]==0]
 n=len(idx); print("type",mmm,"matrix order",n,"(boundary dims",[Tb[q][0].shape[1] for q in qs],")")
 Rf=[Rt[q].reshape(25,-1) for q in qs]
 # staged contraction C[s,s']=sum_{a,a'} K[a,a'] prod_j R_j[a_j a_j'; s_j s_j']
 Y1=nm(fm(Kt.reshape(25,625).T)*fm(Rf[0]))
 A2=Y1.reshape(25,25,U[0]).transpose(1,2,0).reshape(25*U[0],25)
 Z=nm(fm(A2)*fm(Rf[1])).reshape(25,U[0],U[1])
 I=np.array(idx); r=np.repeat(np.arange(n),n); cc=np.tile(np.arange(n),n)
 u=[I[r,j]*S[j]+I[cc,j] for j in range(3)]
 Cint=np.zeros(n*n,dtype=object); R3=Rf[2].reshape(25,U[2])
 for p3 in range(25): Cint+=Z[p3][u[0],u[1]]*R3[p3][u[2]]
 Cint=Cint.reshape(n,n)
 Gi=(gt[qs[0]][I[r,0],I[cc,0]]*gt[qs[1]][I[r,1],I[cc,1]]*gt[qs[2]][I[r,2],I[cc,2]]).reshape(n,n)
 SC=Kd*144**3; SG=1728**3; L=lcm(SC,SG)
 Cm=Cint*(L//SC); Gm=Gi*(L//SG)
 gg=reduce(gcd,[int(v) for v in Cm.ravel()]+[int(v) for v in Gm.ravel()]); Cm//=gg; Gm//=gg
 print("C, G symmetric:",bool((Cm==Cm.T).all()),bool((Gm==Gm.T).all()))
 # predicted common dimension: M=0 vectors of the product of external spaces (sym 6 / anti 3)
 def ext(par): return [2-ix-iy for ix in range(3) for iy in range(ix,3) if par=='p' or ix!=iy]
 pred=sum(1 for t in product(*[ext(q) for q in qs]) if sum(t)==0)
 D=fm(Cm-Gm); nul=n-D.rank()
 print("exact nullity of C-G (eigenvalue-1 multiplicity):",nul,"; common dimension predicted from external spaces:",pred)
 # floating exploration
 Gf=np.array(Gm,dtype=float); Cf=np.array(Cm,dtype=float); sc=1/np.sqrt(np.diag(Gf))
 Cs=Cf*sc[:,None]*sc[None,:]; Gs=Gf*sc[:,None]*sc[None,:]
 Lc=np.linalg.cholesky(Gs); Xm=np.linalg.solve(Lc,np.linalg.solve(Lc,Cs).T)
 w=np.linalg.eigvalsh((Xm+Xm.T)/2)
 lam1=w[w<1-1e-8].max()
 print("float: eigenvalues >1-1e-8:",int((w>1-1e-8).sum()),"; largest below 1 = %.4f (exploration only)"%lam1)
 # rank-lift: Y = t G V, V = exact nullspace basis of C-G (k columns), t=2^J
 X,k=D.nullspace(); V=nm(X)[:,:k]; GV=Gm.dot(V)
 lv=np.linalg.eigvalsh(np.array(V.T.dot(GV),dtype=float)/float(Gf.max())).min()*float(Gf.max())
 def Mint(qn,qd):
     need=2*(1-qn/qd)/lv; J=math.ceil(math.log2(need)/2)
     t2n,t2d=(4**J,1) if J>=0 else (1,4**(-J))
     M=t2d*(qn*Gm-qd*Cm)+qd*t2n*GV.dot(GV.T)      # = qd*t2d*(qG - C + Y Y^T), Y = 2^J G V
     gm=reduce(gcd,[int(v) for v in M.ravel()]); return M//gm,J
 def bareiss(M):
     A=np.array(M,dtype=object); prev=1
     for j in range(len(A)):
         p=A[j,j]
         if p<=0: return False
         if j<len(A)-1: A[j+1:,j+1:]=(p*A[j+1:,j+1:]-np.outer(A[j+1:,j],A[j,j+1:]))//prev
         prev=p
     return True
 def arbpd(M,prec=160):
     ctx.prec=prec; m=len(M); e=[-(abs(int(M[i,i])).bit_length()//2) for i in range(m)]; two=arb(2)
     Sb=arb_mat(m,m,[arb(int(M[i,j]))*(two**(e[i]+e[j])) for i in range(m) for j in range(m)])
     Sf=np.array([float(x.mid()) for x in Sb.entries()]).reshape(m,m); Sf=(Sf+Sf.T)/2
     try: Lf=np.linalg.cholesky(Sf)
     except Exception: return False,0,0
     Lb=arb_mat(m,m,[arb(float(x)) for x in Lf.ravel()])
     Rb=Sb-Lb*Lb.transpose(); Li=Lb.inv()
     fro=lambda B: sum((x*x for x in B.entries()),arb(0)).sqrt().upper()
     a,b=fro(Rb),fro(Li); return bool(a*b*b<1),float(a),float(b)
 def test(qn,qd):
     M,J=Mint(qn,qd); ok,a,b=arbpd(M)
     print("q=%d/%d: Y=2^%d*G*V (%d columns); Arb check ||R||_F * ||L^-1||_F^2 < 1 -> %s"%(qn,qd,J,k,"PASS" if ok else "FAIL"))
     return ok,M
 M,J=Mint(2,3)
 import json
 json.dump({"type":mmm,"n":n,"k":k,"J":J,"M":[[int(v) for v in row] for row in M]},open("/home/claude/lean7-sectors/real/block_%s.json"%mmm,"w"))
 print("dumped",mmm,n,k,"J",J,"maxbits",max(abs(int(v)).bit_length() for v in M.ravel()),flush=True)
