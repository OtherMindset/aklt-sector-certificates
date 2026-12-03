# Exact rebuild (from paper formulas only) of sector forms B,C and rank-lift test q*B-C+YY^T > 0 (ball arithmetic, prec 192).
# Y Y^T = 2 B Z (Z^T B Z)^-1 Z^T B, Z = exact basis of ker(B-C). Pair label A-B: A external type, B private type.
import numpy as np
from itertools import product
from math import comb
from flint import fmpz_mat, fmpq_mat, fmpq, arb, arb_mat, ctx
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
def ab(Q): return arb_mat(Q)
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
def lift_test(Bz,Cz,rho,n,qn,qd,BZ,W):
    # (qd*rho)*(qB-C+YY^T), YY^T = 2 BZ W BZ^T, W=(Z^T B Z)^-1: integer part + ball part; only upper blocks of the ball matrix are used by pd()
    T=arb_mat(Bz*(qn*rho)-Cz*qd)+(BZ*W*(2*qd*rho))*BZ.transpose(); r=pd(T); del T; return r
def test(kind,ts,k_paper,qs):
    Bz,Cz,rho,n=build(kind,*ts); sym=Bz==Bz.transpose() and Cz==Cz.transpose(); posB=pd(arb_mat(Bz))
    Zb,nul=(Bz*rho-Cz).nullspace(); Z=arb_mat(fmpz_mat(n,nul,[Zb[i,j] for i in range(n) for j in range(nul)])); del Zb
    BZ=arb_mat(Bz)*Z; W=(Z.transpose()*BZ).inv()
    name=('-'.join(ts) if kind=='pair' else '(%s,%s)|%s'%ts); q=(49,1600) if kind=='pair' else (1,20)
    print(kind,name,'n=%d k_paper=%d nullity=%d sym=%s B_posdef=%s'%(n,k_paper,nul,sym,posB),'| q=%d/%d lift_pass=%s'%(*q,lift_test(Bz,Cz,rho,n,*q,BZ,W)),
      ''.join('| q=%s lift_pass=%s'%(x,lift_test(Bz,Cz,rho,n,x.p,x.q,BZ,W)) for x in qs),flush=True)


import sys, json, math, hashlib
from functools import reduce
from math import gcd
sys.set_int_max_str_digits(0)
kind=sys.argv[1]; ts=tuple(sys.argv[2].split(',')); out=sys.argv[3]; linkout=sys.argv[4]; n_exp=int(sys.argv[5]); k_exp=int(sys.argv[6])
Bz,Cz,rho,n=build(kind,*ts)
rho=int(rho)
qn,qd=(49,1600) if kind=='pair' else (1,20)
symB=Bz==Bz.transpose(); symC=Cz==Cz.transpose()
D=Bz*rho-Cz
X,nul=D.nullspace()
V=fmpz_mat(n,nul,[X[i,j] for i in range(n) for j in range(nul)])
bits=lambda A:max(abs(int(A[i,j])).bit_length() for i in range(A.nrows()) for j in range(A.ncols()))
print("n",n,"k",nul,"rho bits",rho.bit_length(),"Bz bits",bits(Bz),"Cz bits",bits(Cz),"nullspace basis bits",bits(V),"symB",symB,"symC",symC,flush=True)
assert n==n_exp and nul==k_exp and symB and symC, ("mismatch with the paper's row", n, n_exp, nul, k_exp, symB, symC)
BV=Bz*V
G=V.transpose()*BV
Gf=np.array([[float(int(G[i,j])) for j in range(nul)] for i in range(nul)])
lv=float(np.linalg.eigvalsh(Gf/np.abs(Gf).max()).min()*np.abs(Gf).max())
need=2*(1-qn/qd)/lv; J=math.ceil(math.log2(need)/2)
t2n,t2d=(4**J,1) if J>=0 else (1,4**(-J))
# M*g = t2d*(qn*rho*Bz - qd*Cz) + qd*rho*t2n*Y Y^T with Y = B V   (= qd*rho*t2d*(qB - C + 2^{2J} Y Y^T), C = Cz/rho)
M=(Bz*(qn*rho)-Cz*qd)*t2d+(BV*BV.transpose())*(qd*rho*t2n)
ent=[int(M[i,j]) for i in range(n) for j in range(n)]
g=reduce(gcd,ent)
Ml=[[int(M[i,j])//g for j in range(n)] for i in range(n)]
print("J",J,"M bits",max(abs(v) for row in Ml for v in row).bit_length(),"gcd bits",g.bit_length(),flush=True)
json.dump({"n":n,"k":nul,"J":J,"M":Ml},open(out,"w"))
link={"kind":kind,"types":list(ts),"n":n,"k":nul,"qn":qn,"qd":qd,"rho":rho,"J":J,"t2n":t2n,"t2d":t2d,"g":g,
      "formula":"g*M = t2d*(qn*rho*Bz - qd*Cz) + qd*rho*t2n*Y*Y^T; B = Bz, C = Cz/rho, Y = Bz*V (V integer basis of ker(rho*Bz - Cz))",
      "Bz_lower":[[int(Bz[i,j]) for j in range(i+1)] for i in range(n)],
      "Cz_lower":[[int(Cz[i,j]) for j in range(i+1)] for i in range(n)],
      "Y":[[int(BV[i,l]) for l in range(nul)] for i in range(n)],
      "V":[[int(V[i,l]) for l in range(nul)] for i in range(n)]}
json.dump(link,open(linkout,"w"))
for p in (out,linkout):
    h=hashlib.sha256(open(p,'rb').read()).hexdigest(); print("sha256",p.rsplit('/',1)[-1],h,flush=True)
print("DUMP_OK",flush=True)
