"""A-74: extra lines of relaxed (non-self-dual) p-adic families through E.
Model: Sel = <e0> + Sel_str (l(e0)=1). Direction i has a full form M_i on Sel x Sel
(sym for cyclotomic, alt for ad^0 / weight) or, for the non-geometric third direction,
only a form on Sel_str x Sel (alt on Sel_str x Sel_str, arbitrary e0-column).
phi(p) = sum p_i Phi_i, Phi_i = rows of M_i indexed by Sel_str  ((s-1) x s).
U = span of ker phi(p) over generic p.  Exact arithmetic mod q (prime).
"""
import random, sys
q = 2**61 - 1
R = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
def rnd(): return R.randrange(q)
def sym(n):
    A=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i,n):
            A[i][j]=A[j][i]=rnd()
    return A
def alt(n):
    A=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1,n):
            v=rnd(); A[i][j]=v; A[j][i]=(-v)%q
    return A
def rank(rows):
    M=[r[:] for r in rows]; rk=0; ncol=len(M[0]) if M else 0
    for c in range(ncol):
        piv=None
        for i in range(rk,len(M)):
            if M[i][c]%q: piv=i;break
        if piv is None: continue
        M[rk],M[piv]=M[piv],M[rk]
        inv=pow(M[rk][c],q-2,q)
        M[rk]=[x*inv%q for x in M[rk]]
        for i in range(len(M)):
            if i!=rk and M[i][c]:
                f=M[i][c]; M[i]=[(a-f*b)%q for a,b in zip(M[i],M[rk])]
        rk+=1
    return rk
def kernel(M,n):
    # nullspace basis of rows M (m x n)
    A=[r[:] for r in M]; piv=[]; rk=0
    for c in range(n):
        p=None
        for i in range(rk,len(A)):
            if A[i][c]%q: p=i;break
        if p is None: continue
        A[rk],A[p]=A[p],A[rk]; inv=pow(A[rk][c],q-2,q); A[rk]=[x*inv%q for x in A[rk]]
        for i in range(len(A)):
            if i!=rk and A[i][c]:
                f=A[i][c]; A[i]=[(a-f*b)%q for a,b in zip(A[i],A[rk])]
        piv.append(c); rk+=1
    free=[c for c in range(n) if c not in piv]; basis=[]
    for fc in free:
        v=[0]*n; v[fc]=1
        for i,pc in enumerate(piv): v[pc]=(-A[i][fc])%q
        basis.append(v)
    return basis
def combo(mats,p):
    m=len(mats[0]); n=len(mats[0][0])
    return [[sum(pi*Mi[a][b] for pi,Mi in zip(p,mats))%q for b in range(n)] for a in range(m)]
def U_dim(mats,n,samples=None):
    samples=samples or 3*n+5; vecs=[]; ks=set()
    for _ in range(samples):
        p=[rnd() for _ in mats]
        K=kernel(combo(mats,p),n); ks.add(len(K)); vecs+=K
    return (rank(vecs) if vecs else 0), sorted(ks)
def restrict(M):  # rows Sel_str = indices 1..s-1
    return [row[:] for row in M[1:]]
def third(s):  # non-geometric direction: alt on Sel_str, arbitrary e0 column
    B=alt(s-1); return [[rnd()]+B[i] for i in range(s-1)]
out=[]
for s in range(2,11):
    H=sym(s); W=alt(s)
    e1=U_dim([restrict(H)],s)
    e2=U_dim([restrict(H),restrict(W)],s)
    e3=U_dim([restrict(H),restrict(W),third(s)],s)
    e4=U_dim([H,W],s)                      # self-dual Hida x cyc
    e5=U_dim([restrict(W),third(s)],s)     # two ad^0 directions only
    e2g=U_dim([restrict(H),restrict(sym(s))],s)  # control: two symmetric
    out.append((s,e1,e2,e3,e4,e5,e2g))
    print(f"s={s:2d} E1(cyc)={e1} E2(cyc+wt)={e2} E3(3dir)={e3} E4(selfdual)={e4} E5(alt,alt)={e5} E2'(sym,sym)={e2g}  ceil(s/2)={(s+1)//2}")
