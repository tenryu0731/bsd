# I-29 M1: Chevalley-Eilenberg cohomology of the point-Kummer Lie algebra
#   g = w x| gl2,  w = V (x) Q^r  (V = standard 2-dim), [w,w] = 0
# with coefficients M in {Q(0) trivial, Q(1) = det (gl2 acts by trace, w by 0), V (gl2 standard, w by 0)}.
# Exact rational arithmetic (fractions), own Gaussian elimination.
# Predictions recorded before running (log I251):
#  H^q(g,Q(0))  q=0..3 : 1,1,0,1-? (only b=0 survives: H^*(gl2) = 1,1,0,1)
#  H^q(g,Q(1))  q=0..3 : 0,0,r(r+1)/2, r(r+1)/2
#  H^q(g,V)     q=0..3 : 0,r,r,0
#  cups: phi_i u_e phi_j (Weil pairing) span H^2(g,Q(1)); phi_i u tr span H^2(g,V).
import itertools
from fractions import Fraction as Fr

def rank(rows, ncols):
    rows=[r[:] for r in rows if any(r)]
    rk=0; col=0; m=len(rows)
    while rk<m and col<ncols:
        piv=next((i for i in range(rk,m) if rows[i][col]!=0),None)
        if piv is None: col+=1; continue
        rows[rk],rows[piv]=rows[piv],rows[rk]
        pv=rows[rk][col]
        for i in range(m):
            if i!=rk and rows[i][col]!=0:
                f=rows[i][col]/pv
                rows[i]=[a-f*b for a,b in zip(rows[i],rows[rk])]
        rk+=1; col+=1
    return rk

def setup(r):
    # basis: 0..3 gl2 (E,F,H,Z), then w: 4+ (a+2k)
    gl=[[[0,1],[0,0]],[[0,0],[1,0]],[[1,0],[0,-1]],[[1,0],[0,1]]]
    n=4+2*r
    def mat_to_gl(Mx):  # express 2x2 matrix in basis E,F,H,Z
        a,b,c,d=Mx[0][0],Mx[0][1],Mx[1][0],Mx[1][1]
        return {0:Fr(b),1:Fr(c),2:Fr(a-d,2),3:Fr(a+d,2)}
    def mul(A,B): return [[sum(A[i][k]*B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    br={}  # br[(i,j)] = dict k->coef
    for i in range(n):
        for j in range(n):
            res={}
            if i<4 and j<4:
                A,B=gl[i],gl[j]; C=[[x-y for x,y in zip(r1,r2)] for r1,r2 in zip(mul(A,B),mul(B,A))]
                res={k:v for k,v in mat_to_gl(C).items() if v!=0}
            elif i<4 and j>=4:
                a,k=(j-4)%2,(j-4)//2
                for c in range(2):
                    if gl[i][c][a]!=0: res[4+c+2*k]=Fr(gl[i][c][a])
            elif i>=4 and j<4:
                a,k=(i-4)%2,(i-4)//2
                for c in range(2):
                    if gl[j][c][a]!=0: res[4+c+2*k]=-Fr(gl[j][c][a])
            br[(i,j)]=res
    return gl,n,br

def module(kind,gl,n):
    # returns dim, rho[i] as matrix (list of lists) for basis element i
    if kind=='Q0': d=1; rho=[[[Fr(0)]] for i in range(n)]
    elif kind=='Q1': d=1; rho=[[[Fr(gl[i][0][0]+gl[i][1][1])]] if i<4 else [[Fr(0)]] for i in range(n)]
    elif kind=='V': d=2; rho=[[[Fr(x) for x in row] for row in gl[i]] if i<4 else [[Fr(0)]*2 for _ in range(2)] for i in range(n)]
    return d,rho

def ce_matrix(q,n,br,d,rho):
    # d: C^q -> C^{q+1}, C^q = Hom(wedge^q g, M); basis (subset S of size q, m)
    Sq=list(itertools.combinations(range(n),q)); Sq1=list(itertools.combinations(range(n),q+1))
    idx={s:i for i,s in enumerate(Sq)}
    rows=[]  # one row per (T in Sq1, m) ; columns (S,m')
    ncols=len(Sq)*d
    def coord(lst):  # sort tuple with sign
        if len(set(lst))<len(lst): return None,0
        sgn=1; l=list(lst)
        for i in range(len(l)):
            for j in range(len(l)-1-i):
                if l[j]>l[j+1]: l[j],l[j+1]=l[j+1],l[j]; sgn=-sgn
        return tuple(l),sgn
    for T in Sq1:
        for m in range(d):
            row=[Fr(0)]*ncols
            # (df)(x_0..x_q) = sum_i (-1)^i x_i f(..^i..) + sum_{i<j} (-1)^{i+j} f([x_i,x_j], ..^i..^j..)
            for i in range(q+1):
                rest=T[:i]+T[i+1:]
                for mp in range(d):
                    c=rho[T[i]][m][mp]
                    if c!=0: row[idx[rest]*d+mp]+=(-1)**i*c
            for i in range(q+1):
                for j in range(i+1,q+1):
                    rest=tuple(x for t,x in enumerate(T) if t not in (i,j))
                    for k,c in br[(T[i],T[j])].items():
                        S,sg=coord((k,)+rest)
                        if S is None: continue
                        row[idx[S]*d+m]+=(-1)**(i+j)*sg*c
            rows.append(row)
    return rows,ncols,Sq

def cohom(r,kind,qmax=3):
    gl,n,br=setup(r); d,rho=module(kind,gl,n)
    ranks={}
    for q in range(qmax+2):
        rows,nc,_=ce_matrix(q,n,br,d,rho); ranks[q]=rank(rows,nc)
    import math
    dims={q:math.comb(n,q)*d for q in range(qmax+2)}
    return {q:dims[q]-ranks[q]-(ranks[q-1] if q>0 else 0) for q in range(qmax+1)},(gl,n,br,d,rho)

def cup_test(r):
    # H^2(g,Q1) spanned by phi_i u_e phi_j ? and H^2(g,V) spanned by phi_i u tr ?
    out={}
    for kind in ('Q1','V'):
        gl,n,br=setup(r); d,rho=module(kind,gl,n)
        rows1,nc1,S1=ce_matrix(1,n,br,d,rho)  # d1 : C^1 -> C^2  (rows indexed by (T,m))
        rows2,nc2,S2=ce_matrix(2,n,br,d,rho)
        # image of d1 = column space of matrix d1 (rows = C^2 coords)
        S2idx=list(itertools.combinations(range(n),2))
        def phi(i,x):  # Kummer cocycle phi_i : g -> V, as vector or None
            if x<4: return None
            a,k=(x-4)%2,(x-4)//2
            return a if k==i else None
        cocs=[]
        if kind=='Q1':
            def e(a,b): return 0 if a is None or b is None else (1 if (a,b)==(0,1) else (-1 if (a,b)==(1,0) else 0))
            for i in range(r):
                for j in range(i,r):
                    v=[Fr(e(phi(i,x),phi(j,y))-e(phi(i,y),phi(j,x))) for (x,y) in S2idx]
                    cocs.append(v)
        else:
            tr=lambda x: Fr(gl[x][0][0]+gl[x][1][1]) if x<4 else Fr(0)
            for i in range(r):
                v=[]
                for (x,y) in S2idx:
                    for m in range(2):
                        val=(Fr(1) if phi(i,x)==m else Fr(0))*tr(y)-(Fr(1) if phi(i,y)==m else Fr(0))*tr(x)
                        v.append(val)
                cocs.append(v)
        # cocycle check: d2(c)=0
        def apply(rows,v): return [sum(a*b for a,b in zip(row,v)) for row in rows]
        iscoc=all(not any(apply(rows2,c)) for c in cocs)
        # independence mod coboundaries: rank([B | cocs]) - rank(B)
        B=[list(col) for col in zip(*rows1)]  # columns of d1 as vectors in C^2
        rB=rank(B,len(rows1)); rBC=rank(B+cocs,len(rows1))
        out[kind]=(iscoc,rBC-rB,len(cocs))
    return out

if __name__=='__main__':
    for r in (1,2):
        for kind in ('Q0','Q1','V'):
            h,_=cohom(r,kind,qmax=3)
            print(f"r={r} M={kind}: dims H^0..H^3 =",[h[q] for q in range(4)])
        print(f"r={r} cups:",cup_test(r))
    for kind in ('Q1','V'):
        h,_=cohom(3,kind,qmax=2)
        print(f"r=3 M={kind}: dims H^0..H^2 =",[h[q] for q in range(3)])
    print("r=3 cups:",cup_test(3))
