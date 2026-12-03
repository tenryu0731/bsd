# I-29 M1b: the G-level "Bockstein pairing" (phi_i u_e phi_j) u tr spans H^3(g, Q(1)) (= Sym^2 (x) z^dual),
# i.e. at the level of the abstract group G the height-type pairing is the universal identity on Sym^2,
# the same for every (E,p) of rank r. Prediction (before run): rank r(r+1)/2 mod coboundaries, cocycles. (95%)
import itertools,os,importlib.util
from fractions import Fraction as Fr
spec=importlib.util.spec_from_file_location('m',os.path.join(os.path.dirname(os.path.abspath(__file__)),'i29_lie.py'))
m=importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
def phi(i,x):
    if x<4: return None
    a,k=(x-4)%2,(x-4)//2
    return a if k==i else None
def e(a,b): return 0 if a is None or b is None else (1 if (a,b)==(0,1) else (-1 if (a,b)==(1,0) else 0))
for r in (1,2,3):
    gl,n,br=m.setup(r); d,rho=m.module('Q1',gl,n)
    tr=lambda x: Fr(gl[x][0][0]+gl[x][1][1]) if x<4 else Fr(0)
    rows2,_,_=m.ce_matrix(2,n,br,d,rho); rows3,_,_=m.ce_matrix(3,n,br,d,rho)
    S3=list(itertools.combinations(range(n),3))
    def c2(i,j,x,y): return Fr(e(phi(i,x),phi(j,y))-e(phi(i,y),phi(j,x)))
    cocs=[]
    for i in range(r):
        for j in range(i,r):
            # (a u b)(x,y,z) for a in C^2, b in C^1 : a(x,y)b(z) - a(x,z)b(y) + a(y,z)b(x)
            cocs.append([c2(i,j,x,y)*tr(z)-c2(i,j,x,z)*tr(y)+c2(i,j,y,z)*tr(x) for (x,y,z) in S3])
    iscoc=all(not any(sum(a*b for a,b in zip(row,c)) for row in rows3) for c in cocs)
    B=[list(col) for col in zip(*rows2)]
    rB=m.rank(B,len(rows2)); rBC=m.rank(B+cocs,len(rows2))
    h,_=m.cohom(r,'Q1',qmax=3) if r<3 else (None,None)
    print(f"r={r}: cocycles={iscoc}, rank mod coboundaries={rBC-rB} (expect {r*(r+1)//2})" + (f", dim H^3(g,Q1)={h[3]}" if h else ""))
