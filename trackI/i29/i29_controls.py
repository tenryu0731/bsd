# I-29 M1 controls: d^2 = 0 on the CE complex, and a negative control
# (non-equivariant symmetric pairing instead of the Weil pairing must NOT give a cocycle into Q(1)).
import itertools
from fractions import Fraction as Fr
import importlib.util,sys,os
spec=importlib.util.spec_from_file_location('m',os.path.join(os.path.dirname(os.path.abspath(__file__)),'i29_lie.py'))
m=importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
for r in (1,2):
    for kind in ('Q0','Q1','V'):
        gl,n,br=m.setup(r); d,rho=m.module(kind,gl,n)
        ok=True
        for q in range(3):
            A,_,_=m.ce_matrix(q,n,br,d,rho); B,_,_=m.ce_matrix(q+1,n,br,d,rho)
            # B*A = 0 ?
            cols=list(zip(*A))
            for row in B:
                for c in cols:
                    if sum(a*b for a,b in zip(row,c))!=0: ok=False;break
                if not ok: break
        print(f"r={r} M={kind}: d^2=0 for q=0..2: {ok}")
gl,n,br=m.setup(2); d,rho=m.module('Q1',gl,n)
rows2,_,_=m.ce_matrix(2,n,br,d,rho)
S2=list(itertools.combinations(range(n),2))
def phi(i,x):
    if x<4: return None
    a,k=(x-4)%2,(x-4)//2
    return a if k==i else None
def esym(a,b): return 0 if a is None or b is None else (1 if a==b else 0)
v=[Fr(esym(phi(0,x),phi(1,y))-esym(phi(0,y),phi(1,x))) for (x,y) in S2]
print("negative control (symmetric non-equivariant pairing) is cocycle:", not any(sum(a*b for a,b in zip(row,v)) for row in rows2))
