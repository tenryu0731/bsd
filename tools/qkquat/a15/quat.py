# quaternion side: optimal embeddings of O_D (D fundamental, ell inert, N-primes split) into the Eichler orders,
# their SS points for each N-orientation, and the multiset of g_tool values.
import sys, os, itertools
from collections import Counter
from fractions import Fraction as Fr
TD=os.environ.get('QKDIR', os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0,TD)
import numpy as np
import qk3
from qk3 import Alg, Classes, SS, pari, kerline
def setup(ainv, p, k, ell):
    E=pari('ellinit(%s)'%ainv); N=int(pari.ellglobalred(E)[0])
    A=Alg(ell); primes=[int(t) for t in pari.factor(N)[0]]
    C=Classes(A,N*p); ss=SS(A,C,N,primes)
    cf=os.path.join(TD,'cache','g3_%d_%d_%d_%d.npy'%(N,ell,p,k))
    g=qk3.load_verified(ss,E,p**k,N*ell*p,qk3.tagged(cf,E),cf)   # L-05: only a g verified for THIS curve
    assert g is not None, ("no verified cache for this curve; run qk3.py first", cf)
    return E,N,A,C,ss,g,primes
def embeddings(A,C,D):
    out=[]
    for j in range(C.H):
        Or=C.OR[j]; seen=set()
        for s in Or.vecs_of_norm(-D):
            if s[0]!=0: continue
            if not Or.contains(A.scal(Fr(1,2),A.add((D,0,0,0),s))): continue
            key=min(tuple(Or.coords(A.conjby(u,s))) for u in C.units[j])
            if key in seen: continue
            seen.add(key); out.append((j,s))
    return out
def ss_points(A,C,ss,emb,D,orient):
    """orient: dict q -> b_q (b_q^2 = D mod q); line = ker(rho_q(s) - b_q)"""
    pts=[]
    for j,s in emb:
        P=[]
        for q in ss.primes:
            b=orient[q]
            P.append(kerline(ss.rho[q](A.add(s,(-b,0,0,0))),q))
        pts.append(ss.index(j,tuple(P)))
    return pts
if __name__=="__main__":
    ainv=sys.argv[1]; p=int(sys.argv[2]); k=int(sys.argv[3]); ell=int(sys.argv[4])
    E,N,A,C,ss,g,primes=setup(ainv,p,k,ell)
    for D in map(int,sys.argv[5:]):
        emb=embeddings(A,C,D)
        h=int(pari.qfbclassno(D))
        roots={q:int(pari.lift(pari.sqrt(pari.Mod(D,q)))) for q in primes}
        print("D",D,"h",h,"#emb",len(emb))
        for signs in itertools.product((1,-1),repeat=len(primes)):
            orient={q:(sg*roots[q])%q for q,sg in zip(primes,signs)}
            pts=ss_points(A,C,ss,emb,D,orient)
            vals=sorted(int(g[s])%p**k for s in pts)
            print("  orient",signs,"vals",vals,"distinct pts",len(set(pts)))
