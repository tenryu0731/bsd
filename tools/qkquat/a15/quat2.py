import sys, itertools
from quat import *
def stab(ss,C,s):
    i,P=ss.reps[s]
    return sum(1 for u in C.units[i] if ss.actpt(ss.rhoall(u),P)==P)//2
if __name__=="__main__":
    ainv=sys.argv[1]; p=int(sys.argv[2]); k=int(sys.argv[3]); ell=int(sys.argv[4])
    E,N,A,C,ss,g,primes=setup(ainv,p,k,ell)
    M=p**k
    for D in map(int,sys.argv[5:]):
        emb=embeddings(A,C,D)
        roots={q:int(pari.lift(pari.sqrt(pari.Mod(D,q)))) for q in primes}
        orient={q:roots[q] for q in primes}
        pts=ss_points(A,C,ss,emb,D,orient)
        w=[stab(ss,C,s) for s in pts]
        print("D",D,"w",w,"g",sorted(int(g[s])%M for s in pts),"g*w",sorted(int(g[s])*ww%M for s,ww in zip(pts,w)),"g/w",sorted(int(g[s])*pow(ww,-1,M)%M for s,ww in zip(pts,w)),flush=True)
