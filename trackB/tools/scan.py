import itertools, sys
from functools import lru_cache
def primes_of(n):
    ps=[];d=2
    while d*d<=n:
        if n%d==0:
            ps.append(d)
            while n%d==0:n//=d
        d+=1
    if n>1: ps.append(n)
    return ps
def sqf(v,ps):
    s=1 if v>0 else -1; v=abs(v)
    for p in ps:
        while v%(p*p)==0: v//=p*p
    return s*v
@lru_cache(None)
def obstructed(a,b,c,m,p):
    for X in range(m):
        for Y in range(m):
            for Z in range(m):
                if (a*X*X+b*Y*Y-c*Z*Z)%m==0 and not (X%p==0 and Y%p==0 and Z%p==0):
                    return False
    return True
def run(n, A):
    ps=sorted(set([2]+primes_of(n)))
    D=[]
    import itertools
    for k in range(len(ps)+1):
        for c in itertools.combinations(ps,k):
            v=1
            for q in c: v*=q
            D+= [v,-v]
    mods=[]
    for p in ps:
        mods+= [(p*p,p)] + ([(8,2),(16,2),(32,2)] if p==2 else [(p**3,p)])
    res={}
    for d1,d2 in itertools.product(D,D):
        if (d1,d2) in A: res[(d1,d2)]='A';continue
        if (d1>0)!=(d2>0): res[(d1,d2)]='sign';continue
        d3=sqf(d1*d2,ps)
        eqs=[('12',d1,-d2,n),('31',d3,-d1,n),('32',d3,-d2,2*n)]
        found=None
        for m,p in sorted(mods):
            for name,a,b,c in eqs:
                if obstructed(a,b,c,m,p): found=(name,a,b,c,m,p);break
            if found:break
        res[(d1,d2)]=found
    return res
if __name__=='__main__':
    n=int(sys.argv[1]); 
    A=eval(sys.argv[2])
    r=run(n,A)
    for k,v in r.items(): print(k,v)
    print('unresolved',[k for k,v in r.items() if v is None])
