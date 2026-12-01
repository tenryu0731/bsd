# B-17 analysis: for each curve, best global d (|d|<=1e4 squarefree) matching eps_p; null by random signs
import sys, numpy as np, collections
from math import comb, log10
R=sys.argv[1]; NSIM=int(sys.argv[2]) if len(sys.argv)>2 else 200
rows=[l.rstrip('\n').split('\t') for l in open(f'out/r{R}.tsv')]
cur=collections.OrderedDict()
for r in rows: cur.setdefault(r[0]+r[1],[]).append((int(r[2]),int(r[7]),int(r[3])))
def sqfree(n):
    k=2
    while k*k<=n:
        if n%(k*k)==0: return False
        k+=1
    return True
pos=[d for d in range(1,10001) if sqfree(d)]
cands=np.array(pos+[-d for d in pos])
allp=sorted({p for c in cur.values() for p,_,_ in c})
def leg(a,p):
    a%=p
    if a==0: return 0
    return 1 if pow(a,(p-1)//2,p)==1 else -1
L={p:np.array([leg(int(d),p) for d in cands]) for p in allp}
def tail(n,k): return sum(comb(n,j) for j in range(k,n+1))/2**n
def best(ps,eps):
    M=np.stack([L[p] for p in ps],1)  # cands x n
    e=np.array(eps)
    valid=(M!=0); agree=((M==e)&valid).sum(1); n=valid.sum(1)
    # score: binomial tail
    sc=np.array([tail(int(n[i]),int(agree[i])) for i in range(len(cands))]) if False else None
    frac=agree/n; z=(agree-n/2)/np.sqrt(n/4)
    i=int(np.argmax(z)); return int(cands[i]),int(agree[i]),int(n[i]),float(z[i]),int((agree==n).sum())
rng=np.random.default_rng(17)
print('curve n_p best_d agree/n z perfect | null: mean max z, 95%, 99%, sim perfect | corr (ap/p) (#E/p)')
allz=[];allnull=[]
for k,c in cur.items():
    ps=[p for p,_,_ in c]; eps=[e for _,e,_ in c]
    d,a,n,z,pf=best(ps,eps)
    nz=[];npf=0
    for s in range(NSIM):
        r=best(ps,list(rng.choice([-1,1],len(ps)))); nz.append(r[3]); npf+=r[4]
    nz=np.array(nz); allz.append(z); allnull+=list(nz)
    c1=sum(e*leg(ap,p) for p,e,ap in c); c2=sum(e*leg(p+1-ap,p) for p,e,ap in c)
    print(f'{k} {len(ps)} {d} {a}/{n} {z:.2f} {pf} | {nz.mean():.2f} {np.quantile(nz,.95):.2f} {np.quantile(nz,.99):.2f} {npf} | {c1:+d} {c2:+d}')
allnull=np.array(allnull)
print('overall: max z obs',max(allz),'mean obs',np.mean(allz),'mean null',allnull.mean(), 'frac obs above null 95%:',np.mean([z>np.quantile(allnull,.95) for z in allz]))
