import json,sys
import math
def primes(n):
    s=[1]*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=[0]*len(s[i*i::i])
    return [i for i in range(n+1) if s[i]]
for n in ['389a1','5077a1']:
    R=[json.loads(l) for l in open(n+'.jsonl')]
    ps=[r['p'] for r in R]
    e1=sum(1/p for p in ps); e2=sum(1/p**2 for p in ps)
    neg=[r['p'] for r in R if r['vT']<0]
    v1=[(r['p'],r['vT']) for r in R if r['vT']>=1]
    v2=[(r['p'],r['vT']) for r in R if r['vT']>=2]
    an=[(r['p'],r['ap'],r['idx'],r['vR'],r['vT']) for r in R if r['vE']>0]
    sha=[(r['p'],r.get('vLp'),r.get('vSha')) for r in R if 'vSha' in r]
    err=[r['p'] for r in R if 'bsd_err' in r]
    print(f"{n}: ordinary good p tested={len(R)} (max p {max(ps)}); vT<0: {neg}; vT>=1: {v1} (expect {e1:.2f}); vT>=2: {v2} (expect {e2:.3f})")
    print(f"  anomalous (p,ap,idx,vR,vT): {an}")
    print(f"  ellpadicbsd vSha by p: {sha}; overflow at {err}")
