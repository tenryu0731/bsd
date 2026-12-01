# summary table for phase A
import json, glob, sys
from collections import Counter
sys.argv=[sys.argv[0]]
exec(open('anaA3.py').read().split('tot=Counter()')[0])
rows=[]; T=Counter()
for f in sorted(glob.glob('out/A.*.json')):
    r=json.load(open(f)); p=r['p']; H=[[x%p for x in row] for row in r['H']]; Z=[[0]*3 for _ in range(3)]
    D0=detpoly(Z,Z,H,p); y3=r['theta_p3']['003']%p
    c=ratio((-y3)%p, D0['003'], p)
    lowp=sum(1 for k,v in r['theta_p3'].items() if sum(map(int,k))<=2 and v%p)
    q0=0; q1=Counter(); q2=Counter(); q2s=Counter(); q2x=Counter()
    for key,t in r['pair'].items():
        a,b=key.split(','); M=detpoly(r['B'][a],r['B'][b],H,p)
        q0+=sum(1 for k,v in t.items() if sum(map(int,k))<=2 and v%p)
        for k in ['210','120'] + (['300','030'] if p>3 else []): q1['0' if t[k]%p==0 else 'nz']+=1
        for k in ['201','021','102','012','003']: q2x['0' if t[k]%p==0 else 'nz']+=1   # Euler-factor vanishing
        q2[ratio((-t['111'])%p,M['111'],p)]+=1
    for l,t in r['single'].items():
        M=detpoly(r['B'][l],Z,H,p)
        q0+=sum(1 for k,v in t.items() if sum(map(int,k))<=2 and v%p)
        for k in ['201'] + (['300'] if p>3 else []): q1['0' if t[k]%p==0 else 'nz']+=1
        q2x['0' if t['003']%p==0 else 'nz']+=1
        q2s[ratio(t['102']%p,M['102'],p)]+=1
    nzv=set(k for k in q2 if k not in ('z','Z!')); nzs=set(k for k in q2s if k not in ('z','Z!'))
    okQ2 = len(nzv)<=1 and q2['Z!']==0
    okQ2c = okQ2 and (not nzv or nzv=={c})
    okS = len(nzs)<=1 and q2s['Z!']==0 and (not nzs or nzs=={c})
    T['curves']+=1; T['pairs']+=len(r['pair']); T['pairs_nz']+=sum(v for k,v in q2.items() if k not in ('z','Z!')); T['pairs_z']+=q2['z']; T['Zbang']+=q2['Z!']
    T['Q2ok']+=okQ2; T['Q2c_ok']+=okQ2c; T['single_ok']+=okS; T['q0bad']+=q0+lowp; T['q1nz']+=q1['nz']; T['q1z']+=q1['0']; T['euler_nz']+=q2x['nz']
    print(f"{r['lab']:9s} p={p} n={r.get('n',2)} c={c} pairs={len(r['pair'])} Q2={dict(q2)} single={dict(q2s)} Q0bad={q0+lowp} Q1={dict(q1)} euler_nz={q2x['nz']} {'OK' if okQ2c and okS else 'CHECK'}")
print(dict(T))
