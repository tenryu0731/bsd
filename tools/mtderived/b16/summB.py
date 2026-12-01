import json,glob
from collections import Counter
T=Counter()
for f in sorted(glob.glob('out/B.*.json')):
    r=json.load(open(f)); c=Counter(); lowbad=0
    for k,x in r['pair'].items():
        ok = x['v111']==x['vHw']
        c[(x['vHw'],x['v111'])]+=1; T['ok' if ok else 'bad']+=1
        if x['vw']>0: T['w_div_p']+=1
        lowbad+=sum(1 for kk,vv in x['t'].items() if sum(map(int,kk))<=2 and vv%(r['p']**2))
    print(r['lab'],'p',r['p'],'L',r['L'],'(v(Hw),v[x1x2y]) counts',dict(c),'low!=0 mod p^2:',lowbad)
print(dict(T))
