import collections, numpy as np, sys
from math import sqrt
def leg(a,p):
    a%=p
    return 0 if a==0 else (1 if pow(a,(p-1)//2,p)==1 else -1)
for R in '12':
    rows=[l.split('\t') for l in open(f'out/r{R}.tsv')]
    n=len(rows)
    print('rank',R,'pairs',n,'curves',len({r[0]+r[1] for r in rows}),'eps=+1 frac',sum(int(r[7])==1 for r in rows)/n)
    for d in [-1,2,-2,3,-3,5,-5,6,-6,7,-7]:
        s=[int(r[7])*leg(d,int(r[2])) for r in rows if leg(d,int(r[2]))!=0]
        print(f' universal d={d}: sum {sum(s)} over {len(s)} z={sum(s)/sqrt(len(s)):.2f}')
    for name,f in [('(a_p/p)',lambda r:leg(int(r[3]),int(r[2]))),('(#E/p)',lambda r:leg(int(r[2])+1-int(r[3]),int(r[2]))),('(a_p-1/p)',lambda r:leg(int(r[3])-1,int(r[2]))),('(N/p)',lambda r:leg(int(r[0]),int(r[2]))),('(-N/p)',lambda r:leg(-int(r[0]),int(r[2])))]:
        s=[int(r[7])*f(r) for r in rows if f(r)!=0]
        print(f' {name}: sum {sum(s)} over {len(s)} z={sum(s)/sqrt(len(s)):.2f}')
    # per-curve chi2 for #E/p
    cur=collections.defaultdict(list)
    for r in rows: cur[r[0]+r[1]].append(r)
    for name,f in [('(a_p/p)',lambda r:leg(int(r[3]),int(r[2]))),('(#E/p)',lambda r:leg(int(r[2])+1-int(r[3]),int(r[2])))]:
        zs=[sum(int(r[7])*f(r) for r in c)/sqrt(len(c)) for c in cur.values()]
        print(f' per-curve {name}: sum z^2={sum(z*z for z in zs):.1f} (df {len(zs)}), max|z| {max(abs(z) for z in zs):.2f}')
    vs=collections.Counter(int(r[4]) for r in rows); print(' valuation dist',sorted(vs.items()))
