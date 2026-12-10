import itertools, json, sys, time
from cx import *
RP2 = [(1,2,3),(1,3,4),(1,4,5),(1,5,6),(1,2,6),(2,3,5),(2,4,5),(2,4,6),(3,4,6),(3,5,6)]
RP2 = [tuple(x-1 for x in t) for t in RP2]
TOR = [tuple(sorted(((i)%7,(i+1)%7,(i+3)%7))) for i in range(7)] + [tuple(sorted((i%7,(i+2)%7,(i+3)%7))) for i in range(7)]
cplx = {
 'S2=bd(Delta3)': build(4, list(itertools.combinations(range(4),3))),
 'Delta4^(2)': build(5, list(itertools.combinations(range(5),3))),
 'RP2_6': build(6, RP2),
 'Torus_7': build(7, TOR),
 'Delta5^(2)': build(6, list(itertools.combinations(range(6),3))),
}
res = {}
for name, X in cplx.items():
    b1, tors = integer_homology(X)
    row = dict(V=X['nv'], E=len(X['E']), T=len(X['T']), H1Z=(b1, tors))
    for p in (2,3,5):
        t=time.time(); c = cosystolic(X, p)
        row[p] = dict(h1=h1_dim(X,p), **({} if c is None else {k:c[k] for k in ('h','h_num','h_den','h_norm','systole')}))
        row[p]['sec'] = round(time.time()-t,1)
    res[name] = row
    print(name, json.dumps(row), flush=True)
