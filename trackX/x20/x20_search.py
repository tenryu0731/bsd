"""X-20 search over the fiber product T = k[X,t,y]/(y(y-t)) (two sheets glued along SK curve t=0)
and three glued sheets, with (E1) L = U J.  Prints the first models found per (r, type)."""
import itertools, sys
from collections import Counter, defaultdict
from x20_models import *

which = sys.argv[1] if len(sys.argv) > 1 else "fiber"
D = 8
R = fiber_product(D) if which == "fiber" else triple(D)
s = R.s
one = R.const(); X = R.X(); t = R.t()
def sheet(k, poly):
    return tuple(poly if j == k else {} for j in range(s))
def add(*xs):
    r = [dict() for _ in range(s)]
    for x in xs:
        for j in range(s):
            for mm, c in x[j].items(): r[j][mm] = r[j].get(mm, 0) + c
    return tuple({k: c for k, c in d.items() if c} for d in r)
def sc(c, x): return tuple({k: c * v for k, v in d.items()} for d in x)
E = [sheet(k, {(0, 1): 1}) for k in range(s)]          # e_k = t on sheet k
sk = [t] + E[1:]
# homogeneous elements of degree 1 and 2 (up to scaling)
deg1 = [X] + E + [add(E[0], sc(-1, E[1]))] + ([add(E[0], sc(-1, E[2])), add(E[1], sc(-1, E[2]))] if s == 3 else []) \
       + [add(E[0], sc(2, E[1])) ]
deg2 = [R.emul(a, b) for a, b in itertools.combinations_with_replacement([X] + E, 2)]
deg2 = [x for x in deg2 if any(x[j] for j in range(s))]
deg2 += [R.emul(X, x) for x in deg1[1 + s:]] + [R.emul(t, x) for x in deg1[1 + s:]]
cands = deg1 + deg2
Jlist = [list(c) for k in (int(sys.argv[2]),) for c in itertools.combinations(cands, k)]
Vextra = [None] + cands
Ulist = [[one]] if len(sys.argv) < 4 else [[one], [t], [X]]
stats = Counter(); ex = {}
for J in Jlist:
    J2 = R.imul(J, J)
    for U in Ulist:
        L = R.imul(U, J)
        for v in Vextra:
            V = J2 + ([v] if v is not None else [])
            res = analyse(R, J, L, U, V, sk)
            if res is None or not res['C'] or not res['N_ok']: continue
            if res['Ext(chi,1)'] > 1 or res['Ext(1,chi)'] > 1: continue
            key = (res['r'], res['e'])
            stats[key] += 1
            if key not in ex:
                ex[key] = (J, U, v, res)
for k in sorted(stats):
    J, U, v, res = ex[k]
    deg = "degenerate" if any(x >= 2 for x in k[1]) else "Sch^Sel"
    print(f"r={k[0]} e={k[1]} {deg}: {stats[k]} models; e.g. J={J} U={U} extra v={v} N={res['N']}")
