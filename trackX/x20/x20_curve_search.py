"""Random search for admissible degenerate models in S = s sheets glued to order c (x20_curve.py).
usage: python3 x20_curve_search.py s c r trials seed"""
import sys, random, json
from x20_curve import *
s, c, r, trials, seed = map(int, sys.argv[1:6])
random.seed(seed)
D = 10
C = Curve(s, c, D)
def rand_m(maxdeg=4, sparse=0.5):
    base = [random.choice([-2, -1, 0, 1, 1, 2]) if random.random() > sparse else 0 for _ in range(maxdeg + 1)]
    base[0] = 0
    polys = []
    for i in range(s):
        p = list(base[:c]) + [random.choice([-2, -1, 0, 1, 1, 2]) if random.random() > sparse else 0 for _ in range(c, maxdeg + 1)]
        polys.append(p)
    return C.elt(polys)
found = {}
stats = Counter()
for n in range(trials):
    J = [rand_m() for _ in range(r)]
    U = [C.one()] if random.random() < 0.5 else [rand_m(3)]
    L = C.imul(U, J)
    V = [C.one()] if random.random() < 0.3 else C.imul(J, J) + [rand_m(3)]
    try:
        res = analyse(C, J, L, U, V)
    except Exception as ex:
        stats['err'] += 1; continue
    if res is None: stats['fail'] += 1; continue
    stats['ok-shape'] += 1
    if admissible(res):
        key = (res['r'], res['e'])
        stats[str(key)] += 1
        if key not in found:
            found[key] = dict(J=[[x[:6] for x in g] for g in J], U=[[x[:6] for x in g] for g in U],
                              V_extra=None if V == [C.one()] else [x[:6] for x in V[-1]], res=res)
            print(json.dumps({"key": str(key), **found[key]}), flush=True)
print(dict(stats), flush=True)
