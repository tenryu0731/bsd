#!/usr/bin/env python3
"""B-55 E2d: joint check: additive f = g on (transversal) + (all classes with N0 semisimple, i.e. N0 = 0)?"""
import sys
sys.path.insert(0, '.')
from b55_models import classes, key, compression_det, rank_mod
def run(p, nmax):
    data = {n: classes(p, n) for n in range(1, nmax+1)}
    cid = {}; info = {}; eqs = set()
    def cls(n, X):
        allm, idx, find = data[n]
        return cid.setdefault((n, find(idx[key(X)])), len(cid))
    for n in range(1, nmax+1):
        allm, idx, find = data[n]
        for X in allm:
            c = cls(n, X); N0, N1 = X
            g, tr = compression_det(N0, N1, p)
            info.setdefault(c, (g, tr, all(x == 0 for r in N0 for x in r)))
            for k in range(1, n):
                if all(N0[i][j] == 0 and N1[i][j] == 0 for i in range(k, n) for j in range(k)):
                    A = ([r[:k] for r in N0[:k]], [r[:k] for r in N1[:k]])
                    B = ([r[k:] for r in N0[k:]], [r[k:] for r in N1[k:]])
                    eqs.add((c, cls(k, A), cls(n-k, B)))
    nc = len(cid); P = 1000003
    rows = []
    for (c, a, b) in eqs:
        r = [0]*nc; r[c] += 1; r[a] -= 1; r[b] -= 1; rows.append([x % P for x in r] + [0])
    S = [c for c in range(nc) if info[c][1] or info[c][2]]
    aug = rows + [[1 if j == c else 0 for j in range(nc)] + [info[c][0] % P] for c in S]
    print(f"p={p} rank<={nmax}: f = g jointly on transversal + (N0 = 0): {rank_mod([r[:-1] for r in aug], P) == rank_mod(aug, P)}  (|S|={len(S)} of {nc})")
for (p, nmax) in [(2, 2), (3, 2), (2, 3)]:
    run(p, nmax)
