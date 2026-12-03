#!/usr/bin/env python3
"""B-55 E2c: which non-transversal classes c admit an additive f with f = g on (transversal classes) + {c}?
Also: is there an additive f with f = g on ALL classes (expected: no)."""
import sys
sys.path.insert(0, '.')
from b55_models import classes, key, compression_det, rank_mod
from collections import Counter

def jtype(N0, p):
    n = len(N0); ranks = [n]; M = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for _ in range(n):
        M = [[sum(M[i][k]*N0[k][j] for k in range(n)) % p for j in range(n)] for i in range(n)]
        ranks.append(rank_mod(M, p))
    # number of blocks of size >= k = rank(N^{k-1}) - rank(N^k)
    ge = [ranks[k-1] - ranks[k] for k in range(1, n+1)]
    parts = []
    for k in range(1, n+1):
        nk = ge[k-1] - (ge[k] if k < n else 0)
        parts += [k]*nk
    return tuple(sorted(parts, reverse=True))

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
            triv = all(x == 0 for r in N1 for x in r)
            info.setdefault(c, {'g': g, 'tr': tr, 'lam': jtype(N0, p), 'triv': False})
            info[c]['triv'] |= triv
            for k in range(1, n):
                if all(N0[i][j] == 0 and N1[i][j] == 0 for i in range(k, n) for j in range(k)):
                    A = ([r[:k] for r in N0[:k]], [r[:k] for r in N1[:k]])
                    B = ([r[k:] for r in N0[k:]], [r[k:] for r in N1[k:]])
                    eqs.add((c, cls(k, A), cls(n-k, B)))
    nc = len(cid); P = 1000003
    rows = []
    for (c, a, b) in eqs:
        r = [0]*nc; r[c] += 1; r[a] -= 1; r[b] -= 1; rows.append([x % P for x in r] + [0])
    def solvable(S):
        aug = rows + [[1 if j == c else 0 for j in range(nc)] + [info[c]['g'] % P] for c in S]
        return rank_mod([r[:-1] for r in aug], P) == rank_mod(aug, P)
    T = [c for c in range(nc) if info[c]['tr']]
    print(f"p={p} rank<={nmax}: additive f = g on ALL classes: {solvable(range(nc))}")
    ok = Counter(); bad = Counter()
    for c in range(nc):
        if info[c]['tr']: continue
        tag = (info[c]['lam'], 'trivial' if info[c]['triv'] else 'nontrivial')
        (ok if solvable(T + [c]) else bad)[tag] += 1
    print("  non-transversal classes addable (lam, trivial?): count ->", dict(ok))
    print("  non-transversal classes NOT addable:", dict(bad))
    sys.stdout.flush()

for (p, nmax) in [(2, 2), (3, 2), (2, 3)]:
    run(p, nmax)
