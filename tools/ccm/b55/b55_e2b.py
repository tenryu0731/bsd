#!/usr/bin/env python3
"""B-55 E2b: structure of Q-valued additive functions on A-flat modules (A=F[eps]/eps^2).
(a) number of irreducible classes (no T-stable free summand of smaller rank) vs dim(additive);
(b) restricted to trivial deformations (N1 ~ 0), every additive f is c*rank;
(c) is there an additive f with f = g on all transversal classes? (g = dim ker N0)"""
import sys
sys.path.insert(0, '.')
from b55_models import classes, key, compression_det, rank_mod

def solve(p, nmax):
    data = {n: classes(p, n) for n in range(1, nmax+1)}
    cid = {}; info = {}
    def cls(n, X):
        allm, idx, find = data[n]
        r = find(idx[key(X)])
        c = cid.setdefault((n, r), len(cid))
        return c
    reducible = set()
    eqs = set()
    for n in range(1, nmax+1):
        allm, idx, find = data[n]
        for X in allm:
            c = cls(n, X)
            N0, N1 = X
            g, tr = compression_det(N0, N1, p)
            triv = all(x == 0 for r in N1 for x in r)
            d = info.setdefault(c, {'n': n, 'g': set(), 'tr': set(), 'triv': False})
            d['g'].add(g); d['tr'].add(tr); d['triv'] |= triv
            for k in range(1, n):
                if all(N0[i][j] == 0 and N1[i][j] == 0 for i in range(k, n) for j in range(k)):
                    A = ([r[:k] for r in N0[:k]], [r[:k] for r in N1[:k]])
                    B = ([r[k:] for r in N0[k:]], [r[k:] for r in N1[k:]])
                    eqs.add((c, cls(k, A), cls(n-k, B))); reducible.add(c)
    nc = len(cid)
    irr = [c for c in range(nc) if c not in reducible]
    assert all(len(info[c]['g']) == 1 and len(info[c]['tr']) == 1 for c in info), "g/transversality not class invariant"
    P = 1000003
    rows = []
    for (c, a, b) in eqs:
        r = [0]*nc; r[c] += 1; r[a] -= 1; r[b] = (r[b] - 1); rows.append([x % P for x in r])
    rk = rank_mod(rows, P)
    dim = nc - rk
    # (b): add constraints f(c) = n * f(rank-1 zero class) for trivial classes -> check implied:
    # dimension of additive functions vanishing on the zero rank-1 class: if all those vanish on trivial classes, (b) holds.
    z = cls(1, ([[0]], [[0]]))
    rows_b = rows + [[1 if j == z else 0 for j in range(nc)]]
    rk_b = rank_mod(rows_b, P)
    # check every trivial class t: does the system rows_b force f(t)=0 ? (rank unchanged when adding e_t)
    triv_ok = all(rank_mod(rows_b + [[1 if j == t else 0 for j in range(nc)]], P) == rk_b
                  for t in range(nc) if info[t]['triv'])
    # (c): additive f with f(c) = g(c) for all transversal classes: solve rows f = 0, f(c) = g(c)
    trans = [c for c in range(nc) if True in info[c]['tr']]
    aug = [r + [0] for r in rows] + [[1 if j == c else 0 for j in range(nc)] + [list(info[c]['g'])[0] % P] for c in trans]
    rk_coef = rank_mod([r[:-1] for r in aug], P); rk_aug = rank_mod(aug, P)
    return nc, len(irr), dim, triv_ok, len(trans), rk_coef == rk_aug

for (p, nmax) in [(2, 2), (3, 2), (2, 3)]:
    nc, ni, dim, triv_ok, nt, solv = solve(p, nmax)
    print(f"p={p} rank<={nmax}: classes={nc} irreducible={ni} dim(additive)={dim} "
          f"[trivial deformations: additive = c*rank: {triv_ok}] transversal classes={nt} "
          f"exists additive f = g on all transversal: {solv}")
    sys.stdout.flush()
