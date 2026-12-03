#!/usr/bin/env python3
"""B-56 E2: Q-valued additive functions on A-free T-modules, A = F[x,y]/m^2 (d=2), rank <= 2.
Objects: (N0,N1,N2), N0 nilpotent; iso = conjugation by GL_n(A) = GL_n(F) x (I + xX + yY):
  (N0,N1,N2) ~ (gN0g^-1, gN1g^-1 + [X,N0'], gN2g^-1 + [Y,N0']).
Exact sequences = block upper triangular in some A-basis.
Report: #classes, dim(additive), trivial deformations c*rank?, and whether an additive f equals g on
 S_Q  = {Q != 0} u {N0 = 0},  S_K = {cap ker D_i = 0} u {N0 = 0},  and which classes outside can be added."""
import itertools, sys
sys.path.insert(0, '.')
from b56_models import rank, nullspace, matmul, compression, pencil, pdet, inv

P = 1000003

def mats(n, p):
    for v in itertools.product(range(p), repeat=n*n):
        yield tuple(tuple(v[i*n:(i+1)*n]) for i in range(n))

def tm(M): return tuple(tuple(r) for r in M)

def nilp(N, p):
    n = len(N); X = [list(r) for r in N]
    for _ in range(n-1): X = matmul(X, [list(r) for r in N], p)
    return all(x == 0 for r in X for x in r)

def add(A, B, p): return tm([[(a+b) % p for a, b in zip(r, s)] for r, s in zip(A, B)])

def classes(p, n):
    G = [tm(g) for g in mats(n, p) if rank([list(r) for r in g], p) == n]
    Ginv = {g: tm(inv([list(r) for r in g], p)) for g in G}
    nil = [N for N in mats(n, p) if nilp(N, p)]
    allm = [(N0, N1, N2) for N0 in nil for N1 in mats(n, p) for N2 in mats(n, p)]
    idx = {t: i for i, t in enumerate(allm)}
    parent = list(range(len(allm)))
    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]; i = parent[i]
        return i
    def union(a, b):
        a, b = find(a), find(b)
        if a != b: parent[a] = b
    E = []
    for i in range(n):
        for j in range(n):
            e = [[0]*n for _ in range(n)]; e[i][j] = 1; E.append(e)
    for t in allm:
        N0, N1, N2 = t
        L0 = [list(r) for r in N0]
        for e in E:  # elementary infinitesimal moves
            c = [[(a - b) % p for a, b in zip(r, s)] for r, s in zip(matmul(e, L0, p), matmul(L0, e, p))]
            union(idx[t], idx[(N0, add(N1, c, p), N2)])
            union(idx[t], idx[(N0, N1, add(N2, c, p))])
        for g in G:  # (could restrict to generators; fine for n<=2)
            gi = [list(r) for r in Ginv[g]]; gl = [list(r) for r in g]
            conj = lambda M: tm(matmul(matmul(gl, [list(r) for r in M], p), gi, p))
            union(idx[t], idx[(conj(N0), conj(N1), conj(N2))])
    return allm, idx, find

def solve(p, nmax):
    data = {n: classes(p, n) for n in range(1, nmax+1)}
    cid = {}; info = {}
    def cls(n, t):
        allm, idx, find = data[n]
        return cid.setdefault((n, find(idx[t])), len(cid))
    eqs = set()
    for n in range(1, nmax+1):
        allm, idx, find = data[n]
        for t in allm:
            c = cls(n, t)
            N0, N1, N2 = t
            g, Ds = compression([list(r) for r in N0], [[list(r) for r in N1], [list(r) for r in N2]], p)
            if g:
                Q = pdet(pencil(Ds, 2, p), p, 2)
                kc = len(nullspace([row for D in Ds for row in D], p, g))
            else:
                Q, kc = {(0, 0): 1}, 0
            z0 = all(x == 0 for r in N0 for x in r)
            triv = all(x == 0 for M in (N1, N2) for r in M for x in r)
            d = info.setdefault(c, {'n': n, 'g': set(), 'Q': set(), 'K': set(), 'z0': z0, 'triv': False})
            d['g'].add(g); d['Q'].add(bool(Q)); d['K'].add(kc == 0); d['triv'] |= triv
            for k in range(1, n):
                if all(M[i][j] == 0 for M in t for i in range(k, n) for j in range(k)):
                    a = tuple(tm([r[:k] for r in M[:k]]) for M in t)
                    b = tuple(tm([r[k:] for r in M[k:]]) for M in t)
                    eqs.add((c, cls(k, a), cls(n-k, b)))
    nc = len(cid)
    assert all(len(v['g']) == 1 and len(v['Q']) == 1 and len(v['K']) == 1 for v in info.values()), "not class invariants"
    G_ = {c: next(iter(v['g'])) for c, v in info.items()}
    rows = []
    for (c, a, b) in eqs:
        r = [0]*nc; r[c] += 1; r[a] -= 1; r[b] -= 1; rows.append([x % P for x in r])
    rk = rank(rows, P); dim = nc - rk
    z = cls(1, (((0,),), ((0,),), ((0,),)))
    rows_b = rows + [[1 if j == z else 0 for j in range(nc)]]
    rkb = rank(rows_b, P)
    triv_ok = all(rank(rows_b + [[1 if j == t else 0 for j in range(nc)]], P) == rkb for t in range(nc) if info[t]['triv'])
    def feasible(S):
        aug = [r + [0] for r in rows] + [[1 if j == c else 0 for j in range(nc)] + [G_[c] % P] for c in S]
        return rank([r[:-1] for r in aug], P) == rank(aug, P)
    SQ = [c for c in range(nc) if (True in info[c]['Q']) or info[c]['z0']]
    SK = [c for c in range(nc) if (True in info[c]['K']) or info[c]['z0']]
    outQ = [c for c in range(nc) if c not in SQ]
    addable = [c for c in outQ if feasible(SQ + [c])]
    return dict(classes=nc, dim_additive=dim, trivial_is_c_rank=triv_ok,
                SQ=len(SQ), f_eq_g_on_SQ=feasible(SQ), SK=len(SK), f_eq_g_on_SK=feasible(SK),
                SK_minus_SQ=len([c for c in SK if c not in SQ]),
                outside_SQ=len(outQ), addable_individually=[(info[c]['n'], G_[c], True in info[c]['K']) for c in addable],
                f_eq_g_everywhere=feasible(range(nc)))

for (p, nmax) in [(2, 2), (3, 2)]:
    print(f"A=F_{p}[x,y]/m^2 rank<={nmax}:", solve(p, nmax)); sys.stdout.flush()
