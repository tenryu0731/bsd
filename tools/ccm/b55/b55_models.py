#!/usr/bin/env python3
"""B-55 stage 1 (B660): flat deformations over A = F[eps]/eps^m of a nilpotent N_0.
E1: e := ord_eps det(N_0 + eps N_1) >= g = dim ker N_0, with equality iff the
    compression L N_1 K (K: ker N_0, L: left kernel of N_0) is invertible;
    and e = length_A(coker N_A) for A = F[eps]/eps^(n+1) when e <= n.
E2: Q-valued additive functions on A-flat A[T]-modules (A = F[eps]/eps^2, T nilpotent),
    exact sequences = block upper triangular matrices. Predicted: only the rank.
E3: collisions of P(T,eps) = det(T - N_0 - eps N_1) between different g.
"""
import itertools, random, sys
from collections import defaultdict

# ---------- polynomials in eps over GF(p): lists of coefficients ----------
def padd(a, b, p):
    n = max(len(a), len(b)); r = [0]*n
    for i, x in enumerate(a): r[i] = (r[i]+x) % p
    for i, x in enumerate(b): r[i] = (r[i]+x) % p
    return r
def pmul(a, b, p):
    if not a or not b: return []
    r = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i+j] = (r[i+j] + x*y) % p
    return r
def pneg(a, p): return [(-x) % p for x in a]
def ordp(a):
    for i, x in enumerate(a):
        if x: return i
    return None  # identically zero

def det_poly(M, p):
    n = len(M)
    if n == 1: return M[0][0]
    tot = []
    for j in range(n):
        if not any(M[0][j]): continue
        minor = [row[:j]+row[j+1:] for row in M[1:]]
        t = pmul(M[0][j], det_poly(minor, p), p)
        tot = padd(tot, t if j % 2 == 0 else pneg(t, p), p)
    return tot

# ---------- linear algebra over GF(p) ----------
def rank_mod(M, p):
    M = [r[:] for r in M]; rk = 0; rows = len(M); cols = len(M[0]) if M else 0
    for c in range(cols):
        piv = None
        for r in range(rk, rows):
            if M[r][c] % p: piv = r; break
        if piv is None: continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = pow(M[rk][c], p-2, p)
        M[rk] = [(x*inv) % p for x in M[rk]]
        for r in range(rows):
            if r != rk and M[r][c] % p:
                f = M[r][c]; M[r] = [(x - f*y) % p for x, y in zip(M[r], M[rk])]
        rk += 1
    return rk
def nullspace(M, p, ncols):
    # right kernel basis of M (rows x ncols)
    A = [r[:] for r in M]; pivcols = []; rk = 0
    for c in range(ncols):
        piv = None
        for r in range(rk, len(A)):
            if A[r][c] % p: piv = r; break
        if piv is None: continue
        A[rk], A[piv] = A[piv], A[rk]
        inv = pow(A[rk][c], p-2, p); A[rk] = [(x*inv) % p for x in A[rk]]
        for r in range(len(A)):
            if r != rk and A[r][c] % p:
                f = A[r][c]; A[r] = [(x - f*y) % p for x, y in zip(A[r], A[rk])]
        pivcols.append(c); rk += 1
    free = [c for c in range(ncols) if c not in pivcols]
    basis = []
    for fc in free:
        v = [0]*ncols; v[fc] = 1
        for i, pc in enumerate(pivcols):
            v[pc] = (-A[i][fc]) % p
        basis.append(v)
    return basis
def transpose(M): return [list(r) for r in zip(*M)]
def matmul(A, B, p):
    return [[sum(A[i][k]*B[k][j] for k in range(len(B))) % p for j in range(len(B[0]))] for i in range(len(A))]

def jordan(parts):
    n = sum(parts); N = [[0]*n for _ in range(n)]; s = 0
    for k in parts:
        for i in range(k-1): N[s+i][s+i+1] = 1
        s += k
    return N
def partitions(n, m=None):
    if m is None: m = n
    if n == 0: yield (); return
    for k in range(min(n, m), 0, -1):
        for r in partitions(n-k, k): yield (k,)+r

def compression_det(N0, N1, p):
    n = len(N0)
    K = nullspace(N0, p, n)             # columns of ker N0 (as row vectors)
    L = nullspace(transpose(N0), p, n)  # left kernel rows
    g = len(K)
    C = matmul(matmul(L, N1, p), transpose(K), p)  # g x g
    return g, rank_mod(C, p) == g

def lengthA_coker(N0, N1, p, m):
    # A = F[eps]/eps^m, A^n as F-space of dim n*m, basis e_i eps^a ; map v -> (N0 + eps N1) v
    n = len(N0); D = n*m
    M = [[0]*D for _ in range(D)]
    for a in range(m):
        for j in range(n):
            col = a*n + j
            for i in range(n):
                M[a*n+i][col] = (M[a*n+i][col] + N0[i][j]) % p
                if a+1 < m: M[(a+1)*n+i][col] = (M[(a+1)*n+i][col] + N1[i][j]) % p
    return D - rank_mod(M, p)

def E1(p, n, sample=None, check_len=False, seed=1):
    rng = random.Random(seed); bad = 0; tot = 0; stats = defaultdict(int)
    for lam in partitions(n):
        N0 = jordan(lam)
        if sample is None:
            it = itertools.product(range(p), repeat=n*n)
        else:
            it = (tuple(rng.randrange(p) for _ in range(n*n)) for _ in range(sample))
        for flat in it:
            N1 = [list(flat[i*n:(i+1)*n]) for i in range(n)]
            M = [[[N0[i][j] % p, N1[i][j] % p] for j in range(n)] for i in range(n)]
            e = ordp(det_poly(M, p))
            g, trans = compression_det(N0, N1, p)
            tot += 1
            ok = (e is None or e >= g) and ((e == g) == trans)
            if check_len and e is not None and e <= n:
                ok = ok and lengthA_coker(N0, N1, p, n+1) == e
            if not ok: bad += 1
            stats[(lam, 'T' if trans else 'N', e)] += 1
    return tot, bad, stats

# ---------- E2: additive functions, A = F[eps]/eps^2 ----------
def amul(X, Y, p):  # X=(X0,X1) n x n over A
    X0, X1 = X; Y0, Y1 = Y
    Z0 = matmul(X0, Y0, p)
    Z1 = [[(a+b) % p for a, b in zip(r1, r2)] for r1, r2 in zip(matmul(X0, Y1, p), matmul(X1, Y0, p))]
    return (Z0, Z1)
def inv_mod_mat(M, p):
    n = len(M); A = [r[:] + [1 if i == j else 0 for j in range(n)] for i, r in enumerate(M)]
    for c in range(n):
        piv = next(r for r in range(c, n) if A[r][c] % p)
        A[c], A[piv] = A[piv], A[c]
        inv = pow(A[c][c], p-2, p); A[c] = [(x*inv) % p for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] % p:
                f = A[r][c]; A[r] = [(x - f*y) % p for x, y in zip(A[r], A[c])]
    return [r[n:] for r in A]
def ainv(G, p):
    G0, G1 = G; I0 = inv_mod_mat(G0, p)
    J1 = matmul(matmul(I0, G1, p), I0, p)
    return (I0, [[(-x) % p for x in r] for r in J1])
def key(X): return (tuple(map(tuple, X[0])), tuple(map(tuple, X[1])))

def classes(p, n):
    """union-find over all (N0 nilpotent, N1) n x n, conj by generators of GL_n(A)."""
    nil = []
    for flat in itertools.product(range(p), repeat=n*n):
        N0 = [list(flat[i*n:(i+1)*n]) for i in range(n)]
        P = N0
        for _ in range(n-1): P = matmul(P, N0, p)
        if all(x == 0 for r in P for x in r): nil.append(N0)
    allm = []
    for N0 in nil:
        for flat in itertools.product(range(p), repeat=n*n):
            allm.append((N0, [list(flat[i*n:(i+1)*n]) for i in range(n)]))
    idx = {key(X): i for i, X in enumerate(allm)}
    parent = list(range(len(allm)))
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]; x = parent[x]
        return x
    gens = []
    I = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    Z = [[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j:
                E = [r[:] for r in I]; E[i][j] = 1; gens.append((E, Z))
            E1m = [[0]*n for _ in range(n)]; E1m[i][j] = 1; gens.append((I, E1m))
        if p > 2:
            D = [r[:] for r in I]; D[i][i] = 2 if p == 3 else 2; gens.append((D, Z))
    gens = [(G, ainv(G, p)) for G in gens]
    for a, X in enumerate(allm):
        for G, Gi in gens:
            Y = amul(amul(G, X, p), Gi, p)
            b = idx[key(Y)]
            ra, rb = find(a), find(b)
            if ra != rb: parent[ra] = rb
    return allm, idx, find

def E2(p, nmax):
    data = {}
    for n in range(1, nmax+1):
        data[n] = classes(p, n)
    cid = {}
    def cls(n, X):
        allm, idx, find = data[n]
        r = find(idx[key(X)])
        return cid.setdefault((n, r), len(cid))
    for n in range(1, nmax+1):
        allm, idx, find = data[n]
        for X in allm: cls(n, X)
    eqs = set()
    for n in range(2, nmax+1):
        allm, idx, find = data[n]
        for X in allm:
            N0, N1 = X
            for k in range(1, n):
                # block upper triangular with blocks k, n-k ?
                if all(N0[i][j] == 0 and N1[i][j] == 0 for i in range(k, n) for j in range(k)):
                    A = ([r[:k] for r in N0[:k]], [r[:k] for r in N1[:k]])
                    B = ([r[k:] for r in N0[k:]], [r[k:] for r in N1[k:]])
                    eqs.add((cls(n, X), cls(k, A), cls(n-k, B)))
    nc = len(cid)
    rows = []
    for (c, a, b) in eqs:
        r = [0]*nc; r[c] += 1; r[a] -= 1; r[b] -= 1; rows.append(r)
    P = 1000003
    rk = rank_mod([[x % P for x in r] for r in rows], P) if rows else 0
    return nc, len(eqs), nc - rk

# ---------- E3: collisions ----------
def E3(p, n):
    byP = defaultdict(lambda: defaultdict(int))
    for lam in partitions(n):
        N0 = jordan(lam)
        for flat in itertools.product(range(p), repeat=n*n):
            N1 = [list(flat[i*n:(i+1)*n]) for i in range(n)]
            # P(T,eps) = det(T - N0 - eps N1): bivariate; encode via det over F[eps][T]
            # compute with T as extra variable: evaluate coefficients by det of poly matrices in (T,eps)
            Pkey = charpoly2(N0, N1, p)
            g, trans = compression_det(N0, N1, p)
            byP[Pkey][(len(lam), trans)] += 1
    amb = 0; nontrans_amb = 0; nontrans_tot = 0
    for Pk, d in byP.items():
        gs = {g for (g, t) in d}
        if len(gs) > 1: amb += 1
        for (g, t), c in d.items():
            if not t:
                nontrans_tot += c
                if any(tt and gg != g for (gg, tt) in d): nontrans_amb += c
    return len(byP), amb, nontrans_tot, nontrans_amb

def charpoly2(N0, N1, p):
    # bivariate polys as dict {(i,j): c} for T^i eps^j
    n = len(N0)
    def bmul(a, b):
        r = defaultdict(int)
        for (i, j), x in a.items():
            for (k, l), y in b.items():
                r[(i+k, j+l)] = (r[(i+k, j+l)] + x*y) % p
        return {k: v for k, v in r.items() if v}
    def badd(a, b, s=1):
        r = dict(a)
        for k, v in b.items(): r[k] = (r.get(k, 0) + s*v) % p
        return {k: v for k, v in r.items() if v}
    M = [[None]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            e = {}
            if i == j: e[(1, 0)] = 1
            if N0[i][j]: e[(0, 0)] = (-N0[i][j]) % p
            if N1[i][j]: e[(0, 1)] = (-N1[i][j]) % p
            M[i][j] = {k: v for k, v in e.items() if v}
    def det(M):
        if len(M) == 1: return M[0][0]
        tot = {}
        for j in range(len(M)):
            if not M[0][j]: continue
            minor = [row[:j]+row[j+1:] for row in M[1:]]
            tot = badd(tot, bmul(M[0][j], det(minor)), 1 if j % 2 == 0 else -1)
        return tot
    return tuple(sorted(det(M).items()))

if __name__ == '__main__':
    print("E1: e = ord_eps det(N0+eps N1) >= g, (e == g) <=> compression invertible [, e = length_A coker]")
    for (p, n, samp, cl) in [(2,2,None,True),(2,3,None,True),(3,2,None,True),(3,3,None,True),(2,4,None,False),(5,3,200000,False),(2,5,100000,False),(3,4,100000,False)]:
        tot, bad, st = E1(p, n, samp, cl)
        tr = sum(c for (l,t,e),c in st.items() if t=='T'); 
        print(f"  p={p} n={n} {'sample '+str(samp) if samp else 'all'} lenA-check={cl}: cases={tot} failures={bad} transversal={tr}")
        sys.stdout.flush()
    print("E1 detail p=3 n=3 (type, T/N, e): count")
    _, _, st = E1(3, 3)
    for k in sorted(st, key=lambda x: (x[0], x[1], -1 if x[2] is None else x[2])): print("   ", k, st[k])
    print("E2: Q-valued additive functions on A-flat modules, A=F[eps]/eps^2")
    for (p, nmax) in [(2,2),(3,2),(2,3)]:
        nc, ne, dim = E2(p, nmax)
        print(f"  p={p} rank<= {nmax}: classes={nc} relations={ne} dim(additive)={dim}")
        sys.stdout.flush()
    print("E3: P(T,eps) collisions across g (linear deformations, all N1)")
    for (p, n) in [(2,2),(3,2),(2,3),(3,3)]:
        nP, amb, ntt, nta = E3(p, n)
        print(f"  p={p} n={n}: distinct P={nP}, P shared by different g={amb}, non-transversal={ntt}, of which P also from a transversal deformation with other g={nta}")
        sys.stdout.flush()
