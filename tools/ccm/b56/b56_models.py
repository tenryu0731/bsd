#!/usr/bin/env python3
"""B-56: non-curvilinear Artin coefficients A = F[e_1..e_d]/I (I monomial, I in m^2).
M = A^n, T acts by N_A = N0 + sum e_i N_i + sum_{deg2} mono*N_mono, N0 nilpotent, g = dim ker N0.
D_i = compression of N_i : ker N0 -> coker N0, Q(e) = det(sum e_i D_i).
Checks (per sample):
 C2  det_R has no monomial of degree < g
 C3  degree-g part of det_R = c*Q, c != 0
 C4  ord_A(det_A) >= g and (ord_A(det_A) == g  <=>  Q mod I != 0)
 C5  (I = m^2) length_A coker N_A = d*g + dim(cap ker D_i)
 C6  Fitting staircase: ord_A Fitt_j >= g-j, equality <=> some (g-j)-minor of the pencil survives mod I
 C7  restriction to direction lam (curvilinear F[t]/t^(g+1)): e == g <=> Q(lam) != 0
Stats: Q!=0 but Q vanishes on all F-rational directions; length condition (cap ker = 0) vs Q != 0;
det-class collisions (det up to units) among non-transversal deformations."""
import itertools, random, sys
from collections import defaultdict

# ---------- linear algebra over GF(p) ----------
def rref(M, p):
    M = [r[:] for r in M]; rows = len(M); cols = len(M[0]) if rows else 0
    piv = []; r = 0
    for c in range(cols):
        k = next((i for i in range(r, rows) if M[i][c] % p), None)
        if k is None: continue
        M[r], M[k] = M[k], M[r]
        inv = pow(M[r][c], p-2, p); M[r] = [x*inv % p for x in M[r]]
        for i in range(rows):
            if i != r and M[i][c] % p:
                f = M[i][c]; M[i] = [(a - f*b) % p for a, b in zip(M[i], M[r])]
        piv.append(c); r += 1
        if r == rows: break
    return M[:r], piv

def rank(M, p):
    if not M or not M[0]: return 0
    return len(rref(M, p)[1])

def nullspace(M, p, ncols):
    if not M: return [[1 if i == j else 0 for i in range(ncols)] for j in range(ncols)]
    R, piv = rref(M, p); free = [c for c in range(ncols) if c not in piv]; basis = []
    for f in free:
        v = [0]*ncols; v[f] = 1
        for i, c in enumerate(piv): v[c] = (-R[i][f]) % p
        basis.append(v)
    return basis

def matmul(A, B, p):
    return [[sum(A[i][k]*B[k][j] for k in range(len(B))) % p for j in range(len(B[0]))] for i in range(len(A))]

def T(A): return [list(r) for r in zip(*A)]

# ---------- polynomials in d vars over GF(p): dict exps->coef ----------
def padd(P, Q, p):
    R = dict(P)
    for k, v in Q.items():
        R[k] = (R.get(k, 0) + v) % p
        if R[k] == 0: del R[k]
    return R

def pmul(P, Q, p):
    R = {}
    for a, x in P.items():
        for b, y in Q.items():
            k = tuple(i+j for i, j in zip(a, b)); R[k] = (R.get(k, 0) + x*y) % p
    return {k: v for k, v in R.items() if v}

def perm_sign(s):
    s = list(s); sg = 1
    for i in range(len(s)):
        while s[i] != i:
            j = s[i]; s[i], s[j] = s[j], s[i]; sg = -sg
    return sg

def pdet(M, p, d):
    n = len(M); one = {tuple([0]*d): 1}
    if n == 0: return one
    tot = {}
    for s in itertools.permutations(range(n)):
        t = one
        for i in range(n):
            t = pmul(t, M[i][s[i]], p)
            if not t: break
        if t:
            if perm_sign(s) < 0: t = {k: (-v) % p for k, v in t.items()}
            tot = padd(tot, t, p)
    return tot

def deg(k): return sum(k)

def homog(P, k): return {e: c for e, c in P.items() if deg(e) == k}

# ---------- the ring A = F[e]/I, I monomial ----------
class Ring:
    def __init__(self, name, d, gens, maxdeg):
        self.name, self.d, self.gens = name, d, gens  # gens: list of exponent tuples generating I
        self.basis = [e for e in itertools.product(range(maxdeg+1), repeat=d) if not self.inI(e)]
        self.bidx = {e: i for i, e in enumerate(self.basis)}
        self.top = max(deg(e) for e in self.basis)  # Loewy length - 1
    def inI(self, e): return any(all(a >= b for a, b in zip(e, g)) for g in self.gens)
    def red(self, P): return {e: c for e, c in P.items() if not self.inI(e)}
    def ord(self, P):
        P = self.red(P)
        return min((deg(e) for e in P), default=None)  # None = zero = infinity

def mono(d, i):
    e = [0]*d; e[i] = 1; return tuple(e)

def build(N0, Ns, d, p):
    """Ns: dict exponent-tuple -> matrix; returns matrix of polys"""
    n = len(N0)
    M = [[{} for _ in range(n)] for _ in range(n)]
    z = tuple([0]*d)
    for i in range(n):
        for j in range(n):
            P = {}
            if N0[i][j] % p: P[z] = N0[i][j] % p
            for e, Nm in Ns.items():
                if Nm[i][j] % p: P[e] = (P.get(e, 0) + Nm[i][j]) % p
            M[i][j] = P
    return M

def compression(N0, Ni, p):
    n = len(N0)
    K = nullspace(N0, p, n)              # right kernel, list of vectors
    L = nullspace(T(N0), p, n)           # left kernel (rows annihilating N0 from left)
    g = len(K)
    if g == 0: return 0, []
    Kc = T(K)  # n x g
    return g, [matmul(matmul(L, Nm, p), Kc, p) for Nm in Ni]

def pencil(Ds, d, p):
    g = len(Ds[0])
    return [[{mono(d, k): Ds[k][a][b] % p for k in range(d) if Ds[k][a][b] % p} for b in range(g)] for a in range(g)]

def minors(M, k):
    n = len(M)
    for R in itertools.combinations(range(n), k):
        for C in itertools.combinations(range(n), k):
            yield [[M[r][c] for c in C] for r in R]

def length_coker(A, Mpoly, p):
    n = len(Mpoly); B = A.basis; m = len(B)
    cols = []
    for j in range(n):
        for b in B:
            v = [0]*(n*m)
            for i in range(n):
                prod = A.red(pmul(Mpoly[i][j], {b: 1}, p))
                for e, c in prod.items(): v[i*m + A.bidx[e]] = c
            cols.append(v)
    return n*m - rank(cols, p)

def eval_poly(P, pt, p):
    s = 0
    for e, c in P.items():
        t = c
        for a, x in zip(e, pt): t = t*pow(x, a, p) % p
        s += t
    return s % p

def directions(d, p):
    for v in itertools.product(range(p), repeat=d):
        if any(v) and v[next(i for i in range(d) if v[i])] == 1: yield v

def units_of(A, p):
    z = tuple([0]*A.d); res = []
    others = [e for e in A.basis if e != z]
    for c0 in range(1, p):
        for cs in itertools.product(range(p), repeat=len(others)):
            u = {z: c0}
            for e, c in zip(others, cs):
                if c: u[e] = c
            res.append(u)
    return res

def det_class(A, P, units, p):
    P = A.red(P)
    best = None
    for u in units:
        k = tuple(sorted(A.red(pmul(P, u, p)).items()))
        if best is None or k < best: best = k
    return best

def rand_nilp(n, p, rng):
    while True:
        U = [[rng.randrange(p) if j > i and rng.random() < 0.7 else 0 for j in range(n)] for i in range(n)]
        if rng.random() < 0.15: U = [[0]*n for _ in range(n)]
        while True:
            P = [[rng.randrange(p) for _ in range(n)] for _ in range(n)]
            if rank(P, p) == n: break
        Pinv = inv(P, p)
        return matmul(matmul(P, U, p), Pinv, p)

def inv(P, p):
    n = len(P)
    R, piv = rref([r + [1 if i == j else 0 for j in range(n)] for i, r in enumerate(P)], p)
    return [r[n:] for r in R]

def rand_mat(n, p, rng, dens):
    return [[rng.randrange(1, p) if rng.random() < dens else 0 for _ in range(n)] for _ in range(n)]

def run(A, p, n, samples, seed=1, extra_deg2=True, collisions=True):
    rng = random.Random(seed); d = A.d
    deg2 = [e for e in A.basis if deg(e) == 2] if extra_deg2 else []
    bad = defaultdict(int); st = defaultdict(int)
    units = units_of(A, p) if collisions else None
    cls = defaultdict(set)
    for s in range(samples):
        N0 = rand_nilp(n, p, rng)
        dens = rng.choice([0.0, 0.2, 0.5, 0.9])
        Ns = {mono(d, i): rand_mat(n, p, rng, dens) for i in range(d)}
        for e in deg2: Ns[e] = rand_mat(n, p, rng, 0.5)
        M = build(N0, Ns, d, p)
        g, Ds = compression(N0, [Ns[mono(d, i)] for i in range(d)], p)
        detR = pdet(M, p, d)
        if g == 0:
            st['g0'] += 1; continue
        Pen = pencil(Ds, d, p); Q = pdet(Pen, p, d)
        st[f'g{g}'] += 1
        # C2
        if any(deg(e) < g for e in detR): bad['C2'] += 1
        # C3
        H = homog(detR, g)
        if Q:
            e0 = next(iter(Q)); c = H.get(e0, 0) * pow(Q[e0], p-2, p) % p
            if c == 0 or any((H.get(e, 0) - c*Q.get(e, 0)) % p for e in set(H) | set(Q)): bad['C3'] += 1
        elif H: bad['C3'] += 1
        # C4
        o = A.ord(detR); qs = bool(A.red(Q))
        if o is not None and o < g: bad['C4a'] += 1
        if (o == g) != qs: bad['C4b'] += 1
        trans = (o == g)
        st['trans' if trans else 'nontrans'] += 1
        if Q and not qs: st['Q!=0 but killed by I'] += 1
        # C5
        if all(deg(gg) == 2 for gg in A.gens) and A.top == 1:
            L = length_coker(A, M, p)
            kc = nullspace([row for D in Ds for row in D], p, g)
            if L != d*g + len(kc): bad['C5'] += 1
            if len(kc) == 0 and not Q: st['capker=0 but Q==0 (length weaker)'] += 1
            if len(kc) == 0 and Q: st['capker=0 and Q!=0'] += 1
        # C6 Fitting staircase
        for j in range(g):
            k = n - j
            ords = [A.ord(pdet(m_, p, d)) for m_ in minors(M, k)]
            ords = [x for x in ords if x is not None]
            of = min(ords) if ords else None
            pm = [A.red(pdet(m_, p, d)) for m_ in minors(Pen, g - j)]
            surv = any(pm)
            if of is not None and of < g - j: bad['C6a'] += 1
            if (of == g - j) != surv: bad['C6b'] += 1
        # C7 + rational directions
        allzero = True
        for lam in directions(d, p):
            qv = eval_poly(Q, lam, p)
            if qv: allzero = False
            # curvilinear restriction e_i -> lam_i t
            Mt = [[{} for _ in range(n)] for _ in range(n)]
            for i in range(n):
                for j in range(n):
                    P = {}
                    for e, c in M[i][j].items():
                        coef = c
                        for a, x in zip(e, lam): coef = coef*pow(x, a, p) % p
                        if coef: P[(deg(e),)] = (P.get((deg(e),), 0) + coef) % p
                    Mt[i][j] = {k: v for k, v in P.items() if v}
            dt = pdet(Mt, p, 1)
            et = min((e[0] for e in dt), default=None)
            if (et == g) != bool(qv): bad['C7'] += 1
        if Q and allzero: st['Q!=0 but zero on all F-rational directions'] += 1
        if collisions:
            k = det_class(A, detR, units, p)
            cls[k].add((g, trans, all(x % p == 0 for r in N0 for x in r)))
    out = dict(st); out['bad'] = dict(bad)
    if collisions:
        coll = 0; coll_nt = 0
        for k, v in cls.items():
            gs = {x[0] for x in v}
            if len(gs) > 1:
                coll += 1
                if any((not t) and (not z) for (_, t, z) in v): coll_nt += 1
        out['detclasses'] = len(cls); out['classes with >1 g'] = coll
        out['... containing a nontransversal N0!=0 deformation'] = coll_nt
    return out

if __name__ == '__main__':
    cases = [
        (Ring('F[x,y]/m^2', 2, [(2,0),(1,1),(0,2)], 2), [(2,2,4000),(2,3,4000),(3,2,3000),(3,3,1500),(2,4,600)]),
        (Ring('F[x,y]/m^3', 2, [(3,0),(2,1),(1,2),(0,3)], 3), [(2,2,3000),(2,3,3000),(3,2,2000),(3,3,800),(2,4,300)]),
        (Ring('F[x,y]/(x^2,y^2)', 2, [(2,0),(0,2)], 2), [(2,2,3000),(2,3,3000),(3,2,2000),(3,3,800)]),
        (Ring('F[x,y]/(x^2,xy,y^3)', 2, [(2,0),(1,1),(0,3)], 3), [(2,2,3000),(2,3,2000),(3,2,1500)]),
        (Ring('F[x,y]/m^4', 2, [(4,0),(3,1),(2,2),(1,3),(0,4)], 4), [(2,3,600),(2,4,400),(3,3,300)]),
        (Ring('F[x,y,z]/m^2', 3, [(2,0,0),(0,2,0),(0,0,2),(1,1,0),(1,0,1),(0,1,1)], 2), [(2,2,1500),(2,3,800),(3,2,600)]),
    ]
    for A, runs in cases:
        for (p, n, ns) in runs:
            col = len(A.basis) <= 6 and p == 2 or len(A.basis) <= 4
            r = run(A, p, n, ns, seed=p*100+n, collisions=col)
            print(f"{A.name} p={p} n={n} samples={ns}: {r}"); sys.stdout.flush()
