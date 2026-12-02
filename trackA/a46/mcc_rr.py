"""A-46: the square (r x r) form of MCC_G(r) for r = 4, 5.  Exact computation (sympy).
Log A490--.  Review bsd-research/review/A-46-mccg-rr.md.

Model (A-45, walls-map step 26 (k)).  X = S + l c^T with S symmetric, so
    A := X - X^T = l c^T - c l^T   (rank <= 2, image U = span(l, c)).
Coordinates: x_ij (the X entries) and, in the "l-version", l_i.  Brumer_G: these are
Q-linearly independent, so for M with entries Q-linear in them, "w^T M v = 0" means the
linear form vanishes identically (compression).

Constructions (desk, A490/A491).  For Y : Lambda^3 Q^r -> Q^r put T_Y(A) u := Y(u ^ A)
(linear in A).  On V, T_Y(A) kills U.  For skew C^1..C^r put N_C(k) := [k^T C^a]_a, so
N_C(k) k = 0 identically.  Kernel vector kappa = l (l-version) or kappa = A q (X only).
    M = T_Y(A) + N_C(kappa),   M kappa = 0 on V  =>  det M = 0 on V.
Compression: w^T M v == 0  <=>  for every coordinate t, w^T (dM/dt) v = 0 (bilinear system).

Predictions (written before the first run, 05:40Z):
 (Q1) M kappa = 0 on the model, all cases.  100%.
 (Q2) r = 4, l-version, M = T_Y(A) + N_C(l): compression locus over Q-bar is 0-dimensional
      of degree 5 (c_3(Omega_{P^3}(3)) = 5); for random integer data the degree-5
      eliminant is irreducible over Q, so no RATIONAL compression (arithmetic
      counterexample).  75%.
 (Q3) r = 5, l-version: no compression even over Q-bar (the bivector Y^T w would have to be
      decomposable and contain v).  80%.
 (Q4) r = 5, X only, kappa = A q: no compression over Q-bar (10 bilinear equations on
      P^4 x P^4).  65%.
 (Q5) r = 4, X only, kappa = A q: a rational compression exists (desk theorem of A491:
      MCC_G(4) holds for X under "only the forced relation Pf(X - X^T) = 0").  90%.
 (Q6) det M is not identically zero (on the whole coordinate space) in Q2-Q4.  95%
      (forced by Q2-Q4 via DK Thm 2.2 if those hold).
"""
import itertools, random, sys
import sympy as sp

def triples(r):
    return list(itertools.combinations(range(r), 3))

def skew_from(a, r):
    A = sp.zeros(r, r)
    for i in range(r):
        for j in range(i + 1, r):
            A[i, j] = a[(i, j)]; A[j, i] = -a[(i, j)]
    return A

def wedge3(u, A, r):
    """coordinates of u ^ A in Lambda^3 (A skew matrix <-> bivector sum_{j<k} A_jk e_j^e_k)"""
    return [u[i] * A[j, k] - u[j] * A[i, k] + u[k] * A[i, j] for (i, j, k) in triples(r)]

def T_Y(Y, A, r):
    u = sp.symbols(f'u0:{r}')
    vec = sp.Matrix(Y) * sp.Matrix(wedge3(u, A, r))
    return sp.Matrix(r, r, lambda m, i: sp.diff(vec[m], u[i]))

def N_C(Cs, k, r):
    return sp.Matrix(r, r, lambda a, j: sum(k[i] * Cs[a][i, j] for i in range(r)))

def rand_skew(r, rng, lo=-3, hi=3):
    C = sp.zeros(r, r)
    for i in range(r):
        for j in range(i + 1, r):
            x = rng.randint(lo, hi); C[i, j] = x; C[j, i] = -x
    return C

def build(r, version, seed):
    rng = random.Random(seed)
    x = sp.Matrix(r, r, lambda i, j: sp.Symbol(f'x{i+1}{j+1}'))
    l = sp.Matrix(sp.symbols(f'l1:{r+1}'))
    A = x - x.T
    Y = [[rng.randint(-3, 3) for _ in triples(r)] for _ in range(r)]
    Cs = [rand_skew(r, rng) for _ in range(r)]
    q = sp.Matrix([rng.randint(-3, 3) for _ in range(r)])
    if all(t == 0 for t in q): q[0] = 1
    kappa = l if version == 'l' else A * q
    M = T_Y(Y, A, r) + N_C(Cs, kappa, r)
    coords = [x[i, j] for i in range(r) for j in range(r)] + (list(l) if version == 'l' else [])
    return dict(r=r, x=x, l=l, A=A, Y=Y, Cs=Cs, q=q, kappa=kappa, M=M.applyfunc(sp.expand), coords=coords)

def check_kernel(d):
    """M kappa on the model X = S + l c^T"""
    r = d['r']
    c = sp.Matrix(sp.symbols(f'c1:{r+1}'))
    S = sp.Matrix(r, r, lambda i, j: sp.Symbol(f's{min(i,j)+1}{max(i,j)+1}'))
    X = S + d['l'] * c.T
    sub = {d['x'][i, j]: X[i, j] for i in range(r) for j in range(r)}
    Mk = (d['M'] * d['kappa']).subs(sub).applyfunc(sp.expand)
    return all(e == 0 for e in Mk)

def det_nonzero(d, rng):
    sub = {t: rng.randint(-5, 5) for t in d['coords']}
    return d['M'].subs(sub).det() != 0

def bilinear_system(d):
    r = d['r']
    w = sp.symbols(f'w1:{r+1}'); v = sp.symbols(f'v1:{r+1}')
    W = sp.Matrix(w).T; Vv = sp.Matrix(v)
    eqs = []
    for t in d['coords']:
        E = d['M'].applyfunc(lambda e: sp.diff(e, t))
        if any(E):
            e = sp.expand((W * E * Vv)[0, 0])
            if e != 0 and e not in eqs and -e not in eqs:
                eqs.append(e)
    return eqs, w, v

def empty_over_Qbar(eqs, w, v):
    """the bihomogeneous system has no solution with w != 0 and v != 0 over Q-bar:
    Groebner basis = [1] on every chart w_i = 1, v_j = 1"""
    for i in range(len(w)):
        for j in range(len(v)):
            sub = {w[i]: 1, v[j]: 1}
            E = [sp.expand(e.subs(sub)) for e in eqs]
            vars_ = [s for s in w + v if s not in sub]
            G = sp.groebner(E, *vars_, order='grevlex')
            if not (len(G.exprs) == 1 and G.exprs[0] == 1):
                return False, (i, j, G)
    return True, None

if __name__ == '__main__':
    pass
