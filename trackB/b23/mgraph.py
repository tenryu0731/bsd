"""B-23: f(s)=det(I - B e^{-sL}) for a metric multigraph, symbolic in edge lengths.
Returns Taylor coefficients c_k (polynomials in the lengths)."""
import sympy as sp
from itertools import combinations

def hashimoto(edges):
    darts = [(i, u, v, 0) for i, (u, v) in enumerate(edges)] + [(i, v, u, 1) for i, (u, v) in enumerate(edges)]
    n = len(darts)
    B = sp.zeros(n, n)
    for p, (i, u, v, d) in enumerate(darts):
        for q, (j, x, y, e) in enumerate(darts):
            if v == x and not (j == i and e != d):
                B[p, q] = 1
    return darts, B

def coeffs(edges, N):
    m = len(edges)
    ell = sp.symbols('l0:%d' % m)
    X = sp.symbols('x0:%d' % m)
    s = sp.Symbol('s')
    darts, B = hashimoto(edges)
    E = sp.diag(*[X[dd[0]] for dd in darts])
    P = sp.expand((sp.eye(len(darts)) - B * E).det(method='berkowitz'))
    sub = {X[i]: sum((-s*ell[i])**k/sp.factorial(k) for k in range(N+1)) for i in range(m)}
    poly = sp.Poly(sp.expand(P.subs(sub)), s)
    return ell, [sp.expand(poly.coeff_monomial(s**k)) for k in range(N+1)]

def nverts(edges):
    return len({v for e in edges for v in e})

def spanning_forest_poly(edges, k, ell):
    """sum over spanning forests with k components of prod_{e not in F} l_e"""
    n = nverts(edges); m = len(edges)
    tot = 0
    for F in combinations(range(m), n - k):
        # check acyclic with n-k edges => k components
        parent = {}
        def find(x):
            while parent.get(x, x) != x:
                x = parent.get(x, x)
            return x
        ok = True
        for i in F:
            u, v = edges[i]
            ru, rv = find(u), find(v)
            if ru == rv:
                ok = False; break
            parent[ru] = rv
        if ok:
            tot += sp.Mul(*[ell[i] for i in range(m) if i not in F])
    return sp.expand(tot)
