"""X-20: linear-algebra engine for graded reduced rings T finite over Lambda_2 = k[X,t]
(local at the origin; all ideals homogeneous, so truncation at ambient degree D is exact
in degrees <= D).  T is given inside an ambient ring P = k[u,v]^s (its normalization or a
cover) by images of X, t and Lambda_2-module generators w_j of T.
Ranks are computed mod two large primes (p1, p2) and must agree.
"""
import itertools
from flint import nmod_mat

PRIMES = (2147483647, 1000000007)

class Ring:
    def __init__(self, name, s, xf, tf, ws, D):
        self.name, self.s, self.D = name, s, D
        self.xf, self.tf = xf, tf          # dict monomial(u,v)->coef, homogeneous
        self.ws = ws                       # list of elements (tuple of s dicts)
        self.monos = [(a, b) for d in range(D + 1) for a in range(d + 1) for b in [d - a]]
        self.idx = {}
        for k in range(s):
            for m in self.monos:
                self.idx[(k, m)] = len(self.idx)
        self.dim = len(self.idx)
        self.degx = sum(next(iter(self.xf)))
        self.degt = sum(next(iter(self.tf)))
        self.lam = [(a, b) for a in range(D + 1) for b in range(D + 1) if a * self.degx + b * self.degt <= D]

    # --- polynomials in u,v (dicts) ---
    def pmul(self, f, g):
        h = {}
        for (a, b), c in f.items():
            for (a2, b2), c2 in g.items():
                if a + a2 + b + b2 <= self.D:
                    k = (a + a2, b + b2); h[k] = h.get(k, 0) + c * c2
        return {k: c for k, c in h.items() if c}
    def ppow(self, f, n):
        r = {(0, 0): 1}
        for _ in range(n): r = self.pmul(r, f)
        return r
    def emul(self, x, y):
        return tuple(self.pmul(x[k], y[k]) for k in range(self.s))
    def lam_elt(self, a, b):
        p = self.pmul(self.ppow(self.xf, a), self.ppow(self.tf, b))
        return tuple(dict(p) for _ in range(self.s))
    def const(self, c=1):
        return tuple({(0, 0): c} for _ in range(self.s))
    def X(self): return self.lam_elt(1, 0)
    def t(self): return self.lam_elt(0, 1)
    # --- ideals as lists of generators; spans as row lists ---
    def vec(self, x):
        v = [0] * self.dim
        for k in range(self.s):
            for m, c in x[k].items():
                if sum(m) <= self.D: v[self.idx[(k, m)]] += c
        return v
    def span_rows(self, gens):
        rows = []
        for g in gens:
            for w in self.ws:
                gw = self.emul(g, w)
                for a, b in self.lam:
                    e = self.emul(self.lam_elt(a, b), gw)
                    if any(e[k] for k in range(self.s)):
                        rows.append(self.vec(e))
        return rows
    def rank(self, rows):
        if not rows: return 0
        rs = []
        for p in PRIMES:
            M = nmod_mat(len(rows), self.dim, [c % p for r in rows for c in r], p)
            rs.append(M.rank())
        assert rs[0] == rs[1], rs
        return rs[0]
    def imul(self, I, J): return [self.emul(a, b) for a in I for b in J]
    def contained(self, I, J):
        sJ = self.span_rows(J); return self.rank(sJ + self.span_rows(I)) == self.rank(sJ)
    def dimquot(self, I, J):
        """dim (I+J)/J  (truncated)"""
        sJ = self.span_rows(J); return self.rank(sJ + self.span_rows(I)) - self.rank(sJ)
    def maxideal(self):
        # m = (X, t, w_j with positive degree)
        gens = [self.X(), self.t()] + [w for w in self.ws if not any((0, 0) in w[k] for k in range(self.s))]
        return gens

def fiber_product(D):
    """T = {(a,b) in Lambda_2^2 : a = b mod t} = k[X,t,y]/(y^2 - t y), y = (0,t). Reduced c.i."""
    one = ({(0, 0): 1}, {(0, 0): 1}); y = ({}, {(0, 1): 1})
    return Ring("fiber product k[X,t,y]/(y(y-t))", 2, {(1, 0): 1}, {(0, 1): 1}, [one, y], D)

def regular(D):
    return Ring("regular k[X,t]", 1, {(1, 0): 1}, {(0, 1): 1}, [({(0, 0): 1},)], D)

def a1_sing(D):
    """T = k[u^2, uv, v^2] (X = u^2, t = v^2, y = uv, y^2 = X t). Normal, reduced, c.i., not regular."""
    return Ring("A1 k[X,t,y]/(y^2 - X t)", 1, {(2, 0): 1}, {(0, 2): 1}, [({(0, 0): 1},), ({(1, 1): 1},)], D)

def triple(D):
    """three sheets glued along t = 0: {(a,b,c): a=b=c mod t}; reduced, not Gorenstein (embedding dim 4)."""
    one = tuple({(0, 0): 1} for _ in range(3))
    y1 = ({}, {(0, 1): 1}, {}); y2 = ({}, {}, {(0, 1): 1})
    return Ring("three sheets glued along t=0", 3, {(1, 0): 1}, {(0, 1): 1}, [one, y1, y2], D)

def tangent_sheets(D, c=2):
    """T = {(a,b) in Lambda_2^2 : a = b mod t^c} = k[X,t,y]/(y(y - t^c)), y = (0, t^c). Reduced c.i."""
    one = ({(0, 0): 1}, {(0, 0): 1}); y = ({}, {(0, c): 1})
    return Ring(f"two sheets glued to order {c}", 2, {(1, 0): 1}, {(0, 1): 1}, [one, y], D)
