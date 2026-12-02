"""X-20: one-dimensional slice models.  T = S[[X]] with S a reduced 1-dim k[[t]]-algebra:
S = {(a_1..a_s) in k[[t]]^s : a_i = a_j mod t^c}  (s sheets through the SK point, glued to order c).
T is reduced, finite flat over Lambda_2 = k[[X,t]] (classical points dense), and all ideals are
extended from S, so T/(X) = S and every quantity of the model (log/X.md X272) is computed in S.
Elements: tuples of coefficient lists (length D+1).  Exact arithmetic over Q (Fractions) via
python-flint fmpq_mat ranks.  Truncation at t^(D+1) in every sheet; lengths are checked to be
stable under D -> D+4.
"""
import itertools, random
from fractions import Fraction
from collections import Counter
from flint import fmpq_mat, fmpq

class Curve:
    def __init__(self, s, c, D):
        self.s, self.c, self.D = s, c, D
        # k-basis of S truncated: constants and t^k*(1..1) for k<c, then t^k e_i for k>=c
        B = []
        for k in range(D + 1):
            if k < c:
                B.append(tuple([[1 if j == k else 0 for j in range(D + 1)]] * s))
            else:
                for i in range(s):
                    B.append(tuple([[1 if (j == k and ii == i) else 0 for j in range(D + 1)] for ii in range(s)]))
        self.basis = B
        self.dim = s * (D + 1)
    def mul(self, x, y):
        D = self.D
        return tuple([sum(x[i][a] * y[i][n - a] for a in range(n + 1)) for n in range(D + 1)] for i in range(self.s))
    def vec(self, x):
        return [v for i in range(self.s) for v in x[i]]
    def span(self, gens):
        return [self.vec(self.mul(g, b)) for g in gens for b in self.basis]
    def rank(self, rows):
        rows = [r for r in rows if any(r)]
        if not rows: return 0
        return fmpq_mat(len(rows), self.dim, [fmpq(int(v.numerator), int(v.denominator)) if isinstance(v, Fraction) else v for r in rows for v in r]).rank()
    def imul(self, I, J): return [self.mul(a, b) for a in I for b in J]
    def contained(self, I, J):
        sJ = self.span(J); return self.rank(sJ + self.span(I)) == self.rank(sJ)
    def dimquot(self, I, J):
        sJ = self.span(J); return self.rank(sJ + self.span(I)) - self.rank(sJ)
    def elt(self, polys):
        """polys: list (per sheet) of coefficient lists; must lie in S"""
        x = tuple([(list(p) + [0] * (self.D + 1))[:self.D + 1] for p in polys])
        for i in range(self.s):
            for k in range(min(self.c, self.D + 1)):
                assert x[i][k] == x[0][k], "not in S"
        return x
    def one(self): return self.elt([[1]] * self.s)
    def t(self): return self.elt([[0, 1]] * self.s)
    def m(self):
        if self.c == 1:
            return [self.elt([[0, 1] if j == i else [0] for j in range(self.s)]) for i in range(self.s)]
        return [self.t()] + [self.elt([[0] * self.c + [1] if j == i else [0] for j in range(self.s)]) for i in range(1, self.s)]
    def zero_on(self, I, i):
        return all(not any(g[i]) for g in I)

def analyse(C, J, L, U, V):
    """returns None if a hypothesis fails, else dict.  (X acts by 0: we are in T/X = S.)"""
    m = C.m(); one = [C.one()]; t = C.t()
    if not (C.contained(C.imul(L, L), U) and C.contained(C.imul(U, J), L) and C.contained(C.imul(L, V), J)
            and C.contained(C.imul(J, J), V) and C.contained(C.imul(L, J), m) and C.contained(C.imul(U, V), m)):
        return None
    I = C.imul(L, J) + C.imul(U, V)
    for P in (C.imul(L, J), C.imul(U, V), J, L, U, V):        # (Irr) on every sheet
        for i in range(C.s):
            if C.zero_on(P, i): return None
    # (SK) in the slice: S/I finite length (I contains t^n e_i for all i) and I in sqrt(tS) = m
    if not C.contained(I, m): return None
    N = C.dimquot(one, I)
    if N > C.D - 2: return None
    tp = C.one(); n = 0
    while not C.contained([tp], I):
        tp = C.mul(tp, t); n += 1
    out = dict(N=N, C=(n == N))
    den = C.imul(L, V) + C.imul(I, J)
    lens = []; tk = J
    while True:
        d = C.dimquot(tk, den); lens.append(d)
        if d == 0: break
        tk = C.imul([t], tk)
    e = []
    for k in range(len(lens) - 1):
        nk = (lens[k] - lens[k + 1]) - ((lens[k + 1] - lens[k + 2]) if k + 2 < len(lens) else 0)
        e += [k + 1] * nk
    out.update(lenM=lens[0], e=tuple(sorted(e)), r=len(e))
    out['Ext(1,rho)'] = C.dimquot(J, C.imul(L, V) + C.imul(m, J))
    out['Ext(rho,1)'] = C.dimquot(L, C.imul(U, J) + C.imul(m, L))
    out['Ext(chi,1)'] = C.dimquot(U, C.imul(L, L) + C.imul(m, U))
    out['Ext(1,chi)'] = C.dimquot(V, C.imul(J, J) + C.imul(m, V))
    out['N_ok'] = (lens[0] == N)
    cnt = Counter(out['e']); out['Par'] = all(cnt[k] % 2 == 0 for k in cnt if k % 2 == 0)
    return out

def admissible(res):
    return (res is not None and res['C'] and res['N_ok'] and res['Par'] and res['Ext(rho,1)'] == 0
            and res['Ext(chi,1)'] <= 1 and res['Ext(1,chi)'] <= 1)

class PlaneCurve(Curve):
    """S = image of k[[t,y]] in k[[t]]^s under y -> slope_k * t (s lines in the plane through 0).
    Reduced, embedding dimension 2 (a plane curve, hence Gorenstein / c.i.)."""
    def __init__(self, slopes, D):
        self.s, self.D, self.c = len(slopes), D, 1
        self.slopes = slopes
        self.dim = self.s * (D + 1)
        B = []
        for i in range(D + 1):
            for j in range(min(self.s, D + 1 - i)):
                # t^i y^j  -> on branch k: slope_k^j t^(i+j)
                B.append(tuple([[(sl ** j if n == i + j else 0) for n in range(D + 1)] for sl in slopes]))
        self.basis = B
    def elt(self, polys):
        x = tuple([(list(p) + [0] * (self.D + 1))[:self.D + 1] for p in polys])
        return x   # membership in S is checked separately by in_S
    def in_S(self, x):
        return self.rank(self.span_k(self.basis) + [self.vec(x)]) == self.rank(self.span_k(self.basis))
    def span_k(self, B): return [self.vec(b) for b in B]
    def t(self): return self.elt([[0, 1]] * self.s)
    def y(self): return self.elt([[0, sl] for sl in self.slopes])
    def m(self): return [self.t(), self.y()]
