# A-51: exact models for the "Sch^Sel-type" condition t*I ⊆ I^2 on reducibility ideals
# T = Q[t,v]/(F(v,t)) localized at (v,t), F monic in v of degree d (d sheets over Λ = Q[t]_(t)),
# I = (v, t^e) with T/I = Λ/t^e cyclic (rigid pieces: T/I is a quotient of Λ, lemma R).
# Necessary condition for Sch^Sel (GMA, I = B·C, t·B ⊆ I·B):  t·I ⊆ I^2.
# Checks: (P) if I is principal (mu(I)=1) and tI ⊆ I^2 then e <= 1;  record e vs d vs mu(I).
import itertools, sympy as sp
from fractions import Fraction

def run(d, N, coeffs):
    # basis monomials v^i t^j, i<d, j<N ; F = v^d + sum a_i(t) v^i
    idx = {(i,j):k for k,(i,j) in enumerate(itertools.product(range(d), range(N)))}
    dim = len(idx)
    def reduce(poly):  # poly: dict (i,j)->coef, arbitrary i
        poly = {k:v for k,v in poly.items() if v != 0 and k[1] < N}
        while True:
            hi = [k for k in poly if k[0] >= d]
            if not hi: return poly
            i,j = max(hi); c = poly.pop((i,j))
            # v^i t^j = v^{i-d} t^j * v^d = - v^{i-d} t^j * sum a_m v^m
            for m,a in enumerate(coeffs):
                for (tj,ac) in a:
                    key = (i-d+m, j+tj)
                    if key[1] < N:
                        poly[key] = poly.get(key,0) - c*ac
            poly = {k:v for k,v in poly.items() if v != 0}
    def mul(p,q):
        r = {}
        for (a,b),x in p.items():
            for (c,e),y in q.items():
                r[(a+c,b+e)] = r.get((a+c,b+e),0) + x*y
        return reduce(r)
    def vec(p):
        w = [0]*dim
        for k,v in p.items(): w[idx[k]] = v
        return w
    basis = [{k:1} for k in idx]
    def echelon(rows):
        piv = {}  # pivot col -> row (Fractions, normalized)
        for r in rows:
            r = [Fraction(x) for x in r]
            for c,pr in piv.items():
                if r[c] != 0:
                    f = r[c]; r = [a - f*b for a,b in zip(r,pr)]
            nz = [i for i,x in enumerate(r) if x != 0]
            if nz:
                c = nz[0]; f = r[c]; r = [x/f for x in r]
                for c2 in list(piv):
                    if piv[c2][c] != 0:
                        g = piv[c2][c]; piv[c2] = [a - g*b for a,b in zip(piv[c2], r)]
                piv[c] = r
        return piv
    class Sp:
        def __init__(self, piv): self.piv = piv
        def rank(self): return len(self.piv)
    def span(gens):
        return Sp(echelon([vec(mul(g,b)) for g in gens for b in basis]))
    def contained(gens_small, gens_big):
        pb = echelon([vec(mul(g,b)) for g in gens_big for b in basis])
        r = len(pb)
        rows = list(pb.values()) + [vec(mul(g,b)) for g in gens_small for b in basis]
        return len(echelon(rows)) == r
    return reduce, mul, span, contained

def analyse(d, e, coeffs, N):
    reduce, mul, span, contained = run(d, N, coeffs)
    v = {(1,0):1}; te = {(0,e):1}; t = {(0,1):1}
    I = [v, te]
    I2 = [mul(a,b) for a in I for b in I]
    tI = [mul(t,a) for a in I]
    sch = contained(tI, I2)
    # mu(I) = dim I / m I
    m = [v, t]
    mI = [mul(a,b) for a in m for b in I]
    mu = span(I).rank() - span(mI).rank()
    return sch, mu

results = []
rng = [-1,1,2]
for d in (2,3):
    for e in (1,2,3):
        N = 2*e*d + 4
        seen = 0
        # a_0 must have t-order >= e (so T/I = Λ/t^e exactly when order of a_0 >= e)
        for k0 in range(e, e+3):
            for c0 in rng:
                for k1 in range(1,4):
                    for c1 in [0]+rng:
                        coeffs = [[(k0,c0)], [(k1,c1)] if c1 else []] + ([[]] if d==3 else [])
                        # reducedness: F squarefree over Q(t)
                        V,Tt = sp.symbols('V Tt')
                        F = V**d + sum(sum(ac*Tt**tj for tj,ac in a)*V**m for m,a in enumerate(coeffs))
                        if sp.discriminant(F, V) == 0: continue
                        sch, mu = analyse(d, e, coeffs, N)
                        results.append((d,e,str(sp.factor(F)),sch,mu))
viol_P = [r for r in results if r[3] and r[4]==1 and r[1]>=2]
print("models:", len(results))
print("Sch-type (tI ⊆ I^2) with e>=2:", sum(1 for r in results if r[3] and r[1]>=2))
print("violations of lemma P (principal & Sch-type & e>=2):", len(viol_P))
print("e>d among Sch-type:", sum(1 for r in results if r[3] and r[1]>r[0]))
from collections import Counter
print("counts (d,e,sch,mu):", sorted(Counter((r[0],r[1],r[3],r[4]) for r in results).items()))
for r in results:
    if r[3] and r[1]>=2: print("  Sch-type e>=2:", r)
