"""B-23: numeric check on K4 (b1=3) and K_{3,3} (b1=4): on the locus psi=0, is c_{b1+1} proportional to
F2 (2-forest polynomial) or to prod(l_e)?  mpmath, 50 digits."""
import mpmath as mp, random, itertools
import sympy as sp
from mgraph import hashimoto, spanning_forest_poly, nverts
mp.mp.dps = 50
def taylor(edges, ell, N):
    darts, B = hashimoto(edges)
    Bn = mp.matrix([[int(B[i, j]) for j in range(B.cols)] for i in range(B.rows)])
    n = B.rows
    def f(s):
        M = mp.eye(n) - mp.matrix([[Bn[i, j]*mp.exp(-s*ell[darts[j][0]]) for j in range(n)] for i in range(n)])
        return mp.det(M)
    return mp.taylor(f, 0, N)
G = {"K4": [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)], "K33": [(0,3),(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5)]}
if __name__ == "__main__":
    random.seed(1)
    for name, edges in G.items():
        m = len(edges); n = nverts(edges); b1 = m - n + 1
        L = sp.symbols('l0:%d' % m)
        psi = spanning_forest_poly(edges, 1, L); F2 = spanning_forest_poly(edges, 2, L)
        rows = []
        for trial in range(4):
            vals = {L[i]: sp.Rational(random.randint(1, 9), random.randint(1, 5)) for i in range(m - 1)}
            # solve psi = 0 for last length (psi is linear in each l_e)
            last = sp.solve(psi.subs(vals), L[m-1])[0]
            vals[L[m-1]] = last
            ell = [mp.mpf(sp.Rational(vals[L[i]]).p)/sp.Rational(vals[L[i]]).q for i in range(m)]
            cs = taylor(edges, ell, b1 + 2)
            prod = sp.Mul(*[vals[l] for l in L])
            e1 = sum(vals.values())
            print(name, "b1", b1, "last", last, " c_b1=", mp.nstr(cs[b1], 5), " c_b1+1=", mp.nstr(cs[b1+1], 15),
                  " /F2=", mp.nstr(cs[b1+1]/mp.mpf(sp.N(F2.subs(vals), 50)), 15), " /prod=", mp.nstr(cs[b1+1]/mp.mpf(sp.N(prod, 50)), 15))
