"""B-23: test whether c_{b1+1} on psi=0 equals kappa * tr(adj(K1) K2') with K1 = Z^T L Z (Gram of H1 with lengths),
K2' = Z^T L^2 Z (second moment), i.e. a resolvent-free 'derived height'."""
import mpmath as mp, random
import sympy as sp
from mgraph import spanning_forest_poly, nverts
from k4num import taylor, G
mp.mp.dps = 50
random.seed(2)
for name, edges in list(G.items()) + [("theta", [(0,1)]*3), ("banana4", [(0,1)]*4)]:
    m = len(edges); n = nverts(edges); b1 = m - n + 1
    Inc = sp.zeros(n, m)
    for e, (u, v) in enumerate(edges):
        Inc[u, e] -= 1; Inc[v, e] += 1
    Z = sp.Matrix.hstack(*Inc.nullspace())
    L = sp.symbols('l0:%d' % m)
    psi = spanning_forest_poly(edges, 1, L)
    for trial in range(3):
        vals = {L[i]: sp.Rational(random.randint(1, 9), random.randint(1, 5)) for i in range(m - 1)}
        vals[L[m-1]] = sp.solve(psi.subs(vals), L[m-1])[0]
        Ld = sp.diag(*[vals[l] for l in L])
        K1 = Z.T*Ld*Z; K2 = Z.T*Ld**2*Z
        der = (K1.adjugate()*K2).trace()
        ell = [mp.mpf(vals[l].p)/vals[l].q for l in L]
        cs = taylor(edges, ell, b1 + 2)
        Zd = sp.Matrix(Z)
        print(name, "detK1=", K1.det(), " ratio c/(tr adj K1 K2) =", mp.nstr(cs[b1+1]/mp.mpf(sp.N(der, 50)), 15), " |Z|-norm det(Z^TZ)=", (Z.T*Z).det())
