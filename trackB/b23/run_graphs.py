import sympy as sp
from mgraph import coeffs, spanning_forest_poly, nverts
G = {
 "banana4": [(0,1)]*4,
 "dumbbell": [(0,0),(0,1),(1,1)],
 "K4": [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)],
}
import sys
names = sys.argv[1:] or list(G)
for name in names:
    edges = G[name]
    m = len(edges); n = nverts(edges); b1 = m - n + 1
    ell, cs = coeffs(edges, b1 + 1)
    psi = spanning_forest_poly(edges, 1, ell)
    F2 = spanning_forest_poly(edges, 2, ell)
    e1 = sum(ell)
    print(name, "b1=", b1)
    print("  c_b1 / psi =", sp.simplify(cs[b1] / psi))
    cb = cs[b1 + 1]
    # try to fit cb = alpha*e1*psi + beta*F2 + gamma*prod(ell) ...
    al, be, ga = sp.symbols('al be ga')
    cand = al*sp.expand(e1*psi) + be*F2 + ga*sp.Mul(*ell)
    eqs = sp.Poly(sp.expand(cb - cand), *ell).coeffs()
    sol = sp.solve(eqs, [al, be, ga], dict=True)
    print("  c_{b1+1} fit (al*e1*psi + be*F2 + ga*prod):", sol)
    if not sol:
        q, rem = sp.reduced(cb, [psi], *ell)
        print("  c_{b1+1} mod psi: rem =", sp.factor(rem))
