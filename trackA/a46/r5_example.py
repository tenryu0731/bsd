"""A-46 (A493): the explicit X-only counterexample to the square MCC_G(5) (independent check).
Y (weight 15, found by mod2_search.py + greedy reduction), triples in lexicographic order
(012,013,014,023,024,034,123,124,134,234):
"""
import itertools, random, sys
import sympy as sp
sys.path.insert(0, '.')
from mcc_rr import T_Y

Y5 = [[1, 0, 0, 1, 0, 0, 0, 0, 1, 0], [0, 0, 1, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 1, 0, 1, 0, 0, 0],
      [0, 1, 0, 1, 0, 0, 0, 0, 0, 1], [0, 0, 0, 1, 0, 1, 1, 1, 0, 0]]

def main():
    r = 5
    x = sp.Matrix(r, r, lambda i, j: sp.Symbol(f'x{i}{j}'))
    A = x - x.T
    M = T_Y(Y5, A, r).applyfunc(sp.expand)
    print('M ='); sp.pprint(M)
    # (1) kernel on the model: X = S + l c^T, kappa = A e_0
    l = sp.Matrix(sp.symbols('l0:5')); c = sp.Matrix(sp.symbols('c0:5'))
    S = sp.Matrix(r, r, lambda i, j: sp.Symbol(f's{min(i,j)}{max(i,j)}'))
    sub = {x[i, j]: (S + l * c.T)[i, j] for i in range(r) for j in range(r)}
    kap = (A * sp.Matrix([1, 0, 0, 0, 0])).subs(sub)
    print('(1) M (A e0) = 0 on the model:', all(sp.expand(e) == 0 for e in M.subs(sub) * kap))
    # (2) det M not identically zero
    rng = random.Random(5)
    d = M.subs({x[i, j]: rng.randint(-9, 9) for i in range(r) for j in range(r)}).det()
    print('(2) det M at a random integer point:', d)
    # (3) compression equations: coefficient of x_jk in w^T M v, all (j,k)
    w = sp.symbols('w0:5'); v = sp.symbols('v0:5')
    form = sp.expand((sp.Matrix(w).T * M * sp.Matrix(v))[0, 0])
    eqs = [sp.Poly(form, *[x[i, j] for i in range(r) for j in range(r)]).coeff_monomial(x[i, j])
           for i in range(r) for j in range(r)]
    eqs = [e for e in eqs if e != 0]
    print('(3) #nonzero coefficient equations:', len(eqs))
    # (4) mod 2: all solutions have w = 0 or v = 0 (exhaustive, 1024 pairs)
    bad = []
    for wb in itertools.product((0, 1), repeat=5):
        for vb in itertools.product((0, 1), repeat=5):
            s = {**dict(zip(w, wb)), **dict(zip(v, vb))}
            if all(int(e.subs(s)) % 2 == 0 for e in eqs) and any(wb) and any(vb):
                bad.append((wb, vb))
    print('(4) mod-2 solutions with w, v != 0:', bad)
    # (5) the same over Q-bar?  (is the curve empty over Q-bar?  expected: no, genus-one quintic)
    return M, eqs

if __name__ == '__main__':
    M, eqs = main()
    print('equations:')
    for e in eqs: print('  ', e)
