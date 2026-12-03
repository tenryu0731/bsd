"""A-63: the Bockstein element of x_1^...^x_r against a basis y_1..y_{r-1} of ker(ell)
is the generalized cross product w = (H y_1) x ... x (H y_{r-1})  (w_i = (-1)^(i+1) det of the (r-1)x(r-1)
minor of the matrix [H y_k]_k with row i removed).  Claim: w = c * adj(H) ell with c != 0 depending only on
(y_k, ell) (no heights), i.e. the generalized Perrin-Riou element is a multiple of u* = adj(H) ell.
Symbolic check for r = 2, 3, 4 with y_k = ell_r e_k - ell_k e_r.
"""
import sympy as sp
def cross(cols):
    r = len(cols) + 1
    M = sp.Matrix.hstack(*cols)
    return sp.Matrix([(-1) ** i * M.extract([j for j in range(r) if j != i], list(range(r - 1))).det() for i in range(r)])
for r in (2, 3, 4):
    H = sp.zeros(r, r)
    for i in range(r):
        for j in range(i, r):
            H[i, j] = H[j, i] = sp.Symbol(f"h{i}{j}")
    l = sp.Matrix([sp.Symbol(f"l{i}") for i in range(r)])
    ys = [sp.Matrix([l[r-1] if t == k else (-l[k] if t == r - 1 else 0) for t in range(r)]) for k in range(r - 1)]
    assert all(sp.expand((l.T * y)[0]) == 0 for y in ys)
    w = cross([H * y for y in ys])
    u = H.adjugate() * l
    c = sp.factor(sp.expand(cross(ys).dot(l)) / sp.expand(l.dot(l))) if r > 1 else 1
    diff = sp.expand(w - (-1) ** (r - 1) * l[r - 1] ** (r - 2) * u)
    print("r=%d  w == (-1)^(r-1) * l_r^(r-2) * adj(H) l :" % r, all(x == 0 for x in diff))
