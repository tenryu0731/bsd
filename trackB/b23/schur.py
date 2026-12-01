"""B-23: exact Schur-complement ('derived height') formula for the jump at psi=0:
c_{b1+1} = det(W'^T (I-B) V') * tr(adj K1 * K2),  K1 = W^T L V,  K2 = -1/2 W^T L^2 V - W^T B L V' (W'^T (I-B) V')^{-1} W'^T B L V.
Split K2 into moment part and resolvent part."""
import mpmath as mp, random
import sympy as sp
from mgraph import hashimoto, spanning_forest_poly, nverts
from k4num import taylor, G
mp.mp.dps = 50
random.seed(3)
for name, edges in [("K33", G["K33"]), ("K4", G["K4"])]:
    m = len(edges); n = nverts(edges); b1 = m - n + 1
    darts, B = hashimoto(edges)
    N = B.rows
    I = sp.eye(N)
    V = sp.Matrix.hstack(*(I - B).nullspace())
    W0 = sp.Matrix.hstack(*(I - B).T.nullspace())
    W = W0 * (V.T * W0).inv().T  # W^T V = I
    # complement bases: V' spans range(I-B) (Q-part), W' dual
    Vp = sp.Matrix.hstack(*(I - B).columnspace())
    Wp0 = sp.Matrix.hstack(*W.T.nullspace())  # W'^T V = 0? need W'^T V = 0 : columns orthogonal to V
    Wp0 = sp.Matrix.hstack(*V.T.nullspace())
    Wp = Wp0 * (Vp.T * Wp0).inv().T
    assert (W.T * Vp).is_zero_matrix and (Wp.T * V).is_zero_matrix
    L = sp.symbols('l0:%d' % m)
    psi = spanning_forest_poly(edges, 1, L)
    vals = {L[i]: sp.Rational(random.randint(1, 9), random.randint(1, 5)) for i in range(m - 1)}
    vals[L[m-1]] = sp.solve(psi.subs(vals), L[m-1])[0]
    Ld = sp.diag(*[vals[L[d[0]]] for d in darts])
    K1 = W.T * Ld * V
    Dq = Wp.T * (I - B) * Vp
    mom = -sp.Rational(1, 2) * W.T * B * Ld**2 * V
    res = -(W.T * B * Ld * Vp) * Dq.inv() * (Wp.T * B * Ld * V)
    adj = K1.adjugate()
    pred_m = Dq.det() * (adj * mom).trace(); pred_r = Dq.det() * (adj * res).trace()
    ell = [mp.mpf(vals[l].p) / vals[l].q for l in L]
    cs = taylor(edges, ell, b1 + 2)
    print(name, "det K1 =", K1.det(), " c_{b1+1} =", mp.nstr(cs[b1+1], 15), " Schur pred =", sp.N(pred_m + pred_r, 15),
          " moment part =", sp.N(pred_m, 8), " resolvent part =", sp.N(pred_r, 8))
