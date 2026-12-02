"""X-20: the contact-order dictionary.  S = s smooth sheets crossing transversally at the SK point
(fiber product, c = 1).  Model: J = A_{rho,1} = m, U = A_{1,chi} = (u), u = (t^{c_1},...,t^{c_s}),
V = A_{chi,1} = T, L = U J (E1).  Then I_tot = (u): the reducibility ideal restricted to sheet k is
(t^{c_k}) (contact order c_k of the k-th cuspidal sheet with the SK locus).
Prediction (recorded before running, log/X.md X273): Jordan type e = sorted(c), r = s, N = sum(c)
when (C) holds; (C) holds iff the c_k are pairwise distinct or s = ... (to be seen)."""
import itertools
from x20_curve import *
for s in (2, 3):
    for c in itertools.product(range(1, 6), repeat=s):
        if list(c) != sorted(c): continue
        for D in (14, 18):
            C = Curve(s, 1, D)
            J = C.m(); U = [C.elt([[0] * ck + [1] for ck in c])]; V = [C.one()]; L = C.imul(U, J)
            res = analyse(C, J, L, U, V)
            if D == 14: r14 = res
        assert (res is None) == (r14 is None) and (res is None or all(res[k] == r14[k] for k in res)), (c, res, r14)
        if res is None: print(s, c, "hypothesis fails"); continue
        print(s, c, "e=", res['e'], "N=", res['N'], "lenM=", res['lenM'], "C=", res['C'], "N_ok=", res['N_ok'], "Par=", res['Par'],
              "Ext:", res['Ext(1,rho)'], res['Ext(rho,1)'], res['Ext(chi,1)'], res['Ext(1,chi)'], "admissible=", admissible(res))
