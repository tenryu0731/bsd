"""X-20: plane-curve slices (s lines y = slope_k t), contact-order dictionary and r = 3."""
import itertools
from x20_curve import *
D = 16
for slopes in ([0, 1], [0, 1, -1], [0, 1, -1, 2]):
    C = PlaneCurve(slopes, D)
    s = len(slopes)
    m = C.m()
    for Jname, J in (("m", m), ("m^2", C.imul(m, m)), ("m^3", C.imul(C.imul(m, m), m))):
        for c in itertools.combinations_with_replacement(range(1, 6), s):
            u = C.elt([[0] * ck + [1] for ck in c])
            if not C.in_S(u): continue
            U = [u]; V = [C.one()]; L = C.imul(U, J)
            res = analyse(C, J, L, U, V)
            if res is None: continue
            if admissible(res):
                print(f"slopes={slopes} J={Jname} contact={c}: e={res['e']} r={res['r']} N={res['N']} "
                      f"Ext={res['Ext(1,rho)']},{res['Ext(rho,1)']},{res['Ext(chi,1)']},{res['Ext(1,chi)']} ADMISSIBLE "
                      f"{'Sch^Sel' if max(res['e']) == 1 else 'degenerate'}")
