"""X-20: r = 3 in the ordinary triple point S = k[[t,y]]/(y(y-t)(y+t)) (three smooth sheets, plane curve,
reduced c.i.).  J = m^2 (= t^2 * normalization, the conductor), U = (u), V = T, L = U J (E1).
u = (a_1 t^c1, a_2 t^c2, a_3 t^c3) must lie in S (first-order condition b1 + c1 = 2 a1)."""
import itertools
from x20_curve import *
D = 14
C = PlaneCurve([0, 1, -1], D)
m = C.m(); J = C.imul(m, m)
seen = set()
for c in itertools.product(range(1, 5), repeat=3):
    if list(c) != sorted(c): continue
    for a in itertools.product([1, 2, -1, 3], repeat=3):
        u = C.elt([[0] * ck + [ak] for ck, ak in zip(c, a)])
        if not C.in_S(u): continue
        res = analyse(C, J, C.imul([u], J), [u], [C.one()])
        if res is None: continue
        key = (c, res['e'], admissible(res))
        if key in seen: continue
        seen.add(key)
        print(f"contact={c} lead={a}: e={res['e']} r={res['r']} N={res['N']} C={res['C']} N_ok={res['N_ok']} Par={res['Par']} "
              f"Ext={res['Ext(1,rho)']},{res['Ext(rho,1)']},{res['Ext(chi,1)']},{res['Ext(1,chi)']} admissible={admissible(res)}", flush=True)
        break
