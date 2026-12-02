"""X-20: the monomial models of x20_monomial.py with the Galois-side filters
 (E1) Ext_T(rho,1) = 0  <=>  L = U J   (non-central twist V_pE(-1): Bloch-Kato / BK_2 type)
 (E2) dim Ext_T(chi,1) <= 1 and dim Ext_T(1,chi) <= 1  (H^1 of Q_p(-1), Q_p(1) with ordinary condition)
Ext_T(j,i)^* = A_ij / (A_ik A_kj + m A_ij)   (BC Thm 1.5.5).
"""
import itertools, sys
from collections import Counter
from x20_monomial import *

DEG = int(sys.argv[1]) if len(sys.argv) > 1 else 3

def dimq(I, J, bound=30):
    q = quotient_monos(I, J, bound)
    return None if q is None else len(q)

ids = all_ideals(DEG)
stats = Counter(); ex = {}
for J, U in itertools.product(ids, ids):
    L = mul(U, J)                     # (E1)
    if not sub(mul(L, J), MAXI): continue
    for V in ids:
        res = analyse(J, L, U, V)
        if res is None: continue
        # (E2)
        e_chi1 = dimq(U, add(mul(L, L), mul(MAXI, U)))      # Ext(chi,1)^* = A_{1,chi}/(A_{1,rho}A_{rho,chi}+mA)
        e_1chi = dimq(V, add(mul(J, J), mul(MAXI, V)))      # Ext(1,chi)^* = A_{chi,1}/(A_{chi,rho}A_{rho,1}+mA)
        e_rho1 = dimq(L, add(mul(U, J), mul(MAXI, L)))
        assert e_rho1 == 0
        if e_chi1 is None or e_1chi is None or e_chi1 > 1 or e_1chi > 1: continue
        Nok = res["len"] == res["N"]
        if not Nok: continue
        deg = any(x >= 2 for x in res["e"])
        key = (res["r"], "degenerate" if deg else "SchSel")
        stats[key] += 1
        s = f"J={show(J)} U={show(U)} V={show(V)} (L=UJ) e={res['e']} N={res['N']} I={show(res['I'])} Ext(chi,1)={e_chi1} Ext(1,chi)={e_1chi}"
        if key not in ex or len(s) < len(ex[key]): ex[key] = s
for k in sorted(stats):
    print(f"r={k[0]} {k[1]:10s}: {stats[k]:5d}  e.g. {ex[k]}")
