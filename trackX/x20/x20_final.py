"""X-20 final check: the named models of review/X-20-rt-models.md, recomputed at two truncations
(exact arithmetic over Q).  Prediction for each line is written in the comment (log/X.md X273)."""
from x20_curve import *
def run(name, build, pred):
    out = []
    for D in (14, 18):
        C, J, U, V = build(D)
        res = analyse(C, J, C.imul(U, J), U, V)
        out.append(res)
    a, b = out
    stable = a is not None and b is not None and all(a[k] == b[k] for k in a)
    ok = stable and admissible(a) and a['e'] == pred
    print(f"{'OK  ' if ok else 'MISS'} {name}: e={a and a['e']} r={a and a['r']} N={a and a['N']} "
          f"Ext(1,rho),Ext(rho,1),Ext(chi,1),Ext(1,chi)={a and (a['Ext(1,rho)'], a['Ext(rho,1)'], a['Ext(chi,1)'], a['Ext(1,chi)'])} "
          f"(C)={a and a['C']} (N)={a and a['N_ok']} (Par)={a and a['Par']} stable={stable} predicted e={pred}")
    return ok
def reg(a):           # regular slice k[[t]] (T = k[[X,t]]): J = T, U = (t^a), V = T
    def b(D):
        C = Curve(1, 1, D); return C, [C.one()], [C.elt([[0] * a + [1]])], [C.one()]
    return b
def plane(slopes, contact, lead, Jpow):
    def b(D):
        C = PlaneCurve(slopes, D); m = C.m(); J = m
        for _ in range(Jpow - 1): J = C.imul(J, m)
        u = C.elt([[0] * c + [l] for c, l in zip(contact, lead)]); assert C.in_S(u)
        return C, J, [u], [C.one()]
    return b
def node_schsel(D):
    C = Curve(2, 1, D)
    e1 = C.elt([[0, 1], [0]]); e2 = C.elt([[0], [0, 1]]); d = C.elt([[0, 1], [0, -1]])
    J = [e1, e2]; return C, J, [C.one()], C.imul(J, J) + [d]
results = [
    run("R1 regular T, r=1, contact 1 (Sch^Sel)", reg(1), (1,)),
    run("R3 regular T, r=1, contact 3 (degenerate)", reg(3), (3,)),
    run("P11 node, sheets (1,1), lead (1,2) (Sch^Sel)", plane([0, 1], (1, 1), (1, 2), 1), (1, 1)),
    run("P13 node, sheets (1,3) (degenerate)", plane([0, 1], (1, 3), (1, 1), 1), (1, 3)),
    run("P15 node, sheets (1,5) (degenerate)", plane([0, 1], (1, 5), (1, 1), 1), (1, 5)),
    run("Q111 triple point, sheets (1,1,1), lead (1,3,-1) (Sch^Sel)", plane([0, 1, -1], (1, 1, 1), (1, 3, -1), 2), (1, 1, 1)),
    run("Q113 triple point, sheets (1,1,3), lead (1,2,1) (degenerate)", plane([0, 1, -1], (1, 1, 3), (1, 2, 1), 2), (1, 1, 3)),
    run("N2 node, J=(e1,e2), U=T, V=J^2+(e1-e2) (Sch^Sel, hand model)", node_schsel, (1, 1)),
]
print("MISSES", results.count(False))
