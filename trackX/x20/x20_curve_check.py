from x20_curve import *
for D in (10, 14):
    C = Curve(2, 1, D)
    e1 = C.elt([[0,1],[0]]); e2 = C.elt([[0],[0,1]]); d = C.elt([[0,1],[0,-1]])
    J = [e1, e2]; U = [C.one()]; L = C.imul(U, J); V = C.imul(J, J) + [d]
    print(D, "fiber product Sch^Sel r=2:", analyse(C, J, L, U, V))
    C1 = Curve(1, 1, D); T = C1.one(); t = C1.t(); t3 = C1.elt([[0,0,0,1]])
    print(D, "regular r=1 e=(3):", analyse(C1, [T], [t3], [t3], [T]))
