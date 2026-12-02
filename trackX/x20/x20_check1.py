from x20_models import *
for D in (8, 10):
    R = fiber_product(D)
    one = R.const(); X = R.X(); t = R.t()
    e1 = ({(0,1):1}, {}); e2 = ({}, {(0,1):1})
    sk = [t, e2]
    J = [e1, e2]; U = [one]; L = R.imul(U, J)
    d = ({(0,1):1}, {(0,1):-1})       # e1 - e2
    V = R.imul(J, J) + [d]
    print(D, "Sch^Sel candidate r=2:", analyse(R, J, L, U, V, sk))
