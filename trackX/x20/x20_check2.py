import itertools
from x20_models import *
R = tangent_sheets(9)
one = R.const(); X = R.X(); t = R.t()
y = ({}, {(0,2):1}); f = ({(0,2):1}, {})      # f = (t^2, 0) = t^2 - y
sk = [t, y]
J = [t, f]; U = [one]; L = R.imul(U, J)
cands = [None, f, y, R.emul(t,t), R.emul(X,t), ({(0,2):1},{(0,2):-1}), ({(0,2):1},{(0,2):2}), R.emul(t,f), R.emul(t,y), R.emul(X,f),
         ({(0,3):1},{(0,3):-1}), ({(1,1):1},{(0,2):1}), ({(0,2):1},{(1,1):1})]
for v in cands:
    if v is not None and not all(True for _ in [0]): pass
    V = R.imul(J, J) + ([v] if v is not None else [])
    try:
        res = analyse(R, J, L, U, V, sk)
    except AssertionError as e:
        res = f"skip {e}"
    print(v, res)
