"""A-46 (A493): generate the Lean data (M5 entries in A_jk = X_jk - X_kj, j<k; the ten
compression equations e_pq, p<q) from Y5 of r5_example.py."""
import sys
import sympy as sp
sys.path.insert(0, '.')
from mcc_rr import T_Y
from r5_example import Y5

r = 5
a = {(i, j): sp.Symbol(f'a{i}{j}') for i in range(r) for j in range(i + 1, r)}
A = sp.zeros(r, r)
for (i, j), s in a.items():
    A[i, j] = s; A[j, i] = -s
M = T_Y(Y5, A, r).applyfunc(sp.expand)
w = sp.symbols('w0:5'); v = sp.symbols('v0:5')

def lean_lin(e):
    terms = []
    for (i, j), s in a.items():
        c = e.coeff(s)
        if c != 0:
            terms.append((int(c), f'A5 X {i} {j}'))
    if not terms:
        return '0'
    out = ''
    for k, (c, t) in enumerate(terms):
        if k == 0:
            out += (t if c == 1 else f'-{t}' if c == -1 else f'{c} * {t}')
        else:
            out += (f' + {t}' if c == 1 else f' - {t}' if c == -1 else (f' + {c} * {t}' if c > 0 else f' - {-c} * {t}'))
    return out

rows = []
for i in range(r):
    rows.append(', '.join(lean_lin(M[i, j]) for j in range(r)))
print('M5 := !![' + ';\n    '.join(rows) + ']')

form = sp.expand((sp.Matrix(w).T * M * sp.Matrix(v))[0, 0])
def lean_poly(e):
    p = sp.Poly(e, *w, *v)
    out = ''
    for k, (mon, c) in enumerate(p.terms()):
        vars_ = [f'{"w" if t < 5 else "v"} {t % 5}' for t, d in enumerate(mon) for _ in range(d)]
        t = ' * '.join(vars_)
        c = int(c)
        if k == 0:
            out += (t if c == 1 else f'-({t})' if c == -1 else f'{c} * {t}')
        else:
            out += (f' + {t}' if c == 1 else f' - {t}' if c == -1 else (f' + {c} * {t}' if c > 0 else f' - {-c} * {t}'))
    return out
for (i, j), s in a.items():
    print(f'e{i}{j} :=', lean_poly(form.coeff(s)))
