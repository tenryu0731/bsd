"""A-46 (A493): write experimental/BsdExp/MCCG5.lean from Y5 (r5_example.py), and check the
data in Python first (sum_G identity, mod-2 claim)."""
import itertools, sys
import sympy as sp
sys.path.insert(0, '.')
from mcc_rr import T_Y
from r5_example import Y5

r = 5
pairs = [(i, j) for i in range(r) for j in range(i + 1, r)]
a = {p: sp.Symbol(f'a{p[0]}{p[1]}') for p in pairs}
A = sp.zeros(r, r)
for (i, j), s in a.items():
    A[i, j] = s; A[j, i] = -s
M = T_Y(Y5, A, r).applyfunc(sp.expand)
w = sp.symbols('w0:5'); v = sp.symbols('v0:5')
form = sp.expand((sp.Matrix(w).T * M * sp.Matrix(v))[0, 0])
E = {p: form.coeff(a[p]) for p in pairs}

def sgn_join(terms):
    out = ''
    for k, (c, t) in enumerate(terms):
        if k == 0:
            out += t if c == 1 else (f'-{t}' if c == -1 else f'{c} * {t}')
        else:
            out += f' + {t}' if c == 1 else (f' - {t}' if c == -1 else (f' + {c} * {t}' if c > 0 else f' - {-c} * {t}'))
    return out or '0'

def lean_lin(e):
    return sgn_join([(int(e.coeff(a[p])), f'A5 X {p[0]} {p[1]}') for p in pairs if e.coeff(a[p]) != 0])

def lean_poly(e):
    P = sp.Poly(e, *w, *v)
    terms = []
    for mon, c in P.terms():
        vs = [f'{"w" if t < 5 else "v"} {t % 5}' for t, d in enumerate(mon) for _ in range(d)]
        terms.append((int(c), ' * '.join(vs)))
    s = sgn_join(terms)
    if s.startswith('-'):
        s = '-(' + s[1:].split(' + ')[0].split(' - ')[0] + ')' + s[1 + len(s[1:].split(' + ')[0].split(' - ')[0]):]
    return s

# --- Python checks -----------------------------------------------------------------------
x = sp.Matrix(r, r, lambda i, j: sp.Symbol(f'x{i}{j}'))
Mx = M.subs({a[p]: x[p[0], p[1]] - x[p[1], p[0]] for p in pairs})
lhs = sum(E[p] * (x[p[0], p[1]] - x[p[1], p[0]]) for p in pairs)
rhs = sp.expand((sp.Matrix(w).T * Mx * sp.Matrix(v))[0, 0])
assert sp.expand(lhs - rhs) == 0, 'sum_G identity fails'
bad = []
for wb in itertools.product((0, 1), repeat=5):
    for vb in itertools.product((0, 1), repeat=5):
        s = {**dict(zip(w, wb)), **dict(zip(v, vb))}
        if all(int(E[p].subs(s)) % 2 == 0 for p in pairs) and any(wb) and any(vb):
            bad.append((wb, vb))
assert not bad, bad
l = sp.symbols('l0:5'); c = sp.symbols('c0:5')
Ml = M.subs({a[p]: l[p[0]] * c[p[1]] - l[p[1]] * c[p[0]] for p in pairs})
u = sp.Matrix([l[b] * c[0] - l[0] * c[b] for b in range(r)])
assert all(sp.expand(t) == 0 for t in Ml * u), 'kernel fails'
print('python checks ok')

# --- Lean text ----------------------------------------------------------------------------
rows = ',\n      '.join(', '.join(lean_lin(M[i, j]) for j in range(r)) for i in range(r))
rows = ';\n    '.join(', '.join(lean_lin(M[i, j]) for j in range(r)) for i in range(r))
edefs = '\n\n'.join(
    f'/-- Coefficient of `X {p[0]} {p[1]}` in `wᵀ M5 v`. -/\ndef e{p[0]}{p[1]} (w v : Fin 5 → R) : R :=\n  {lean_poly(E[p])}'
    for p in pairs)
names = [f'e{p[0]}{p[1]}' for p in pairs]
sysdef = ' ∧\n    '.join(f'{n} w v = 0' for n in names)
def Gentry(i, j):
    if i == j: return '0'
    if i < j: return f'e{i}{j} w v'
    return f'-e{j}{i} w v'
Grows = ';\n    '.join(', '.join(Gentry(i, j) for j in range(r)) for i in range(r))
names_s = ', '.join(names)
scaleL = '\n'.join(f'  have h{k} : {n} (fun i => s * w i) v = s * {n} w v := by simp only [{n}]; ring' for k, n in enumerate(names))
scaleR = '\n'.join(f'  have h{k} : {n} w (fun i => s * v i) = s * {n} w v := by simp only [{n}]; ring' for k, n in enumerate(names))
mapL = '\n'.join(f'  have h{k} : {n} (fun i => f (w i)) (fun i => f (v i)) = f ({n} w v) := by\n    simp only [{n}, map_add, map_sub, map_neg, map_mul]' for k, n in enumerate(names))
hs10 = ', '.join(f'h{k}' for k in range(10))
pts = ', '.join(f'hli ({p[0]}, {p[1]})' for p in pairs)
pts2 = ',\n    '.join(f'by simpa [G] using hli ({p[0]}, {p[1]})' for p in pairs)

lean = open('MCCG5.lean.tmpl').read()
for key, val in [('@ROWS@', rows), ('@EDEFS@', edefs), ('@SYS@', sysdef), ('@GROWS@', Grows),
                 ('@NAMES@', names_s), ('@SCALEL@', scaleL), ('@SCALER@', scaleR), ('@MAP@', mapL),
                 ('@H10@', hs10), ('@PTS@', pts), ('@PTS2@', pts2)]:
    lean = lean.replace(key, val)
open('/home/user/bsd/experimental/BsdExp/MCCG5.lean', 'w').write(lean)
print('written')
