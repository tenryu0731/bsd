"""A-46 (A492): w-projection of the compression locus of M = T_Y(A) + y (Hg)^T (X only, r = 5):
w ⊥ y and the 10 x 5 matrix N(w) (v -> iota_v (Y^T w)) drops rank.  Lex Groebner basis of the
5 x 5 minors on y^perp, univariate eliminant, rational points.
Prediction (T5b, 06:00Z): 5 points over Q-bar; for random seeds no rational point.  70%."""
import itertools, random, sys
import sympy as sp
sys.path.insert(0, '.')
from ty_family import build, eqs_of

def run(seed):
    d = build(5, seed, True)
    r = 5
    eqs, w, v = eqs_of(d)
    # A-part equations only (coefficients of a_ij)
    aeqs = [e for e in eqs]  # all; we restrict w ⊥ y below and H-equations become (w.y)*(...) = 0
    y = d['y']
    # basis of y^perp
    ns = sp.Matrix([list(y)]).nullspace()
    s = sp.symbols('s1:5')
    wsub = {w[k]: sum(s[m] * ns[m][k] for m in range(4)) for k in range(5)}
    rows = []
    for e in eqs:
        e2 = sp.expand(e.subs(wsub))
        if e2 != 0:
            rows.append([sp.expand(sp.diff(e2, vi)) for vi in v])
    B = sp.Matrix(rows)
    mins = set()
    for rr in itertools.combinations(range(B.rows), 5):
        m = sp.expand(B.extract(list(rr), list(range(5))).det())
        if m != 0: mins.add(m)
    mins = list(mins)
    out = []
    for i in range(4):
        sub = {s[k]: 0 for k in range(i)}; sub[s[i]] = 1
        E = [sp.expand(m.subs(sub)) for m in mins]; E = [x for x in E if x != 0]
        vars_ = [s[k] for k in range(i + 1, 4)]
        if not vars_:
            out.append((i, 'point' if not E else 'none')); continue
        G = sp.groebner(E, *vars_, order='lex')
        if len(G.exprs) == 1 and G.exprs[0] == 1:
            out.append((i, 'empty')); continue
        uni = [g for g in G.exprs if g.free_symbols == {vars_[-1]}]
        out.append((i, [sp.factor_list(u) for u in uni], len(G.exprs)))
    print(seed, out, flush=True)

for seed in [1, 2, 3]:
    run(seed)
