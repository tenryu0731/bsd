"""A-53 stage 1 check (log/A.md A560).  Predictions written before the run:
  (A53-a) For regular T = Lambda_2 = k[[X,t]] (Theorem H's conclusion), every model satisfying
          (Irr)(Chasles)(C)(E1)(E2)(Par) at x and (H)(H2) at a generic point y of the SK curve has
          max e(M) = N and N = 1 + ord_t(V|_{X=0})  (0 exceptions, 95%).
  (A53-b) e(M) = (1^r) only when N = 1, i.e. V = T  (95%).
Meaning: V unit is NECESSARY for Sch^Sel (N >= 2 forces a block of length N in min(e_true, N));
it is not sufficient (N = 1 sees only depth 1).  Uses trackX/x21/x21_engine.py (X-21).
Run: python3 a53_check.py  (needs python-flint, sympy)
"""
import itertools, os, sys
for d in ('/mnt/project-files/bsd-research/trackX/x21',
          os.path.join(os.path.dirname(__file__), '..', '..', 'trackX', 'x21')):
    if os.path.exists(os.path.join(d, 'x21_engine.py')):
        sys.path.insert(0, d)
        break
from x21_engine import X, t, sp, analyse, admissible_noN, PRIMES

def mono(a, b): return [X**a * t**b]
JS = {
    'T': [mono(0, 0)], '(t)': [mono(0, 1)], '(X)': [mono(1, 0)], 'm': [mono(1, 0), mono(0, 1)],
    '(t,X2)': [mono(0, 1), mono(2, 0)], '(t2,X)': [mono(0, 2), mono(1, 0)],
    'm2': [mono(2, 0), mono(1, 1), mono(0, 2)], '(t2,X2)': [mono(2, 0), mono(0, 2)],
    'm3': [mono(3 - i, i) for i in range(4)],
}
VS = {
    'T': [mono(0, 0)], '(t)': [mono(0, 1)], '(t2,X)': [mono(0, 2), mono(1, 0)],
    '(t,X)': [mono(0, 1), mono(1, 0)], '(t3,X)': [mono(0, 3), mono(1, 0)],
    '(t2,tX,X2)': [mono(0, 2), mono(1, 1), mono(2, 0)], '(t4,X)': [mono(0, 4), mono(1, 0)],
    '(t2)': [mono(0, 2)],
}
US = {'t': t, 't+X': t + X, 't+X2': t + X**2, 't+tX': t + t * X}

def ordV(Vg):
    o = []
    for g in Vg:
        p = sp.Poly(sp.expand(g[0].subs(X, 0)), t)
        if not p.is_zero:
            o.append(min(m[0] for m in p.monoms()))
    return min(o) if o else None

rows, bad = [], 0
for (jn, J), (vn, V), (un, u) in itertools.product(JS.items(), VS.items(), US.items()):
    L = [[sp.expand(u * j[0])] for j in J]
    res = {}
    for D in (10, 12):
        res[D] = analyse(1, [[1]], J, L, [[u]], V, D=D, X0=0)
    ox = res[12]
    if (res[10]['N'], res[10]['e']) != (ox['N'], ox['e']):
        continue  # not stable in truncation (N too large)
    if not admissible_noN(ox):
        continue
    oy = analyse(1, [[1]], J, L, [[u]], V, D=10, X0=3)
    if not (oy['r'] == 1 and oy['e'] == (1,)):
        continue  # (H)(H2) at the generic point y
    ox2 = analyse(1, [[1]], J, L, [[u]], V, D=12, X0=0, p=PRIMES[1])
    assert (ox2['N'], ox2['e']) == (ox['N'], ox['e'])
    o = ordV(V)
    predN = 1 + o if o is not None else None
    okA = (max(ox['e']) == ox['N']) and (predN == ox['N'])
    okB = (ox['e'] != tuple([1] * ox['r'])) or (ox['N'] == 1 and vn == 'T')
    bad += (not okA) + (not okB)
    rows.append((jn, vn, un, ox['r'], ox['e'], ox['N'], ox['lenM'], ox['N_ok'], okA, okB))
    print(jn, vn, un, 'r=%d e=%s N=%d lenM=%d (N)=%s' % (ox['r'], ox['e'], ox['N'], ox['lenM'], ox['N_ok']),
          'A' if okA else 'A-FAIL', 'B' if okB else 'B-FAIL', flush=True)
print('admissible models with (H)(H2):', len(rows), ' exceptions:', bad)
print('r distribution:', sorted(set(r[3] for r in rows)))
print('(N) holds only with r <= 1:', all(r[3] <= 1 for r in rows if r[7]))
print('e = (1^r) cases:', [(r[0], r[1], r[2], r[3], r[5]) for r in rows if r[4] == tuple([1] * r[3])])
