"""X-21 search: X-20 axioms at the SK point x, plus (H) r_y = 1 and (H2) e_y = (1) at a generic
point y = (3, 0) of C~.  Prints every model admissible at x, with its (H)/(H2) status."""
import itertools, sys, json
from x21_engine import *

def ring_models():
    # name, s, Lambda_2-generators of T, pool of elements of m_T (for J and V), pool for u
    R = []
    R.append(('Lambda2', 1, [[1]], [[t], [X], [t**2], [X*t], [X**2], [X + t**2]],
              [[t], [t**2], [t**3], [t*(1 + X)], [t + X*t]]))
    for c in (1, 2):
        node = [[1, 1], [t**c, 0]]
        R.append((f'node_c{c}', 2, node,
                  [[t, t], [X, X], [t**c, 0], [0, t**c], [X*t**c, 0], [t**(c+1), 0], [X*t, X*t]],
                  [[t, t], [t, t**2], [t, t**3], [t**2, t**2], [t, t + X*t], [t**c + t**(c+1), t**c]]))
    trip = [[1, 1, 1], [t, 0, 0], [0, t, 0]]
    R.append(('triple_space', 3, trip,
              [[t, t, t], [X, X, X], [t, 0, 0], [0, t, 0], [0, 0, t], [X*t, 0, 0]],
              [[t, t, t], [t, t, t**3], [t, t**3, t**3], [t, t, t**2]]))
    sl = (0, 1, -1)
    plane = [[1, 1, 1], [a*t for a in sl], [(a*t)**2 for a in sl]]
    R.append(('triple_plane', 3, plane,
              [[t, t, t], [X, X, X], [a*t for a in sl], [(a*t)**2 for a in sl], [X*a*t for a in sl]],
              [[t, t, t], [t + (a*t)**2 for a in sl], [t + 2*(a*t)**2 for a in sl]]))
    return R

def prod(f, g): return [sp.expand(a*b) for a, b in zip(f, g)]

D = int(sys.argv[1]) if len(sys.argv) > 1 else 10
out = open(f'x21_search_D{D}.jsonl', 'w')
cnt = Counter()
for name, s, taus, pool, upool in ring_models():
    Js = [list(c) for k in (1, 2, 3) for c in itertools.combinations(pool, k)]
    for J in Js:
        for u in upool:
            L = [prod(u, j) for j in J]
            J2 = [prod(a, b) for a in J for b in J]
            Vs = [('T', [[1]*s])] + [(f'J2+v{i}', J2 + [v]) for i, v in enumerate(pool)] + [('J2', J2)]
            for vname, V in Vs:
                try:
                    o = analyse(s, taus, J, L, [u], V, D=D, X0=0)
                except AssertionError:
                    continue
                cnt['tried'] += 1
                if not admissible(o) and not admissible_noN(o):
                    continue
                if o['r'] < 1:
                    continue
                oy = analyse(s, taus, J, L, [u], V, D=D, X0=3)
                rec = dict(ring=name, J=str(J), u=str(u), V=vname, x=o, y=dict(r=oy['r'], e=oy['e']),
                           adm=admissible(o), admNoN=admissible_noN(o),
                           H=(oy['r'] == 1), H2=(oy['r'] == 1 and oy['e'] == (1,)))
                cnt[(name, rec['adm'], rec['H'], rec['H2'], o['r'], o['e'])] += 1
                out.write(json.dumps(rec, default=str) + '\n'); out.flush()
print(cnt['tried'])
for k, v in sorted(cnt.items(), key=str):
    if k != 'tried': print(k, v)
