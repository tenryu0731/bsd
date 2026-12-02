"""X-21 named models (log/X.md X281).  Predictions written before the final run (from the
theory of X280/X281; the search x21_search.py had already shown the classes, so this run is a
check, not a blind prediction):
  M1 Lambda2, J=T,          u=t, V=T          : r=1 e=(1)     N=1  adm  H  H2
  M2 Lambda2, J=(t),        u=t, V=(t^2,X)    : r=1 e=(3)     N=3  adm  H  H2   (degenerate rank 1)
  M3 Lambda2, J=m^2,        u=t, V=T          : r=3 e=(1,1,1) N=1  (N) fails  H H2 (depth-1 truncation)
  M4 Lambda2, J=m^2,        u=t, V=(X)+J^2    : r=3 e=(5,1,1) N=5  (N) fails  H H2
  P13 node (X-20), J=conductor, u=(t,t^3), V=T : r=2 e=(3,1) N=4  adm, (H) fails (r_y=2)
  Q113 plane triple (X-20), J=conductor        : r=3 e=(3,1,1) N=5 adm, (H) fails (r_y=3)
  N1 node (H only), J=((X,X),(t,0)), u=(t,t^3), V=T: r=2 e=(3,1) N=4 adm, (H) holds, (H2) fails (y: e=(4))
Theorem H (X281): (H)+(H2)+(E1)+(E2)+(SK=C~)+(H') => T regular, m=(u,X); with (C)(N) r<=1.
"""
from x21_engine import *

def prod(f, g): return [sp.expand(a*b) for a, b in zip(f, g)]
m2 = [[t**2], [X*t], [X**2]]
sl = (0, 1, -1)
plane = [[1, 1, 1], [a*t for a in sl], [(a*t)**2 for a in sl]]
y = [a*t for a in sl]
cond3 = [[(a*t)**2 for a in sl], [X*0 + t**2*(1 if a == 0 else 0) for a in sl]]
MODELS = [
    ('M1', 1, [[1]], [[1]], [t], [[1]]),
    ('M2', 1, [[1]], [[t]], [t], [[t**2], [X]]),
    ('M3', 1, [[1]], m2, [t], [[1]]),
    ('M4', 1, [[1]], m2, [t], [[X]] + [prod(a, b) for a in m2 for b in m2]),
    ('P13', 2, [[1, 1], [t, 0]], [[t, 0], [0, t]], [t, t**3], [[1, 1]]),
]
# Q113: plane triple point y(y-t)(y+t)=0, conductor m^2 = (t^2, t*y, y^2) (free over normalization), u = t + y + t*y^2 = (t, 2t+t^3, t^3)
cond = [[t**2]*3, prod([t]*3, y), prod(y, y)]
MODELS.append(('Q113', 3, plane, cond, [t, 2*t + t**3, t**3], [[1, 1, 1]]))

MODELS.append(('N1', 2, [[1, 1], [t, 0]], [[X, X], [t, 0]], [t, t**3], [[1, 1]]))

for D in (10, 13):
    for name, s, taus, J, u, V in MODELS:
        L = [prod(u, j) for j in J]
        ox = analyse(s, taus, J, L, [u], V, D=D, X0=0)
        oy = analyse(s, taus, J, L, [u], V, D=D, X0=3)
        ox2 = analyse(s, taus, J, L, [u], V, D=D, X0=0, p=PRIMES[1])
        assert (ox2['e'], ox2['N'], ox2['lenM']) == (ox['e'], ox['N'], ox['lenM'])
        print(D, name, 'x: r=%d e=%s N=%d lenM=%d' % (ox['r'], ox['e'], ox['N'], ox['lenM']),
              'Ext=', (ox['Ext(1,rho)'], ox['Ext(rho,1)'], ox['Ext(chi,1)'], ox['Ext(1,chi)']),
              'adm=%s admNoN=%s' % (admissible(ox), admissible_noN(ox)),
              '| y: r=%d e=%s' % (oy['r'], oy['e']), 'H=%s H2=%s' % (oy['r'] == 1, oy['e'] == (1,)))
