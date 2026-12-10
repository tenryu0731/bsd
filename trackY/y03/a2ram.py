"""Ramanujan test for the abelian A2~ quotient X_24 (q=2): eigenvalues of A_1 = sum_x chi(a_x) for characters chi of A.
Nontrivial (chi not factoring through the type map) must lie in S_2 = {2(z1+z2+z3): |zi|=1, z1z2z3=1}."""
import itertools, numpy as np, json
from a2search2 import fano_configs, build_complex
mods = (3,2,2,2)
L = fano_configs(mods, limit=5)[0]; X0 = build_complex(mods, L)
P = X0['P']
out = []
for chi in itertools.product(*[range(m) for m in mods]):
    lam = sum(np.exp(2j*np.pi*sum(c*a/m for c,a,m in zip(chi,x,mods))) for x in P)
    s = lam/2
    roots = np.roots([1, -s, np.conj(s), -1])
    inS = bool(np.all(np.abs(np.abs(roots)-1) < 1e-9))
    trivial_type = all(c == 0 for c in chi[1:])   # chi factors through Z/3 (type) part
    out.append(dict(chi=chi, lam=[round(lam.real,6), round(lam.imag,6)], abs=round(abs(lam),6), trivial_type=trivial_type, in_S2=inS))
for o in out: print(json.dumps(o))
print('nontrivial all in S_2 :', all(o['in_S2'] for o in out if not o['trivial_type']))
