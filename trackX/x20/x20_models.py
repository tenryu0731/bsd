"""X-20: analyse polarized GMA models (J, L, U, V) over a ring from x20_engine and search
models over non-regular reduced T (fiber product of two sheets, three sheets, A1).
Hypotheses as in log/X.md X272 plus the Galois filters (E1) Ext(rho,1)=0 [L = U J],
(E2) dim Ext(chi,1), dim Ext(1,chi) <= 1.
"""
import itertools, sys
from x20_engine import *

def analyse(R, J, L, U, V, sk):
    m = R.maxideal(); X = [R.X()]; t = R.t(); one = [R.const()]
    out = {}
    # Chasles (the 4 distinct inclusions) and A_ij A_ji in m
    ch = [R.contained(R.imul(L, L), U), R.contained(R.imul(U, J), L),
          R.contained(R.imul(L, V), J), R.contained(R.imul(J, J), V),
          R.contained(R.imul(L, J), m), R.contained(R.imul(U, V), m)]
    if not all(ch): return None
    I = R.imul(L, J) + R.imul(U, V)
    # (Irr): products nonzero on every sheet
    for P in (R.imul(L, J), R.imul(U, V), J, L, U, V):
        for k in range(R.s):
            if not any(e[k] for e in P): return None
    # (SK): I subset sqrt(tT) = (sk) and g^n in I for g in sk
    if not R.contained(I, sk): return None
    for g in sk:
        ok = False; p = g
        for n in range(1, R.D):
            if R.contained([p], I): ok = True; break
            p = R.emul(p, g)
        if not ok: return None
    # (C) cyclic T/(I+X) over k[t]; N its length
    IX = I + X
    N = R.dimquot(one, IX)
    tp = one[0]; n = 0
    while not R.contained([tp], IX):
        tp = R.emul(tp, t); n += 1
        if n > R.D: return None
    out['N'] = N; out['C'] = (n == N)
    # M = J / (L V + (I + X) J); Jordan type under t
    den = R.imul(L, V) + R.imul(IX, J)
    lens = []; tk = J
    for k in range(R.D):
        d = R.dimquot(tk, den)
        lens.append(d)
        if d == 0: break
        tk = R.imul([t], tk)
    out['lenM'] = lens[0]
    blocks = [lens[k] - (lens[k + 1] if k + 1 < len(lens) else 0) for k in range(len(lens))]
    # number of blocks of length >= k+1 is blocks[k]
    e = []
    for k in range(len(blocks)):
        nk = blocks[k] - (blocks[k + 1] if k + 1 < len(blocks) else 0)
        e += [k + 1] * nk
    out['e'] = tuple(sorted(e)); out['r'] = len(e)
    # Ext dims (BC Thm 1.5.5)
    out['Ext(1,rho)'] = R.dimquot(J, R.imul(L, V) + R.imul(m, J))
    out['Ext(rho,1)'] = R.dimquot(L, R.imul(U, J) + R.imul(m, L))
    out['Ext(chi,1)'] = R.dimquot(U, R.imul(L, L) + R.imul(m, U))
    out['Ext(1,chi)'] = R.dimquot(V, R.imul(J, J) + R.imul(m, V))
    out['N_ok'] = (out['lenM'] == N)
    return out
