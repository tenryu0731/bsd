import sys; sys.path.insert(0,'.')
from ccm_lfun import *
mp.mp.dps = 30
for name, ai, lam2, r in [("27a",[0,0,1,0,0],60,0),("389a1",[0,1,1,-2,0],60,2)]:
    E = pari.ellinit(ai)
    Q, idx, L, a = build(E, lam2, 2)
    pos = {n:i for i,n in enumerate(idx)}
    v = {0: mp.sqrt(L)/2, 1: mp.sqrt(L)/4, -1: mp.sqrt(L)/4}
    qw = sum(v[m]*v[n]*Q[pos[m],pos[n]] for m in v for n in v)
    fh = lambda t: sum(c*ehat(n,t,L,a) for n,c in v.items())
    zs = [mp.mpf(str(z)) for z in pari.lfunzeros(pari.lfuncreate(E), 400)]
    zs = [z for z in zs if z > 1e-8]
    s = r*fh(0)**2 + 2*sum(fh(z)**2 for z in zs)
    print(name, "QW", mp.nstr(qw,12), " zeros-sum(T<=400)", mp.nstr(s,12), " nzeros", len(zs), flush=True)
