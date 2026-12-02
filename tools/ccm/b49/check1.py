# independent check of Q1 = QW(x f): prime-side matrix vs zero sum  sum_gamma m |fhat'(gamma)|^2 (zeros T<=400)
import sys; sys.path.insert(0,'.')
from jetform import *
mp.mp.dps = 30
for name, ai, lam2, r in [("27a",[0,0,1,0,0],60,0),("389a1",[0,1,1,-2,0],60,2),("37a1",[0,0,1,-1,0],60,1)]:
    E = pari.ellinit(ai)
    for j in (0, 1):
        Q, idx, L, a = build_jet(E, lam2, 2, j)
        pos = {n:i for i,n in enumerate(idx)}
        v = {0: mp.sqrt(L)/2, 1: mp.sqrt(L)/4, -1: mp.sqrt(L)/4}
        qw = sum(v[m]*v[n]*Q[pos[m],pos[n]] for m in v for n in v)
        co = [mp.mpf(0)]*j + [mp.mpc(0,1)**j]
        fh = lambda t: sum(c*poly_exp_int(co, t+a*n, -L/2, L/2) for n,c in v.items())/mp.sqrt(L)
        zs = [mp.mpf(str(z)) for z in pari.lfunzeros(pari.lfuncreate(E), 400)]
        zs = [z for z in zs if z > 1e-8]
        s = r*abs(fh(0))**2 + 2*sum(abs(fh(z))**2 for z in zs)
        print(name, "j=",j, "prime side", mp.nstr(mp.re(qw),12), " zero sum(T<=400)", mp.nstr(s,12), flush=True)
