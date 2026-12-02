# Global minimizer (no parity restriction) of the truncated Weil form for L(E,s); compare xi^ with Lambda(1+it)/t^k.
import sys; sys.path.insert(0,'.')
from ccm_lfun import *
mp.mp.dps = 60
curves = {"27a(CM,r0)":[0,0,1,0,0], "225(CM,r1)":[0,0,1,0,1], "9248(CM,r2)":[0,0,0,-17,0],
          "389a1(nonCM,r2)":[0,1,1,-2,0], "5077a1(nonCM,r3)":[0,0,1,-7,6]}
name = sys.argv[1]; lams = [int(x) for x in sys.argv[2:]]
E = pari.ellminimalmodel(pari.ellinit(curves[name])); r = int(pari.ellanalyticrank(E)[0])
Ld = pari.lfuncreate(E)
epsE = int(pari.ellrootno(E))
Lam = lambda t: mp.mpf(str((pari.real if epsE==1 else pari.imag)(pari.lfunlambda(Ld, pari('1+I*'+mp.nstr(t,30))))))
true = [float(z) for z in pari.lfunzeros(Ld, 8)]
print(f"== {name} r={r} eps_E={int(pari.ellrootno(E))} true zeros<=8: {[round(z,5) for z in true]}", flush=True)
for lam2 in lams:
    L = mp.log(lam2); Nm = int(mp.ceil(18*L/(2*mp.pi)))
    Q, idx, L, a = build(E, lam2, Nm)
    M = len(idx)
    ev, V = mp.eigsy(Q)
    order = sorted(range(M), key=lambda i: ev[i])
    i0 = order[0]; xi = [V[k, i0] for k in range(M)]
    par = 1 if max(abs(xi[k]-xi[M-1-k]) for k in range(M)) < mp.mpf(10)**-20 else (-1 if max(abs(xi[k]+xi[M-1-k]) for k in range(M)) < mp.mpf(10)**-20 else 0)
    vecs = [{n: mp.mpf(1)} for n in idx]
    f = xi_hat_fn(vecs, xi, L, a)
    # xi^ is real on R for even xi, i*real for odd xi (complex-exponential basis): take the nonzero part
    g = lambda t: mp.re(f(t))
    zs = real_zeros(g, 8, mp.mpf('0.01'))
    has0 = abs(g(mp.mpf(0))) < mp.mpf(10)**-30
    # shape test against Lambda(1+it)/t^k on t in [0.3, 1.5] (below the first nonzero zero for these curves? use normalized ratios)
    ts = [mp.mpf('0.3'), mp.mpf('0.6'), mp.mpf('0.9'), mp.mpf('1.2')]
    out = []
    for k in range(0, r+1):
        F = [Lam(t)/t**k for t in ts]; G = [g(t) for t in ts]
        rat = [G[i]/F[i] for i in range(len(ts))]
        out.append((k, mp.nstr((max(rat)-min(rat))/abs(rat[0]), 3) if rat[0]!=0 else 'nan'))
    print(f"lam^2={lam2:5d} N={Nm} eps1={mp.nstr(ev[order[0]],5)} eps2={mp.nstr(ev[order[1]],5)} parity={par} zero_at_0={has0} zeros(0,8)={[mp.nstr(z,6) for z in zs]} ratio-spread vs Lambda/t^k: {out}", flush=True)
