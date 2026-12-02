import sys; sys.path.insert(0,'.')
from ccm_lfun import *
mp.mp.dps = 40
curves = {"27a(CM,r0)":[0,0,1,0,0], "225(CM,r1)":[0,0,1,0,1], "9248(CM,r2)":[0,0,0,-17,0],
          "10404(CM,r2)":[0,0,0,0,17], "389a1(nonCM,r2)":[0,1,1,-2,0]}
sel = sys.argv[1:] if len(sys.argv) > 1 else list(curves)
for name in sel:
    E = pari.ellminimalmodel(pari.ellinit(curves[name]))
    eps = int(pari.ellrootno(E)); r = int(pari.ellanalyticrank(E)[0])
    true = [float(z) for z in pari.lfunzeros(pari.lfuncreate(E), 12)]
    print(f"== {name} eps={eps} r={r} true zeros(+, <=12): {[round(z,5) for z in true]}", flush=True)
    for lam2 in [30, 100, 300, 1000, 3000]:
        L = mp.log(lam2); Nm = int(mp.ceil(18*L/(2*mp.pi)))
        Q, idx, L, a = build(E, lam2, Nm)
        R, vecs = sector(Q, idx, eps)
        ev, V = mp.eigsy(R)
        i0 = min(range(len(ev)), key=lambda i: ev[i])
        vec = [V[k, i0] for k in range(len(vecs))]
        f = xi_hat_fn(vecs, vec, L, a)
        zs = real_zeros(f, 12, mp.mpf('0.02'))
        f0 = f(mp.mpf(0))
        # second smallest eigenvalue, for gap
        evs = sorted(ev)
        print(f"lam^2={lam2:5d} N={Nm:2d} eps_min={mp.nstr(evs[0],6)} eps_2={mp.nstr(evs[1],6)} xi^(0)={mp.nstr(f0,6)} zeros={[mp.nstr(z,6) for z in zs[:6]]}", flush=True)
