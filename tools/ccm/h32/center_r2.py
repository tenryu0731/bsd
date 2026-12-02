import sys; sys.path.insert(0,'.')
from ccm_lfun import *
mp.mp.dps = 50
curves = {"9248(CM,r2)":[0,0,0,-17,0], "10404(CM,r2)":[0,0,0,0,17], "389a1(nonCM,r2)":[0,1,1,-2,0]}
name = sys.argv[1]; lams = [int(x) for x in sys.argv[2:]]
E = pari.ellminimalmodel(pari.ellinit(curves[name]))
for lam2 in lams:
    L = mp.log(lam2); Nm = int(mp.ceil(18*L/(2*mp.pi)))
    Q, idx, L, a = build(E, lam2, Nm)
    R, vecs = sector(Q, idx, 1)
    ev, V = mp.eigsy(R)
    i0 = min(range(len(ev)), key=lambda i: ev[i])
    vec = [V[k, i0] for k in range(len(vecs))]
    f = xi_hat_fn(vecs, vec, L, a)
    # fine scan near center
    grid = [mp.mpf(k)/2000 for k in range(0, 2001)]  # t in [0,1]
    vals = [f(t) for t in grid]
    small = [mp.findroot(f, (grid[k], grid[k+1]), solver='anderson') for k in range(2000) if vals[k]*vals[k+1] < 0]
    # imaginary axis: xi^(i y) real for even real-coefficient function; check sign change
    gi = lambda y: mp.re(f(mp.mpc(0, y)))
    imag = []
    ys = [mp.mpf(k)/2000 for k in range(0, 2001)]
    iv = [gi(y) for y in ys]
    imag = [ys[k] for k in range(2000) if iv[k]*iv[k+1] < 0]
    evs = sorted(ev)
    print(f"{name} lam^2={lam2} N={Nm} eps_min={mp.nstr(evs[0],6)} xi(0)={mp.nstr(vals[0],6)} real zeros in (0,1]={[mp.nstr(z,8) for z in small]} imag-axis sign changes y in (0,1]={[mp.nstr(y,5) for y in imag]}", flush=True)
