# B-49 (B601) driver: candidate forms C0 (Weil), C1 (linear jet: Q0+c*Q1), C2 (Mestre-type Q0 - r' P0), C3 (nonlinear: Q0 - r P0 + sum_{j<r} P^{(j)}/j!^2)
import sys; sys.path.insert(0,'.')
from jetform import *
mp.mp.dps = 40
curves = {"11a1":[0,-1,1,-10,-20], "37a1":[0,0,1,-1,0], "389a1":[0,1,1,-2,0], "5077a1":[0,0,1,-7,6]}
name = sys.argv[1]; lams = [int(x) for x in sys.argv[2:]]
E = pari.ellminimalmodel(pari.ellinit(curves[name]))
r = int(pari.ellanalyticrank(E)[0]); eps = int(pari.ellrootno(E))
true = [float(z) for z in pari.lfunzeros(pari.lfuncreate(E), 8) if float(z) > 1e-8][:4]
print(f"== {name} r={r} eps={eps} first nonzero zeros: {[round(z,5) for z in true]}", flush=True)

def hat(cvec, idx, L, a, t, k=0):
    co = [mp.mpf(0)]*k + [mp.mpc(0,1)**k]
    return sum(c*poly_exp_int(co, t + a*n, -L/2, L/2) for c, n in zip(cvec, idx))/mp.sqrt(L)

def analyse(tag, Q, idx, L, a):
    ev, V = mp.eighe(Q) if hasattr(mp, 'eighe') else mp.eig(Q)
    ev = [mp.re(x) for x in ev]
    order = sorted(range(len(ev)), key=lambda i: ev[i])
    d = [V[k, order[0]] for k in range(len(idx))]
    c = [mp.conj(x) for x in d]
    M = len(idx)
    par = 'even' if max(abs(c[k]-c[M-1-k]) for k in range(M)) < 1e-15 else ('odd' if max(abs(c[k]+c[M-1-k]) for k in range(M)) < 1e-15 else 'mixed')
    sup = max(abs(hat(c, idx, L, a, mp.mpf(t)/10)) for t in range(0, 81, 2))
    tay = [abs(hat(c, idx, L, a, mp.mpf(0), k))/mp.factorial(k)/sup for k in range(6)]
    z0 = [abs(hat(c, idx, L, a, mp.mpf(g)))/sup for g in true]
    z1 = [abs(hat(c, idx, L, a, mp.mpf(g), 1))/sup for g in true]
    print(f"  [{tag}] eps1={mp.nstr(ev[order[0]],5)} eps2={mp.nstr(ev[order[1]],5)} eps3={mp.nstr(ev[order[2]],5)} parity={par}"
          f" |xi^(k)(0)|/k!/sup k=0..5: {[mp.nstr(x,3) for x in tay]}"
          f" |xi^(g)|: {[mp.nstr(x,3) for x in z0]} |xi^'(g)|: {[mp.nstr(x,3) for x in z1]}", flush=True)
    return ev[order[0]]

for lam2 in lams:
    L = mp.log(lam2); Nm = int(mp.ceil(18*L/(2*mp.pi)))
    Q0, idx, L, a = build_jet(E, lam2, Nm, 0)
    Q1, _, _, _ = build_jet(E, lam2, Nm, 1)
    M = len(idx)
    print(f"-- lam^2={lam2} N={Nm} M={M}", flush=True)
    h = [[ehat_jet(n, k, L, a) for n in idx] for k in range(4)]
    P = lambda k: mp.matrix([[h[k][i]*mp.conj(h[k][j]) for j in range(M)] for i in range(M)])
    analyse("C0 Weil", Q0, idx, L, a)
    analyse("C1 Q0+Q1", Q0 + Q1, idx, L, a)
    for rp in range(0, 5):
        ev = mp.eighe(Q0 - rp*P(0))[0] if hasattr(mp,'eighe') else mp.eig(Q0 - rp*P(0))[0]
        print(f"  [C2 r'={rp}] lambda_min(Q0 - r' P0) = {mp.nstr(min(mp.re(x) for x in ev),5)}", flush=True)
    Q3 = Q0 - r*P(0)
    for k in range(r): Q3 = Q3 + P(k)/mp.factorial(k)**2
    analyse(f"C3 nonlin r={r}", Q3, idx, L, a)
