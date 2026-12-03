# B-61 stage 2 (B721): falsification test -- is the real Neron-Tate pairing on E(Q) (rank 2)
# a R^x multiple of a Q-valued form in the natural Q-structure E(Q)(x)Q?  i.e. are
# rho1 = h(P1,P2)/h(P1,P1), rho2 = h(P2,P2)/h(P1,P1) rational of small height?
# Predictions (recorded in log/B.md B720 (B61-4) before running): 0 recoveries; controls all recovered.
# Also: are the three entries Q-linearly dependent with small coefficients (lindep)? Prediction: no.
import cypari2
pari = cypari2.Pari(); pari.allocatemem(10**9); pari.set_real_precision(150)
# NB: cypari2 wrappers ignore realprecision (they use their own default, ~57 digits);
# so every transcendental call goes through a GP string evaluated at \p 150.
pari('default(realprecision,150)')
CURVES = {  # same 12 a-invariant lists as trackI/i27/gamma_test.py; only ellrank = 2 curves are used
 '389a1':[0,1,1,-2,0], '433a1':[1,0,0,0,1], '446d1':[1,-1,0,-4,4], '563a1':[1,1,1,-15,16],
 '571b1':[0,-1,1,-929,-10595], '643a1':[1,0,0,-4,3], '655a1':[1,-1,1,-3,2], '664a1':[0,0,0,-14,17],
 '681c1':[1,1,0,-1,0], '707a1':[1,1,1,-9,8], '709a1':[0,1,1,-2,1], '718b1':[1,-1,0,-3,3],
}
B = 10**12
HT = pari('(E,P,Q)->ellheight(E,P,Q)')  # height bound for accepted rationals / lindep coefficients (precision 150 digits)
def rec(x):
    r = pari.bestappr(x, B)
    ok = abs(x - r) < pari('10^-120')
    return r if ok else None
def lindep_small(v):
    c = pari.lindep(v)
    m = max(abs(int(t)) for t in c)
    resid = abs(sum(int(t)*vv for t, vv in zip(c, v)))
    return (list(map(int, c)), m) if (m <= B and resid < pari('10^-120')) else None
out = []; nrec = 0; ntest = 0; nctl = 0
for lab, a in CURVES.items():
    E0 = pari.ellinit(a); gr = pari.ellglobalred(E0); E = pari.ellchangecurve(E0, gr[1])
    rk = pari.ellrank(E)
    if int(rk[0]) != 2 or int(rk[1]) != 2 or len(rk[3]) != 2:
        out.append(f'{lab} skip'); continue
    G = pari.ellsaturation(E, rk[3], 1000); P1, P2 = G[0], G[1]
    H = pari('(E,G)->ellheightmatrix(E,G)')(E, G)
    h11, h12, h22 = H[0][0], H[0][1], H[1][1]
    r1, r2 = rec(h12/h11), rec(h22/h11)
    ld = lindep_small([h11, h12, h22])
    # positive controls: h(2P1,P1)/h11 = 2 ; (h(P1+P2,P1) - h12)/h11 = 1 ; h(3P1+P2,P2) = 3 h12 + h22
    c1 = rec(HT(E, pari.ellmul(E, P1, 2), P1)/h11)
    c2 = rec((HT(E, pari.elladd(E, P1, P2), P1) - h12)/h11)
    c3 = lindep_small([HT(E, pari.elladd(E, pari.ellmul(E, P1, 3), P2), P2), h12, h22])
    ntest += 3; nrec += (r1 is not None) + (r2 is not None) + (ld is not None)
    nctl += (c1 == 2) + (c2 == 1) + (c3 is not None)
    out.append(f'{lab} N={int(gr[0])} h11={pari.precision(h11,15)} rho1_rec={r1} rho2_rec={r2} lindep(h11,h12,h22)={ld} | controls {c1},{c2},{c3}')
print('\n'.join(out))
print(f'recovered {nrec}/{ntest} (prediction 0); controls {nctl}/{ntest} (prediction all)')
