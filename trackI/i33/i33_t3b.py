"""I-33 T3b (added after T3 showed a monotone-in-rank drift of z: -0.65,-0.26,+0.11,+0.63 at q<1e5).
Prediction (before running): the drift is chance. 1{3|N_q} is a class function of Frob in
Gal(Q(E[3])/Q); its lower-order (Chebyshev) bias comes from Artin L-functions of that finite
extension and prime squares, not from L(E,s), so no rank dependence. At q < 1e6 the four z
values are NOT monotone in rank with the same per-rank excess (~+20 counts/rank at 1e5 would
grow to ~+50/rank if it were an L(E,s)-bias); predicted |z| < 3 each and no monotone pattern (80%).
"""
import math, cypari2
pari = cypari2.Pari(); pari.allocatemem(2*10**9)
curves = {"11a1 r0": [0,-1,1,-10,-20], "37a1 r1": [0,0,1,-1,0], "389a1 r2": [0,1,1,-2,0], "5077a1 r3": [0,0,1,-7,6]}
p0 = 7/16; out = []
for name, ai in curves.items():
    E = pari.ellinit(ai); N = int(pari.ellglobalred(E)[0])
    for X in (10**5, 3*10**5, 10**6):
        k = n = 0
        for q in pari.primes([5, X]):
            q = int(q)
            if N % q == 0: continue
            n += 1; k += ((q + 1 - int(pari.ellap(E, q))) % 3 == 0)
        z = (k - n*p0)/math.sqrt(n*p0*(1-p0))
        s = f"{name} X={X}: {k}/{n}, excess {k-n*p0:+.1f}, z={z:+.2f}"; print(s); out.append(s)
open(__file__.replace('.py', '.out'), 'w').write("\n".join(out)+"\n")
