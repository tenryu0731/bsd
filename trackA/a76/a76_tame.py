# Compare c1(l) of theta_l (orderly l) with the Mazur-Tate tame height <P,P>_l from the EDS (B-21 formula).
import sys, cypari2
from eds import Wn_mod
pari = cypari2.Pari(); pari.allocatemem(2*10**9, silent=True)
pari('thv(M,xp,l,p)=my(g=znprimroot(l),v=vector(p),a=1);for(k=0,l-2,v[(k%p)+1]+=mseval(M,xp,[a/l,oo]);a=a*lift(g)%l);v')
ai_s, P, LMAX, Pt = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
ai = [int(x) for x in ai_s.strip('[]').split(',')]
E = pari(f'ellinit({ai_s})'); N = int(pari.ellglobalred(E)[0])
A_, B_, d_ = [int(x) for x in Pt.split(',')]   # P = (A/d^2, B/d^3)
Pp = pari(f'[{A_}/{d_}^2,{B_}/{d_}^3]'); assert pari.ellisoncurve(E, Pp)
ms = pari.msfromell(E, 1); M, xp = ms[0], ms[1]
from collections import Counter
ratios = {f: Counter() for f in ('1','card','aE','card*aE')}
zero_agree = 0; tot = 0; rows=[]
l = 1
while True:
    l = int(pari.nextprime(l+1))
    if l > LMAX: break
    if (l-1) % P or N % l == 0 or d_ % l == 0: continue
    El = pari(f'ellinit({ai_s},{l})'); card = int(pari.ellcard(El))
    if card % P == 0: continue
    ordP = int(pari.ellorder(El, Pp))
    k = 1
    while True:
        w = [Wn_mod(ai, A_, B_, d_, l, n) for n in (k, k+1, k+ordP, k+ordP+1)]
        if w[0] and w[3]: break
        k += 1
    gval = w[1]*w[2]*pow(w[0]*w[3], -1, l) % l
    g = pari.znprimroot(l)
    if gval == 0: continue
    h = int(pari.znlog(pari.Mod(gval, l), g)) * pow(ordP, -1, P) % P
    v = [pari(x) for x in pari('thv')(M, xp, l, P)]
    den = 1
    for x in v: den = int(pari.lcm(den, pari.denominator(x)))
    vi = [int(x*den) for x in v]; dinv = pow(den, -1, P)
    c1 = sum(b*vi[b] for b in range(P)) * dinv % P
    aE = (l + 1 - card) - 2
    tot += 1
    zero_agree += ((c1 == 0) == (h == 0))
    rows.append((l, c1, h, card % P, aE % P))
    if h:
        for f, val in (('1',1),('card',card),('aE',aE),('card*aE',card*aE)):
            if val % P: ratios[f][c1*pow(h*val, -1, P) % P] += 1
print('orderly', tot, 'zero pattern agree', zero_agree)
for f in ratios: print(f, dict(ratios[f]))
