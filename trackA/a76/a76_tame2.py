# rank-2 check: c2(l) of theta_l (orderly l) vs #E(F_l) * det of the tame MT height matrix (EDS, polarization).
import sys, cypari2
from eds import Wn_mod
from collections import Counter
pari = cypari2.Pari(); pari.allocatemem(2*10**9, silent=True)
pari('thv(M,xp,l,p)=my(g=znprimroot(l),v=vector(p),a=1);for(k=0,l-2,v[(k%p)+1]+=mseval(M,xp,[a/l,oo]);a=a*lift(g)%l);v')
ai_s, P, LMAX = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
pts = [pari(s) for s in sys.argv[4].split(';')]
ai = [int(x) for x in ai_s.strip('[]').split(',')]
E = pari(f'ellinit({ai_s})'); N = int(pari.ellglobalred(E)[0])
r = len(pts)
# points to evaluate self-pairings: P_i and P_i+P_j
import itertools
def AB(Q):
    x, y = Q[0], Q[1]; d2 = int(pari.denominator(x)); d = int(pari.sqrtint(d2)); assert d*d == d2
    return int(x*d2), int(y*d**3), d
combos = {}
for i in range(r):
    combos[(i,i)] = pts[i]
    for j in range(i+1, r): combos[(i,j)] = pari.elladd(E, pts[i], pts[j])
ms = pari.msfromell(E, 1); M, xp = ms[0], ms[1]
def selfh(Q, El, l, g):
    A_, B_, d_ = AB(Q)
    if d_ % l == 0: return None
    n = int(pari.ellorder(El, Q)); k = 1
    while True:
        w = [Wn_mod(ai, A_, B_, d_, l, m) for m in (k, k+1, k+n, k+n+1)]
        if w[0] and w[3]: break
        k += 1
        if k > 50: return None
    gv = w[1]*w[2]*pow(w[0]*w[3], -1, l) % l
    if gv == 0: return None
    return int(pari.znlog(pari.Mod(gv, l), g)) * pow(n, -1, P) % P
stat = Counter(); ratio = Counter(); nT = Counter()
l = 1
while True:
    l = int(pari.nextprime(l+1))
    if l > LMAX: break
    if (l-1) % P or N % l == 0: continue
    El = pari(f'ellinit({ai_s},{l})'); card = int(pari.ellcard(El))
    if card % P == 0: continue
    g = pari.znprimroot(l)
    s = {k: selfh(Q, El, l, g) for k, Q in combos.items()}
    if any(v is None for v in s.values()): continue
    H = [[0]*r for _ in range(r)]
    inv2 = pow(2, -1, P)
    for i in range(r):
        H[i][i] = s[(i,i)]
        for j in range(i+1, r):
            H[i][j] = H[j][i] = (s[(i,j)] - s[(i,i)] - s[(j,j)]) * inv2 % P
    dH = int(pari.matdet(pari.matrix(r, r, [x for row in H for x in row]))) % P
    v = [pari(x) for x in pari('thv')(M, xp, l, P)]
    den = 1
    for x in v: den = int(pari.lcm(den, pari.denominator(x)))
    vi = [int(x*den) for x in v]; dinv = pow(den, -1, P)
    c = [sum(int(pari.binomial(b, j))*vi[b] for b in range(P)) * dinv % P for j in range(P)]
    vT = next((j for j in range(P) if c[j]), 'inf')
    nT[vT] += 1
    if r < P:
        cr = c[r]
        stat[(cr == 0, dH == 0)] += 1
        if dH: ratio[cr * pow(card*dH, -1, P) % P] += 1
print('vT counts', dict(nT)); print('(c_r==0, det==0)', dict(stat)); print('c_r/(card*det)', dict(ratio))
