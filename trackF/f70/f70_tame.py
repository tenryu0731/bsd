# F-70 independent check of A-76: tame Mazur–Tate height h_l via EXACT global multiples and the
# product formula (no elliptic divisibility sequence).  For Q = nP in E_1(Q_l) (n = order of P mod l),
# x(Q)=A/D^2, y(Q)=B/D^3 in lowest terms, the chi-height is h(Q) = chi_l(-A/B) (sum over v != l of the
# naive local heights = -chi_l(D'), plus lambda_l(Q) = chi_l(t(Q)), t = -x/y), and h(P) = h(Q)/n^2.
# Requires P in E_0 at every bad prime (Tamagawa numbers 1 for 37a1, 389a1, 5077a1).
# Compares (a) with the EDS self-pairing of A-76 (ratio constant per curve?) and (b) c_r(theta_l)
# against #E(F_l)*det(H) as in a76_tame2.py.
import sys, cypari2
from collections import Counter
from eds import Wn_mod
pari = cypari2.Pari(); pari.allocatemem(4*10**9, silent=True)
pari('thv(M,xp,l,p)=my(g=znprimroot(l),v=vector(p),a=1);for(k=0,l-2,v[(k%p)+1]+=mseval(M,xp,[a/l,oo]);a=a*lift(g)%l);v')
ai_s, P, LMAX = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
pts = [pari(s) for s in sys.argv[4].split(';')]
ai = [int(x) for x in ai_s.strip('[]').split(',')]
E = pari(f'ellinit({ai_s})'); N = int(pari.ellglobalred(E)[0]); r = len(pts)
combos = {}
for i in range(r):
    combos[(i,i)] = pts[i]
    for j in range(i+1, r): combos[(i,j)] = pari.elladd(E, pts[i], pts[j])
ms = pari.msfromell(E, 1); M, xp = ms[0], ms[1]
def h_global(Q, El, l, g):
    n = int(pari.ellorder(El, Q))
    R = pari.ellmul(E, Q, n)
    x, y = R[0], R[1]
    A = int(pari.numerator(x)); B = int(pari.numerator(y))
    if A % l == 0 or B % l == 0: return None
    u = (-A * pow(B, -1, l)) % l
    return int(pari.znlog(pari.Mod(u, l), g)) * pow(n*n, -1, P) % P
def h_eds(Q, El, l, g):  # A-76's tool (copied logic) for the ratio test
    x, y = Q[0], Q[1]; d2 = int(pari.denominator(x)); d = int(pari.sqrtint(d2))
    A_, B_ = int(x*d2), int(y*d**3)
    if d % l == 0: return None
    n = int(pari.ellorder(El, Q)); k = 1
    while True:
        w = [Wn_mod(ai, A_, B_, d, l, m) for m in (k, k+1, k+n, k+n+1)]
        if w[0] and w[3]: break
        k += 1
        if k > 50: return None
    gv = w[1]*w[2]*pow(w[0]*w[3], -1, l) % l
    if gv == 0: return None
    return int(pari.znlog(pari.Mod(gv, l), g)) * pow(n, -1, P) % P
stat = Counter(); ratio = Counter(); rat_eds = Counter(); nl = 0
l = 1
while True:
    l = int(pari.nextprime(l+1))
    if l > LMAX: break
    if (l-1) % P or N % l == 0: continue
    El = pari(f'ellinit({ai_s},{l})'); card = int(pari.ellcard(El))
    if card % P == 0: continue
    g = pari.znprimroot(l)
    s = {k: h_global(Q, El, l, g) for k, Q in combos.items()}
    if any(v is None for v in s.values()): continue
    for k, Q in combos.items():
        e = h_eds(Q, El, l, g)
        if e is not None: rat_eds[('0' if s[k]==0 else 'x') if e == 0 else s[k]*pow(e,-1,P) % P] += 1
    inv2 = pow(2, -1, P); H = [[0]*r for _ in range(r)]
    for i in range(r):
        H[i][i] = s[(i,i)]
        for j in range(i+1, r): H[i][j] = H[j][i] = (s[(i,j)] - s[(i,i)] - s[(j,j)]) * inv2 % P
    dH = int(pari.matdet(pari.matrix(r, r, [x for row in H for x in row]))) % P
    v = [pari(x) for x in pari('thv')(M, xp, l, P)]
    den = 1
    for x in v: den = int(pari.lcm(den, pari.denominator(x)))
    vi = [int(x*den) for x in v]; dinv = pow(den, -1, P)
    c = [sum(int(pari.binomial(b, j))*vi[b] for b in range(P)) * dinv % P for j in range(P)]
    nl += 1
    cr = c[r]; stat[(cr == 0, dH == 0)] += 1
    if dH: ratio[cr * pow(card*dH, -1, P) % P] += 1
print('curve', ai_s, 'p', P, 'LMAX', LMAX, 'orderly l used', nl)
print('h_global/h_eds per self-pairing', dict(rat_eds))
print('(c_r==0, det==0)', dict(stat)); print('c_r/(card*det)', dict(ratio))
