"""A-63 numerical falsification test (predictions recorded in log/A.md A660 (P5) before running).
Rank-2 curves, good ordinary p. H = PARI height matrix A (one splitting), B = splitting term (prop. to ell ell^T),
ell = p-adic logs. Canonical (unit-root) height matrix H_alpha chosen among A +- s2*B by matching det with
ellpadicregulator. u* = adj(H) ell (splitting independent), Reg_0 = ell^T u*.
Checks: (1) adj(A + tB) ell = adj(A) ell (t = s2, 7); (2) Reg_0 != 0; (3) h_alpha(u*,u*) = det(H_alpha)*Reg_0 != 0;
(4) is the line K u* rational? bestappr of u1/u2 and its height compared with p^(n/2).
"""
import cypari2
pari = cypari2.Pari(); pari.allocatemem(2*10**9)
n = 24
curves = {'389a1': [0,1,1,-2,0], '433a1': [1,0,0,0,1], '563a1': [0,0,1,-15,22], '643a1': [1,0,0,-4,3]}
pari('ellv(E,p,P)=my(m=ellcard(ellinit(E,p))*lcm(elltamagawa(E),1)*p, Q=ellmul(E,P,m)); ellpadiclog(E,p,%d+6,Q)/m' % n)
def val(x, p):
    return 'zero' if x == 0 else int(pari.valuation(x, p))
for name, a in curves.items():
    E = pari.ellinit(a)
    N = int(pari('ellglobalred(ellinit(%s))[1]' % a))
    rk = pari('ellrank(ellinit(%s))' % a)
    if int(rk[0]) != 2 or int(rk[1]) != 2:
        print(name, 'rank bounds', rk[0], rk[1], 'skip'); continue
    gens = rk[3]
    try: gens = pari('ellsaturation(ellinit(%s),%s,100)' % (a, gens))
    except Exception: pass
    print('==', name, 'N =', N, 'gens', gens)
    for p in [5, 7, 11, 13]:
        if N % p == 0: continue
        ap = int(pari.ellap(E, p))
        if ap % p == 0: print('  p=%d supersingular, skip' % p); continue
        AB = pari('ellpadicheightmatrix(ellinit(%s),%d,%d,%s)' % (a, p, n, gens))
        A, B = AB[0], AB[1]
        l = pari.Col([pari('ellv(ellinit(%s),%d,%s)' % (a, p, P)) for P in gens])
        s2 = pari('ellpadics2(ellinit(%s),%d,%d)' % (a, p, n))
        R = pari('ellpadicregulator(ellinit(%s),%d,%d,%s)' % (a, p, n, gens))
        cand = {'+': A + s2 * B, '-': A - s2 * B}
        sgn = min(cand, key=lambda k: -val(pari.matdet(cand[k]) - R, p) if pari.matdet(cand[k]) != R else -10**9)
        Ha = cand[sgn]
        u = pari.matadjoint(A) * l
        inv = [val(x - y, p) for t in (s2, 7) for x, y in zip(pari.matadjoint(A + t * B) * l, u)]
        reg0 = pari.mattranspose(l) * u
        hauu = pari.mattranspose(u) * Ha * u
        dHa = pari.matdet(Ha)
        ident = val(hauu - dHa * reg0, p)
        ratio = u[0] / u[1]
        ba = pari.bestappr(ratio)
        ht = None if str(pari.type(ba)) != 't_FRAC' and str(pari.type(ba)) != 't_INT' else max(abs(int(pari.numerator(ba))), abs(int(pari.denominator(ba))))
        print('  p=%2d a_p=%3d sign=%s v(det H_a - Reg_p)=%s | v(adj diff)=%s | v(Reg0)=%s v(detH_a)=%s v(h_a(u,u))=%s v(ident)=%s'
              % (p, ap, sgn, val(dHa - R, p), inv, val(reg0, p), val(dHa, p), val(hauu, p), ident))
        print('       u1/u2: v=%s precision(ratio)=%s bestappr=%s  height ~ p^%s (bound p^%d)' % (val(ratio, p), pari.padicprec(ratio, p), ba, 'none' if ht is None else '%.1f' % (float(pari.log(ht) / pari.log(p)) if ht > 1 else 0.0), n))
