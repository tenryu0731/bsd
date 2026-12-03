# Test: is c1(l) (orderly l) = kappa * dlog_l(r) for a fixed rational r? Solve over F_p.
import sys, cypari2
pari = cypari2.Pari(); pari.allocatemem(2*10**9, silent=True)
pari('thv(M,xp,l,p)=my(g=znprimroot(l),v=vector(p),a=1);for(k=0,l-2,v[(k%p)+1]+=mseval(M,xp,[a/l,oo]);a=a*lift(g)%l);v')
ai, P, LMAX = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
Q = [int(x) for x in sys.argv[4].split(',')]
E = pari(f'ellinit({ai})'); N = int(pari.ellglobalred(E)[0])
ms = pari.msfromell(E, 1); M, xp = ms[0], ms[1]
rows = []
l = 1
while True:
    l = int(pari.nextprime(l+1))
    if l > LMAX: break
    if (l-1) % P or N % l == 0 or l in Q: continue
    El = pari(f'ellinit({ai},{l})'); card = int(pari.ellcard(El))
    if card % P == 0: continue
    v = [pari(x) for x in pari('thv')(M, xp, l, P)]
    den = 1
    for x in v: den = int(pari.lcm(den, pari.denominator(x)))
    assert den % P != 0
    vi = [int(x*den) for x in v]
    c = [sum(int(pari.binomial(b, j))*vi[b] for b in range(P)) % P for j in range(P)]
    g = pari.znprimroot(l)
    dl = [int(pari.znlog(pari.Mod(q, l), g)) % P for q in Q]
    rows.append((l, c, dl))
print('n_orderly', len(rows), 'c0 nonzero', sum(1 for r in rows if r[1][0]))
# solve c1 = sum a_q dl_q over F_P
A = pari.matrix(len(rows), len(Q), [x for r in rows for x in r[2]])
b = pari.vector(len(rows), [r[1][1] for r in rows]).Col()
Am = A*pari.Mod(1, P); bm = b*pari.Mod(1, P)
sol = pari.matsolve(Am, bm) if False else None
try:
    s = pari('(A,B)->matinverseimage(A,B)')(Am, bm)
    print('solution a_q (mod P):', dict(zip(Q, [int(pari.lift(x)) for x in s])) if len(s) else 'NONE')
    if len(s):
        res = Am*s - bm
        print('residual zero:', all(int(pari.lift(x)) == 0 for x in res))
except Exception as e:
    print('ERR', e)
print('rank of A', int(pari.matrank(Am)))
