"""I-24 stage 3: numerical falsification test (predictions in log/I.md I202, written before running).
For rank-2 curves E/Q (minimal models) and good ordinary p:
  - PARI ellpadicheightmatrix returns [A, B]; B should be proportional to l l^T (l = p-adic log vector, computed
    independently with ellpadiclog on multiples landing in the formal group).
  - q = l^T adj(A) l is splitting-independent (A -> A + t B does not change it) and should be nonzero; det A != 0.
"""
import cypari2
pari = cypari2.Pari(); pari.allocatemem(2*10**9)
n = 20
curves = {'389a1': [0,1,1,-2,0], '433a1': [1,0,0,0,1], '446d1': [1,-1,0,-4,4], '563a1': [0,0,1,-15,22],
          '571b1': [0,-1,1,-4,4], '643a1': [1,0,0,-4,3], '655a1': [1,-1,1,-3,2], '664a1': [0,0,0,-4,4]}
pari('ellv(E,p,P)=my(m=ellcard(ellinit(E,p))*lcm(elltamagawa(E),1)*p, Q=ellmul(E,P,m)); ellpadiclog(E,p,%d+6,Q)/m' % n)
for name, a in curves.items():
    E = pari.ellinit(a)
    if pari.ellglobalred(E)[0] != pari('ellglobalred(ellinit(%s))[1]' % a): pass
    N = pari('ellglobalred(ellinit(%s))[1]' % a)
    rk = pari('ellrank(ellinit(%s))' % a)
    if int(rk[0]) != 2 or int(rk[1]) != 2:
        print(name, a, 'conductor', N, 'rank bounds', rk[0], rk[1], 'skip'); continue
    gens = rk[3]
    # saturate/regularize: use ellsaturation if available
    try: gens = pari('ellsaturation(ellinit(%s),%s,100)' % (a, gens))
    except Exception: pass
    print('==', name, 'N =', N, 'gens', gens, 'minimal:', pari('ellinit(%s).disc==ellminimalmodel(ellinit(%s)).disc' % (a, a)))
    for p in [3, 5, 7, 11, 13]:
        if int(N) % p == 0: continue
        ap = int(pari.ellap(E, p))
        if ap % p == 0: print('  p=%d supersingular, skip' % p); continue
        AB = pari('ellpadicheightmatrix(ellinit(%s),%d,%d,%s)' % (a, p, n, gens))
        A, B = AB[0], AB[1]
        l = [pari('ellv(ellinit(%s),%d,%s)' % (a, p, P)) for P in gens]
        # B proportional to l l^T ?
        lam = B[0][0] / (l[0] * l[0])
        dev = [pari.valuation(B[i][j] - lam * l[i] * l[j], p) for i in range(2) for j in range(2)]
        adjA = pari.matadjoint(A)
        q = sum(l[i] * adjA[i][j] * l[j] for i in range(2) for j in range(2))
        At = A + 7 * B
        qt = sum(l[i] * pari.matadjoint(At)[i][j] * l[j] for i in range(2) for j in range(2))
        detA = pari.matdet(A)
        Hv = [A[0][0] * l[1] - A[0][1] * l[0], A[1][0] * l[1] - A[1][1] * l[0]]
        print('  p=%2d a_p=%3d  v(l)=%s  v(B-lam ll^T)=%s  v(q)=%s  v(q-q_t)=%s  v(detA)=%s  v(Hv)=%s' % (
            p, ap, [pari.valuation(x, p) for x in l], dev, pari.valuation(q, p),
            pari.valuation(q - qt, p) if q != qt else 'exact', pari.valuation(detA, p), [pari.valuation(x, p) for x in Hv]))
        print('       q =', q)
