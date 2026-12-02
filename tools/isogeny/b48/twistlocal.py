# B-48 stage 2 (B591): is the twist correction Δk(d) = ord_2 Q(φ^d) - ord_2 Q(φ) a function of local data?
# Q(φ) = ellbsd(E)/ellbsd(E') (Ω·∏c/#tors², PARI), φ: E -> E' the 2-isogeny with kernel (0,0).
# Predictions (log/B.md B591, written before running): P1 model-free local key => Δk constant;
# P2 explicit δ_p for p | d, p ∤ 2N; P3 (-1)^Δk = w(E^d) w(E); P4 base rank invisible.
import cypari2, collections, sys
pari = cypari2.Pari(); pari.allocatemem(2*10**9)
BASES = [(5, -12, 2), (-1, -24, 2), (-3, 10, 2), (9, 6, 2), (-7, 16, 0), (1, 16, 0)]
DMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 400
REFINE = len(sys.argv) > 2 and sys.argv[2] == 'refine'

def k_of(a, b, d):
    E = pari.ellinit([0, a*d, 0, b*d*d, 0])
    Ep = pari.ellinit(pari.ellisogeny(E, [0, 0])[0])
    q = pari.ellbsd(pari.ellminimalmodel(E)) / pari.ellbsd(pari.ellminimalmodel(Ep))
    qr = pari.bestappr(q, 10**15)
    assert abs(float(q - qr)) < 1e-25, (a, b, d, q)
    num, den = int(pari.numerator(qr)), int(pari.denominator(qr))
    v = int(pari.valuation(qr, 2))
    odd = abs(num) // 2**int(pari.valuation(num, 2)) * (den // 2**int(pari.valuation(den, 2)))
    return v, odd, int(pari.ellrootno(E))

def leg(x, p):
    x %= p
    return 0 if x == 0 else (1 if pow(x, (p-1)//2, p) == 1 else -1)

def two_class(d):
    v = 1 if d % 2 == 0 else 0
    u = d // 2 if v else d
    return (v, u % 8)

ds = [d for d in range(-DMAX, DMAX+1) if d not in (0, 1) and int(pari.issquarefree(d))]
tot = collections.Counter()
for (a, b, r0) in BASES:
    E = pari.ellinit([0, a, 0, b, 0]); N = int(pari.ellglobalred(E)[0])
    Nodd = [int(p) for p in pari.factor(N)[0] if int(p) != 2]
    k0, odd0, w0 = k_of(a, b, 1)
    g1 = collections.defaultdict(set); g2 = collections.defaultdict(set); cnt1 = collections.Counter(); cnt2 = collections.Counter()
    badodd = bad3 = 0
    for d in ds:
        k, odd, w = k_of(a, b, d)
        if odd != 1: badodd += 1
        dk = k - k0
        if (-1)**(dk % 2) != w * w0: bad3 += 1
        pd = [int(p) for p in pari.factor(abs(d))[0]] if abs(d) > 1 else []
        badkey = tuple(((('R', leg(d // p, p)) if REFINE else 'R') if d % p == 0 else leg(d, p)) for p in Nodd)
        good = [p for p in pd if p != 2 and N % p]
        ms = tuple(sorted(((4 if leg(a*a-4*b, p) == 1 else 2), (4 if leg(b, p) == 1 else 2)) for p in good))
        g1[(d < 0, two_class(d), badkey, ms)].add(dk); cnt1[(d < 0, two_class(d), badkey, ms)] += 1
        delta = sum((1 if leg(a*a-4*b, p) == 1 else 0) - (1 if leg(b, p) == 1 else 0) for p in good)
        g2[(d < 0, two_class(d), badkey)].add(dk - delta); cnt2[(d < 0, two_class(d), badkey)] += 1
    v1 = [kk for kk, s in g1.items() if len(s) > 1]; v2 = [kk for kk, s in g2.items() if len(s) > 1]
    n1 = len(g1); n2 = len(g2)
    cov1 = sum(c for kk, c in cnt1.items() if c > 1); cov2 = sum(c for kk, c in cnt2.items() if c > 1)
    table = {kk: sorted(s) for kk, s in sorted(g2.items(), key=str)}
    print("base (a,b)=(%d,%d) N=%d r=%d k0=%d  #d=%d  oddpart!=1:%d  P3 viol:%d" % (a, b, N, r0, k0, len(ds), badodd, bad3))
    print("  P1 groups=%d d-in-nonsingleton=%d violations=%d %s" % (n1, cov1, len(v1), [(kk, sorted(g1[kk])) for kk in v1[:3]]))
    print("  P2 groups=%d d-in-nonsingleton=%d violations=%d %s" % (n2, cov2, len(v2), [(kk, sorted(g2[kk])) for kk in v2[:3]]))
    vals = collections.Counter(min(s) for s in g2.values())
    print("  P2 table value distribution (Δk - Σδ_p):", dict(sorted(vals.items())))
    tot['P1'] += len(v1); tot['P2'] += len(v2); tot['P3'] += bad3; tot['odd'] += badodd
print("TOTAL", dict(tot))
