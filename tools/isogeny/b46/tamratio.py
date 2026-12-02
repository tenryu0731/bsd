# B-46: within-isogeny-class Tr∞ ratio Q(φ) = c_BSD(E)/c_BSD(E'), c_BSD = Ω·∏c_v/#tors² (PARI ellbsd),
# for 2-isogenies φ: E -> E' with E: y^2 = x^3 + a x^2 + b x. Tests (predictions in log/B.md B570):
#  (P1) Q is ± a power of 2 (local product supported on deg φ);
#  (P2) ord_2 Q ≡ r (mod 2), r = analytic rank (Dokchitser parity via Cassels);
#  (P3) |ord_2 Q| distributions for r = 0 and r = 2 overlap (Q sees r mod 2 only).
import cypari2, sys, collections
pari = cypari2.Pari(); pari.allocatemem(2*10**9)
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
rows = []; seen = set()
for a in range(-25, 26):
    for b in range(-80, 81):
        if b == 0 or a*a - 4*b == 0: continue
        E = pari.ellinit([0, a, 0, b, 0])
        if E.disc() == 0: continue
        E = pari.ellminimalmodel(E)
        N = int(pari.ellglobalred(E)[0])
        if N > NMAX: continue
        j = E.j()
        key = (N, str(pari.ellanalyticrank(E)[0]), str(j))
        if key in seen: continue
        seen.add(key)
        r = int(pari.ellanalyticrank(E)[0])
        T = pari.elltors(E)
        # 2-torsion point (0,0) on the original model -> map to minimal model via ellisogeny on original
        E0 = pari.ellinit([0, a, 0, b, 0])
        Ep = pari.ellinit(pari.ellisogeny(E0, [0, 0])[0])
        Ep = pari.ellminimalmodel(Ep)
        q = pari.ellbsd(E) / pari.ellbsd(Ep)
        qr = pari.bestappr(q, 10**12)
        num, den = int(pari.numerator(qr)), int(pari.denominator(qr))
        v = pari.valuation(qr, 2) if qr != 0 else None
        odd = abs(num) // 2**int(pari.valuation(num, 2)) * (den // 2**int(pari.valuation(den, 2)))
        err = abs(float(q - qr))
        rows.append((N, a, b, r, int(v), odd, err))
cnt = collections.Counter(); dist = collections.defaultdict(collections.Counter)
bad1 = [x for x in rows if x[5] != 1 or x[6] > 1e-20]
bad2 = [x for x in rows if (x[4] - x[3]) % 2]
for x in rows: dist[x[3]][abs(x[4])] += 1
print("curves", len(rows), "NMAX", NMAX)
print("P1 violations (odd part != 1 or not rational):", len(bad1), bad1[:5])
print("P2 violations (ord_2 Q != r mod 2):", len(bad2), bad2[:5])
for r in sorted(dist): print("r=%d" % r, "count", sum(dist[r].values()), "|ord_2 Q| dist", dict(sorted(dist[r].items())))
