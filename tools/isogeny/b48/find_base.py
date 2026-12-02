# B-48: find base curves y^2 = x^3 + a x^2 + b x with analytic rank 2 (and rank 0 controls), small conductor.
import cypari2
pari = cypari2.Pari(); pari.allocatemem(10**9)
out = {0: [], 2: []}
for a in range(-12, 13):
    for b in range(-40, 41):
        if b == 0 or a*a - 4*b == 0: continue
        E = pari.ellinit([0, a, 0, b, 0])
        N = int(pari.ellglobalred(E)[0])
        if N > 60000: continue
        r = int(pari.ellanalyticrank(E)[0])
        if r in out: out[r].append((N, a, b))
for r in out:
    L = sorted(set(out[r]))
    print("r=%d" % r, len(L), L[:12])
