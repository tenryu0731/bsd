# B-46: for r=0 curves with |ord_2 Q| = 2, check that the excess is carried by Sha_an and torsion
# (Cassels: Q = Reg'Sha'/(Reg Sha); r=0 => Q = Sha_an(E')/Sha_an(E)).
import cypari2, collections
pari = cypari2.Pari(); pari.allocatemem(2*10**9)
out = collections.Counter(); ex = []
for a in range(-25, 26):
    for b in range(-80, 81):
        if b == 0 or a*a - 4*b == 0: continue
        E0 = pari.ellinit([0, a, 0, b, 0])
        E = pari.ellminimalmodel(E0)
        if int(pari.ellglobalred(E)[0]) > 2*10**5: continue
        if int(pari.ellanalyticrank(E)[0]) != 0: continue
        Ep = pari.ellminimalmodel(pari.ellinit(pari.ellisogeny(E0, [0, 0])[0]))
        q = pari.bestappr(pari.ellbsd(E) / pari.ellbsd(Ep), 10**12)
        v = int(pari.valuation(q, 2))
        s = pari.bestappr(pari.lfun(E, 1) / pari.ellbsd(E), 10**6)
        sp = pari.bestappr(pari.lfun(Ep, 1) / pari.ellbsd(Ep), 10**6)
        ok = (pari.bestappr(sp / s, 10**6) == q)
        out[(abs(v), str(s), str(sp), bool(ok))] += 1
        if abs(v) == 2 and len(ex) < 5: ex.append((int(pari.ellglobalred(E)[0]), a, b, v, str(s), str(sp)))
for k in sorted(out): print(k, out[k])
print("examples", ex)
