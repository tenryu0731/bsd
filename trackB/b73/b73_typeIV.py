# B-73 N2 supplement: p = 3, Kodaira IV / IV* at q = 1 mod 3 (targeted curves y^2 = x^3 + k q^2, k q^4).
# Prediction P4 (log B841): d_{Q_q} = dim E(Q_q)[3] = 1 iff c_q = 3, and a_q - 1 = -1 is a unit mod 3.
import cypari2
exec(open('b73_bad.py').read().split("KOD = ")[0].split("import cypari2, itertools, sys")[1])
ok = tot = 0
for q in (7, 13, 19, 31, 37, 43, 61, 67, 73, 79):
    for e in (2, 4):
        for k in range(1, 13):
            if k % q == 0: continue
            E0 = pari.ellinit([0, 0, 0, 0, k * q ** e]); gr = pari.ellglobalred(E0); E = pari.ellchangecurve(E0, gr[1])
            lr = pari.elllocalred(E, q); kod = int(lr[1]); cq = int(lr[3]); a = int(pari.ellap(E, q))
            if kod not in (4, -4): continue
            d = d_independent(E, 3, q)
            pred = 1 if cq == 3 else 0
            tot += 1; good = (d == pred) and ((a - 1) % 3 != 0); ok += good
            print(q, 'IV' if kod == 4 else 'IV*', 'k=%d' % k, 'c=%d' % cq, 'a=%d' % a, 'd=%d' % d, '' if good else 'MISMATCH')
print('P4 (type IV/IV*): %d/%d match' % (ok, tot))
