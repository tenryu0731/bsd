# B-21 stage 2 analysis: theta_{l p^{n+1}} mod (p, I^3) vs  C * u_l * R_S,
#   R_S (E-basis x1,w ; E_S-basis p x1, w ; l-part = -dlog g) == a1 * (q(w) x^2 - H(w,w) x y) / delta^2
#   u_l = #E(F_l)/p  (prime-to-p part of J_S * [E:E_S] bookkeeping),  C = one constant per curve.
import json, glob, sys, cypari2
pari = cypari2.Pari()
tot = dict(pairs=0, nz=0, ok=0, bad=0, J=0, Jok=0, skip=0, curves=0, curves_ok=0)
rows = []
for fn in sorted(glob.glob('out/*.json')):
    r = json.load(open(fn)); p = r['p']; ai = r['ai']
    preds = []
    for o in r['res']:
        l = o['l']
        if o['case'] == 'J':
            tot['J'] += 1; tot['Jok'] += (o['x2'] == 0 and o['xy'] == 0); continue
        if o['x1'] is None or o['w'] is None or o['Hww'] is None:
            tot['skip'] += 1; continue
        NE = int(pari.ellcard(pari(f'ellinit({ai},{l})'))); u = (NE//p) % p
        a1, q, h, d = o['x1']['q'], o['w']['q'], o['Hww'], o['delta']
        k = u*a1*pow(d*d, -1, p) % p
        preds.append((l, (k*q) % p, (-k*h) % p, o['x2'], o['xy']))
    # constant C: first l with a nonzero predicted entry
    C = None
    for l, px2, pxy, x2, xy in preds:
        if px2: C = x2*pow(px2, -1, p) % p; break
        if pxy: C = xy*pow(pxy, -1, p) % p; break
    good = bad = nz = 0
    for l, px2, pxy, x2, xy in preds:
        tot['pairs'] += 1
        if C is None: ok = (x2 == 0 and xy == 0)
        else: ok = (C*px2 % p == x2 and C*pxy % p == xy)
        nz += (x2 != 0)
        good += ok; bad += (not ok)
    tot['ok'] += good; tot['bad'] += bad; tot['nz'] += nz
    tot['curves'] += 1; tot['curves_ok'] += (bad == 0)
    rows.append((fn.split('/')[-1], p, C, len(preds), good, bad, nz))
for row in rows: print(*row)
print(tot)
