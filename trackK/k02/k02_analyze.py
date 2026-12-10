# K-02：k02_mtest.py の出力の集計。FE の帰結 v(g1) >= v(g0)（g = L_p/T^r）と ord_m の分布
import sys, json, collections
recs = [json.loads(l) for f in sys.argv[1:] for l in open(f)]
viol, chk, deg, deg2, undec, ordT_bad = [], 0, 0, 0, 0, []
byp = collections.Counter(); byp_deg = collections.Counter()
for d in recs:
    r, c = d['r'], d['coeffs']
    # ord_T check (Kato): coefficients below T^r should vanish to precision
    for i in range(r):
        v, prec = c[i]
        if v != 99 and v < prec: ordT_bad.append((d['name'], d['p'], i, c[i]))
    v0, p0 = c[r]; v1, p1 = c[r+1]
    if v0 < 0 or v1 < 0: continue
    if v0 >= p0: continue          # leading coefficient not determined
    chk += 1; byp[d['p']] += 1
    lo1 = min(v1, p1)              # known lower bound on v(g1)
    if v1 < p1 and v1 < v0:
        viol.append((d['name'], d['p'], d['r'], c))
    if v0 >= 1: deg += 1; byp_deg[d['p']] += 1
    if v0 >= 2:
        deg2 += 1
        print('v(g0)>=2:', d['name'], 'p', d['p'], 'r', r, 'sha', d['sha'], 'g0..g3', c[r:r+3])
print('records', len(recs), 'checked', chk, 'by p', dict(byp))
print('FE consequence v(g1)>=v(g0) violations:', len(viol), viol[:5])
print('ord_T < r (Kato violation candidates):', len(ordT_bad), ordT_bad[:5])
print('degenerate (v(g0)>=1):', deg, dict(byp_deg), ' v(g0)>=2:', deg2)
