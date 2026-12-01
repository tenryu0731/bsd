# B-21 stage 3 analysis: one constant per curve for singles (C) and one for pairs (C'), all coefficients.
import json, glob
from collections import Counter
tot = Counter(); rows = []
for fn in sorted(glob.glob('out3/*.json')):
    r = json.load(open(fn)); p = r['p']
    res = {}
    for kind in ('single', 'pair'):
        C = None; good = bad = nz = n = 0; cases = Counter()
        for o in r[kind]:
            cases[o['case']] += 1
            if o['case'] == 'J':
                tot[kind+'_J'] += 1; tot[kind+'_Jok'] += all(v == 0 for v in o['obs'].values()); continue
            if p == 3 and kind == 'single' and o['case'] == 'S':   # x^3 = 0 in F_3[Z/3]: [x^3] not defined
                o['pred'].pop('300', None); o['obs'].pop('300', None)
            if o['case'] != 'S':
                tot[kind+'_'+o['case']] += 1
                if o['case'] == 'dep': tot['dep_nz'] += sum(1 for v in o['obs'].values() if v)
                continue
            if C is None:
                for k, v in o['pred'].items():
                    if v: C = o['obs'][k]*pow(v, -1, p) % p; break
            n += 1
            ok = all((C or 0)*o['pred'][k] % p == o['obs'][k] for k in o['pred'])
            good += ok; bad += (not ok)
            nz += sum(1 for k, v in o['obs'].items() if v and k in ('300', '201', '210', '120', '030', '021', '012', '003') or (kind == 'single' and k == '201' and v))
            tot[kind+'_coef'] += len(o['pred']); tot[kind+'_coefnz'] += sum(1 for v in o['obs'].values() if v)
        tot[kind+'_n'] += n; tot[kind+'_ok'] += good; tot[kind+'_bad'] += bad
        res[kind] = (C, n, good, bad)
    ratio = None
    if res['single'][0] and res['pair'][0]: ratio = res['pair'][0]*pow(res['single'][0], -1, p) % p
    tot['ratio_'+str((ratio - p) if ratio and ratio > p//2 else ratio)] += 1
    rows.append((fn.split('/')[-1], p, r['T'], res['single'], res['pair'], 'C\'/C', ratio))
for row in rows: print(*row)
print(dict(tot))
