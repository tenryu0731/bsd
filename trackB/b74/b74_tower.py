# B-74 N1: does the reduction type at p change inside the cyclotomic Z_p-tower (first layers K_1, K_2)?
# Predictions (log B850, recorded before running):
#  (a) p = 5, 7: no curve additive at p becomes semistable over K_1 (100%).
#  (b) p = 3: some curve additive at 3 becomes good over K_1 = Q(zeta_9)^+ (70%).
#  (c) p = 2: some curve additive at 2 becomes semistable over K_1 = Q(sqrt 2) (70%).
# Also recorded (not predicted): over the new good-reduction layer, a_P mod p (anomalous or not; residue field F_p).
import cypari2, itertools, sys, collections
pari = cypari2.Pari(); pari.allocatemem(2*10**9)

def layer(p, n):
    # K_n = degree p^n layer of the cyclotomic Z_p-extension (p = 2: Q(zeta_{2^{n+2}})^+)
    if p == 2:
        m = 2**(n+2); f = pari('factor(charpoly(Mod(x+x^(%d-1), polcyclo(%d))))[1,1]' % (m, m))
        return pari.polredabs(f)
    P = pari('polsubcyclo(%d,%d)' % (p**(n+1), p**n))
    return pari.polredabs(P)

def run(p, nmax, box):
    fields = []
    for n in range(1, nmax+1):
        nf = pari.nfinit(layer(p, n)); pr = pari.idealprimedec(nf, p)
        assert len(pr) == 1 and int(pr[0][2]) == p**n and int(pr[0][3]) == 1, (p, n)
        fields.append((n, nf, pr[0]))
    stats = collections.Counter(); examples = []
    a1r, a2r, a3r, a4r, a6r = box
    for a in itertools.product(a1r, a2r, a3r, a4r, a6r):
        E = pari.ellinit(list(a))
        if len(E) == 0: continue
        lr = pari.elllocalred(E, p); f = int(lr[0])
        if f < 2: continue
        stats['additive'] += 1
        row = [str(lr[1])]
        for n, nf, pr in fields:
            En = pari.ellinit(list(a), nf)
            lrn = pari.elllocalred(En, pr); fn = int(lrn[0])
            if fn == 0:
                ap = int(pari.ellap(En, pr)); tag = 'good,ap=%d,%s' % (ap, 'anom' if (ap - 1) % p == 0 else ('ss' if ap % p == 0 else 'ord'))
            elif fn == 1: tag = 'mult'
            else: tag = 'add(kod=%s)' % lrn[1]
            row.append(tag)
            stats[(n, tag.split(',')[0].split('(')[0])] += 1
        if any(not t.startswith('add') for t in row[1:]):
            stats['changes'] += 1; stats[('kodQ', row[0])] += 1
            stats[('kinds',) + tuple(t.split(',')[-1] if t.startswith('good') else t.split('(')[0] for t in row[1:])] += 1
            if len(examples) < 12: examples.append((a, row))
    return stats, examples

if __name__ == '__main__':
    R = range
    cfg = {5: (1, [[0], [0], [0], R(-30, 31, 5), R(-60, 61, 5)]),
           7: (1, [[0], [0], [0], R(-49, 50, 7), R(-98, 99, 7)]),
           3: (2, [[0, 1], [-1, 0, 1], [0, 1], R(-9, 10), R(-27, 28)]),
           2: (2, [[0, 1], [-1, 0, 1], [0, 1], R(-8, 9), R(-8, 9)])}
    for p in [int(x) for x in sys.argv[1:]] or [5, 7, 3, 2]:
        nmax, box = cfg[p]
        st, ex = run(p, nmax, box)
        print('p =', p, dict(st)); [print('  ', a, r) for a, r in ex]; sys.stdout.flush()
