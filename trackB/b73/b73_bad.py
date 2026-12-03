# B-73 N2: local complexes at BAD primes q | N, q = 1 mod p, with group-ring coefficients F_p[x]/(x^N)
# (tame inertia generator tau acts on the coefficient ring by 1+x; Frobenius lift sigma acts trivially on it).
# Predictions (log B840, written before running):
#  P1 multiplicative q: Koszul dims of (sigma_E(x)1 - 1, tau_E(x)(1+x) - 1) on E[p](x)R are (d,2d,d), d = dim H^0(Q_q,E[p]) from the Tate model.
#     -> FAILED on the first run (674, p=7, q=337: (2,4,2) vs d=1). Restated before rerun (log B841):
#  P1' Koszul dims are (dL,2dL,dL), dL = dim E(L_m)[p] = dim ker(sigma_E - 1) (Shapiro: E[p](x)R is free over <tau>).
#  P2 the Tate-model d equals d counted independently from Q_q-rational p-division points (padic roots of the division polynomial).
#  P3 p >= 5: Euler-factor residue (a_q - 1) is a unit mod p  <=>  d = 0  (all reduction types).
#  P4 p = 3, additive: d = 1 <=> Kodaira IV/IV* with c_q = 3, and then a_q - 1 = -1 is a unit (Tamagawa exception).
import cypari2, itertools, sys
pari = cypari2.Pari(); pari.allocatemem(2*10**9)
DISC = pari('e->e.disc'); TATE = pari('e->e.tate')

def rank_mod(rows, p):
    rows = [r[:] for r in rows]; rk = 0; ncol = len(rows[0]) if rows else 0
    for c in range(ncol):
        piv = next((i for i in range(rk, len(rows)) if rows[i][c] % p), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][c], p - 2, p); rows[rk] = [(v * inv) % p for v in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c] % p:
                f = rows[i][c]; rows[i] = [(a - f * b) % p for a, b in zip(rows[i], rows[rk])]
        rk += 1
    return rk

def kron(A, B): return [[a * b for a in ra for b in rb] for ra in A for rb in B]
def ident(n): return [[int(i == j) for j in range(n)] for i in range(n)]
def madd(A, B, s=1): return [[a + s * b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]

def koszul(S, T, N, p):
    n = 2 * N
    X = [[int(i == j + 1) for j in range(N)] for i in range(N)]
    onepx = madd(ident(N), X)
    A = [[v % p for v in r] for r in madd(kron(S, ident(N)), ident(n), -1)]
    B = [[v % p for v in r] for r in madd(kron(T, onepx), ident(n), -1)]
    d0 = A + B
    d1 = [[(B[i][j] if j < n else -A[i][j - n]) % p for j in range(2 * n)] for i in range(n)]
    r0 = rank_mod(d0, p); r1 = rank_mod(d1, p)
    return (n - r0, 2 * n - r0 - r1, n - r1)

def d_independent(E, p, q, prec=40):
    # number of Q_q-rational points of E[p] = p^d
    f = pari.elldivpol(E, p)
    g = pari.gcd(f, pari.deriv(f)); assert pari.poldegree(g) == 0
    roots = pari.polrootspadic(f, q, prec)
    a1, a2, a3, a4, a6 = [E[i] for i in range(5)]
    cnt = 1
    for x in roots:
        D = (a1 * x + a3) ** 2 + 4 * (x ** 3 + a2 * x ** 2 + a4 * x + a6)
        if pari.issquare(D): cnt += 2
    d = 0
    while p ** d < cnt: d += 1
    assert p ** d == cnt, (cnt, p)
    return d

def dim_ker_common(S, T, p):
    A = [[(S[i][j] - (i == j)) % p for j in range(2)] for i in range(2)]
    B = [[(T[i][j] - (i == j)) % p for j in range(2)] for i in range(2)]
    return 2 - rank_mod(A + B, p)

KOD = {4: 'IV', -4: 'IV*', 2: 'II', -2: 'II*', 3: 'III', -3: 'III*', -1: 'I0*'}
QMAX, CAP, BOX = 400, 125, 6
seen = set(); stats = {}; fails = {'P1': 0, 'P2': 0, 'P3': 0, 'P4': 0}; tot = {'P1': 0, 'P2': 0, 'P3': 0, 'P4': 0}
for ai in itertools.product(range(-1, 2), range(-1, 2), range(-1, 2), range(-BOX, BOX + 1), range(-BOX, BOX + 1)):
    ai = list(ai)
    try: E0 = pari.ellinit(ai)
    except Exception: continue
    if len(E0) == 0 or DISC(E0) == 0: continue
    gr = pari.ellglobalred(E0); Nc = int(gr[0])
    E = pari.ellchangecurve(E0, gr[1])
    for p in (3, 5, 7):
        for fa in pari.factor(Nc)[0]:
            q = int(fa)
            if q == p or q > QMAX or (q - 1) % p: continue
            key = (Nc, q, p, int(pari.ellap(E, q)))
            if key in seen: continue
            seen.add(key)
            lr = pari.elllocalred(E, q); fexp = int(lr[0]); kod = int(lr[1]); cq = int(lr[3])
            a = int(pari.ellap(E, q))
            dind = d_independent(E, p, q)
            unit = (a - 1) % p != 0
            if fexp == 1:
                typ = 'split' if a == 1 else 'nonsplit'
                v = int(pari.valuation(DISC(E), q))
                if a == 1:
                    qE = TATE(pari.ellinit(E, pari('O(%d^60)' % q)))[2]
                    w = qE / pari('%d' % q) ** v
                    c = 0 if pari('Mod(%s,%d)^%d' % (pari.truncate(w), q, (q - 1) // p)) == 1 else 1
                    S = [[1, c], [0, 1]]
                else:
                    S = [[-1, 0], [0, -1]]
                T = [[1, v % p], [0, 1]]
                dm = dim_ker_common(S, T, p)
                dL = dim_ker_common(S, ident(2), p)
                m = 0; t = q - 1
                while t % p == 0: t //= p; m += 1
                N = p
                while N * p <= CAP and N * p <= p ** m: N *= p
                h = koszul(S, T, N, p)
                tot['P1'] += 1; fails['P1'] += (h != (dL, 2 * dL, dL))
                tot['P2'] += 1; fails['P2'] += (dm != dind)
                if h != (dL, 2 * dL, dL) or dm != dind: print('MISMATCH', ai, Nc, p, q, typ, v, h, dm, dind, dL)
                sk = (typ, p, 'dQq=%d' % dind, 'dL=%d' % dL)
            else:
                dL = 0 if p >= 5 else None
                typ = 'add-' + KOD.get(kod, str(kod)); sk = (typ, p, 'c=%d' % cq, 'd=%d' % dind)
                if p == 3:
                    tot['P4'] += 1
                    pred = 1 if (kod in (4, -4) and cq == 3) else 0
                    if dind != pred or not unit: fails['P4'] += 1; print('P4 MISMATCH', ai, Nc, q, typ, cq, dind, a)
            if p >= 5:
                tot['P3'] += 1
                if unit != (dL == 0) or (fexp > 1 and dind != 0): fails['P3'] += 1; print('P3 MISMATCH', ai, Nc, p, q, typ, a, dind)
            stats[sk] = stats.get(sk, 0) + 1
for k in sorted(stats, key=str): print(k, stats[k])
for k in tot: print(k, '%d/%d match' % (tot[k] - fails[k], tot[k]))
