# B-72 N1: local complexes at q = 1 mod p with group-ring coefficients F_p[x]/(x^N), N = p^min(m,cap).
# Koszul complex of the commuting operators A = (Frob-1)(x)1 and B = 1(x)X on M = E[p] (x) R.
# Prediction (log B831): orderly (d=0) -> (0,0,0); Kato -> (d,2d,d), independent of m.
import cypari2, sys
pari = cypari2.Pari()

def rank_mod(rows, p):
    rows = [r[:] for r in rows]; rk = 0; ncol = len(rows[0]) if rows else 0
    for c in range(ncol):
        piv = None
        for i in range(rk, len(rows)):
            if rows[i][c] % p: piv = i; break
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][c], p - 2, p)
        rows[rk] = [(v * inv) % p for v in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c] % p:
                f = rows[i][c]; rows[i] = [(a - f * b) % p for a, b in zip(rows[i], rows[rk])]
        rk += 1
    return rk

def kron(A, B):
    return [[a * b for a in ra for b in rb] for ra in A for rb in B]

def ident(n): return [[int(i == j) for j in range(n)] for i in range(n)]

def koszul(F, N, p):
    Fm1 = [[(F[i][j] - (i == j)) % p for j in range(2)] for i in range(2)]
    X = [[int(i == j + 1) for j in range(N)] for i in range(N)]  # multiplication by x on basis 1,x,..,x^{N-1}
    A = kron(Fm1, ident(N)); B = kron(ident(2), X); n = 2 * N
    d0 = A + B                                   # (2n) x n : v -> (Av, Bv)
    d1 = [[(B[i][j] if j < n else -A[i][j - n]) % p for j in range(2 * n)] for i in range(n)]  # (a,b) -> Ba - Ab
    r0 = rank_mod(d0, p); r1 = rank_mod(d1, p)
    return (n - r0, 2 * n - r0 - r1, n - r1)

curves = {'11a1': [0, -1, 1, -10, -20], '37a1': [0, 0, 1, -1, 0], '389a1': [0, 1, 1, -2, 0], '5077a1': [0, 0, 1, -7, 6]}
QMAX, CAP = 3000, 125
tot = ok = 0; stats = {}
for name, ai in curves.items():
    E = pari.ellinit(ai); Nc = int(pari.ellglobalred(E)[0])
    for p in (3, 5, 7):
        for q in pari.primes([2, QMAX]):
            q = int(q)
            if (q - 1) % p or Nc % q == 0 or q == p: continue
            m = 0; t = q - 1
            while t % p == 0: t //= p; m += 1
            cyc = [int(c) for c in pari.ellgroup(E, q)]
            d = sum(1 for c in cyc if c % p == 0)
            a = int(pari.ellap(E, q))
            if d == 2: F = [[1, 0], [0, 1]]
            elif d == 1: F = [[1, 1], [0, 1]]
            else: F = [[0, (-q) % p], [1, a % p]]
            assert (d == 0) == ((q + 1 - a) % p != 0)
            N = p
            while N * p <= CAP and N * p <= p ** m: N *= p
            h = koszul(F, N, p)
            pred = (d, 2 * d, d)
            tot += 1; ok += (h == pred)
            key = (name, p, 'orderly' if d == 0 else 'Kato'); stats[key] = stats.get(key, 0) + 1
            if h != pred: print('MISMATCH', name, p, q, m, N, d, h)
for k in sorted(stats): print(k, stats[k])
print(f'N1: {ok}/{tot} match prediction (d,2d,d)')
