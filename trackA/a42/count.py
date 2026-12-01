# A-42 (e): exponent bookkeeping for the interpolation-determinant proof of n >= ceil(r/2)
# (review/A-42-interpolation.md). Exact rational arithmetic only; nothing transcendental is "verified" here.
#
# Predictions recorded BEFORE running (log/A.md A451):
#  (P1) with the exponents of A-42 §2 (T0 = 1, L = (T1+1)^r, S = c*T1, RHS terms T1*S, S^2, T1^2, log L),
#       the inequality  c_n L^{1+1/n} <= C L T1^2  fails for large T1  iff  n < r/2, for every r <= 200.   (100%)
#  (P2) letting T0 = L^a grow (basis height per section ~ T1^2/T0 after the translation trick of §2.4) never
#       beats a = 0: the optimum of max(a + 2/r, b + 1/r, 2b - a) on a + r b = 1, a >= 0 is 2/r at a = 0.  (95%)
#  (P3) the minimal total degree M_n(L) of L distinct monomials in n variables satisfies
#       M_n(L) >= (n/(n+1)) (n!)^{1/n} L^{1+1/n} - O(L)  and the ratio tends to that constant.            (95%)
#  NOTE (after first run): the test slack 2L was too tight for n = 5 (deficit ~ (n/2) L); slack set to n L.
from fractions import Fraction as F
from math import comb, ceil, factorial

# ---- (P1) exponents: LHS exponent of T1 is r + r/n, RHS is r + 2 (all three height terms are T1^2) ----
print("(P1) contradiction for large T1  <=>  r + r/n > r + 2  <=>  n < r/2")
bad = []
for r in range(1, 201):
    for n in range(1, r + 2):          # n = dim of the p-adic closure, 1 <= n <= r+1
        lhs = F(r) + F(r, n)
        rhs = F(r) + 2
        contradiction = lhs > rhs
        if contradiction != (F(n) < F(r, 2)):
            bad.append((r, n))
    nmin = min(n for n in range(1, r + 2) if not (F(r) + F(r, n) > F(r) + 2))
    assert nmin == max(1, ceil(F(r, 2))), (r, nmin)
print("  mismatches:", bad, "; n_min = max(1, ceil(r/2)) for r = 1..200: ok")

# ---- (P2) general T0 = L^a with refined basis height T1^2/T0 (per section) ----
print("(P2) optimise max(a + 2/r, b + 1/r, 2b - a) on a + r b = 1, a in [0,1] (grid 1/27720)")
for r in range(1, 13):
    best = None
    for k in range(27721):
        a = F(k, 27720); b = (1 - a) / r
        e = max(a + F(2, r), b + F(1, r), 2 * b - a)
        if best is None or e < best[0]: best = (e, a)
    assert best == (F(2, r), 0), (r, best)
    # same with the cruder basis height T1^2 (A-38's '2b')
    best2 = min(max(F(k, 27720) + F(2, r), (1 - F(k, 27720)) / r + F(1, r), 2 * (1 - F(k, 27720)) / r) for k in range(27721))
    assert best2 == F(2, r)
print("  optimum 2/r at a = 0 for r = 1..12 (both basis-height versions): ok  -> n >= r/2, no gain from T0 -> infinity")

# ---- zero-estimate constant: S0 with (S0+1)^r > (r+1)! (T0+2) T1^r, T0 = 1 ----
print("(Z) S = (r+1)*S0 with (S0+1)^r > 3 (r+1)! T1^r : S/T1 -> (r+1)(3(r+1)!)^{1/r}")
for r in [2, 3, 5, 8]:
    T1 = 1000
    S0 = 0
    while (S0 + 1) ** r <= 3 * factorial(r + 1) * T1 ** r: S0 += 1
    print(f"  r={r}: S0/T1 = {S0/T1:.3f}, S/T1 = {(r+1)*S0/T1:.3f}, predicted {(r+1)*(3*factorial(r+1))**(1/r):.3f}")

# ---- (P3) minimal total degree of L distinct monomials in n variables ----
def M(n, L):
    tot, D = 0, 0
    while L > 0:
        cnt = comb(D + n - 1, n - 1)       # monomials of exact degree D
        take = min(cnt, L); tot += take * D; L -= take; D += 1
    return tot
print("(P3) M_n(L) / L^{1+1/n}  vs  (n/(n+1)) (n!)^{1/n}")
for n in [1, 2, 3, 5]:
    c = n / (n + 1) * factorial(n) ** (1 / n)
    row = [M(n, L) / L ** (1 + 1 / n) for L in (10**3, 10**5, 10**6)]
    assert all(M(n, L) >= c * L ** (1 + 1 / n) - n * L for L in (10**3, 10**4, 10**5, 10**6)), n
    print(f"  n={n}: " + ", ".join(f"{x:.4f}" for x in row) + f"  -> {c:.4f}")

# ---- table: A-36 (weight 2) vs A-42 (unconditional, this proof) ----
print("(T) r | A-36 n>= | A-42 n>= | corank h_p (ordinary) <= | corank h_alpha (supersingular) <=")
for r in list(range(1, 13)) + [20, 50, 100]:
    n36 = ceil(F(r * (r + 1), 3 * r + 2)); n42 = max(1, ceil(F(r, 2)))
    print(f"  {r:3d} | {n36:3d} | {n42:3d} | {r + 1 - n42:3d} | {r - n42:3d}")
