"""H-40: virtual dimensions in worlds that break premises of Lemma Gamma-D.
Bookkeeping checks only (no new theorems). Formulas used:
  chi(W) = h0(W) - h0(W*(1)) + t_W - d+(W)   (Bloch-Kato / Fontaine-Perrin-Riou, memory-based)
  trianguline (Pottharst, memory-based): chi = rk F+ - d+
"""
from fractions import Fraction
from itertools import product
import random

def mobius(n):
    r, m, p = 1, n, 2
    while p * p <= m:
        if m % p == 0:
            m //= p
            if m % p == 0:
                return 0
            r = -r
        p += 1
    if m > 1:
        r = -r
    return r

def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]

def lie_char(n, a, b):
    """character of free Lie algebra degree n on 2-dim V at diag(a,b) (Witt/Brandt)."""
    return Fraction(sum(mobius(d) * (a ** d + b ** d) ** (n // d) for d in divisors(n)), n)

def lie_hodge(n):
    """multiset of (p,q): V has (-1,0),(0,-1). Use torus character in x,y: monomials x^i y^(n-i)."""
    # multiplicity of x^i y^(n-i) in Lie_n: necklace count via Mobius on bidegree
    from math import comb
    res = {}
    for i in range(n + 1):
        j = n - i
        s = 0
        for d in divisors(n):
            if i % d == 0 and j % d == 0:
                s += mobius(d) * comb(n // d, i // d)
        res[(-i, -j)] = Fraction(s, n)
    return res

print("== A. Chabauty-Kim: graded pieces of Lie(pi_1(E - O)) = free Lie on V_pE")
rows = []
for n in range(1, 9):
    dim = lie_char(n, 1, 1)
    trc = lie_char(n, 1, -1)          # complex conjugation acts on V with eigenvalues +1,-1
    dplus = (dim + trc) / 2
    hod = lie_hodge(n)
    assert sum(hod.values()) == dim
    t = sum(m for (p, q), m in hod.items() if p < 0)
    h0 = 0
    h0dual = 1 if n == 2 else 0       # Lie_2 = Q_p(1), dual(1) = Q_p
    chi = h0 - h0dual + t - dplus
    loc = t                            # dim H^1_f(Q_p, W) = t_W + h0 local (0 here)
    rows.append((n, int(dim), int(dplus), int(t), int(chi), int(loc)))
    print(f"n={n} weight=-{n} dim={dim} d+={dplus} t={t} chi={chi} (=d- for n>=3: {dim-dplus}) loc={loc}")
print("chi>0 only for weight <= -3 (Gamma-forced, type (a)); weight -1 piece chi=0, weight -2 chi=0")
print("-- n_min(R): least depth n with R + sum_{k=3..n} chi_k < sum_{k=1..n} loc_k (global Selmer bound assuming Jannsen for k>=3)")
for R in range(0, 7):
    for n in range(1, 9):
        glob = R + sum(r[4] for r in rows if 3 <= r[0] <= n)
        loc = sum(r[5] for r in rows if r[0] <= n)
        if glob < loc:
            print(f"R={R}: n_min={n} (global {glob} < local {loc})")
            break
print("input is the Selmer corank R (type (b)); ord never enters")

print("\n== B. Galatius-Venkatesh: chi(ad0) = t - d+ ; ell0 = -chi")
def ad0_chi_GLn_Q(n, signs):
    # Hodge-Tate weights regular -> t = n(n-1)/2 ; c = diag(signs)
    t = n * (n - 1) // 2
    dplus = sum(1 for i in range(n) for j in range(n) if i != j and signs[i] * signs[j] == 1) + (n - 1)
    return t - dplus
for n, s in [(2, (1, -1)), (3, (1, -1, 1)), (4, (1, -1, 1, -1)), (2, (1, 1))]:
    print(f"GL{n}/Q c={s}: chi(ad0)={ad0_chi_GLn_Q(n, s)}")
# GL2 over imaginary quadratic K: t = 2*1, complex place d+ = dim ad0 = 3
print("GL2/K imag quad: chi(ad0) =", 2 * 1 - 3)
print("odd GL2/Q: ell0 = 0 (derived ring classical); excess when ell0>0 is H^1_mot(ad0*(1)), weight -2 edge: type (a), never V_pE")

print("\n== C. trianguline / Greenberg Selmer: chi = rk F+ - d+ (2-dim)")
for parity, dplus in [("odd", 1), ("even c=+1", 2), ("even c=-1", 0)]:
    print(parity, {rk: rk - dplus for rk in (0, 1, 2)})
print("nonzero only when local rank != d+: excess is the local discrepancy (row 15 of X-40, trivial-zero type), or even reps (non-geometric, no L)")

print("\n== D. geometric base P^1: deg L = -chi(P^1, j_*V) vs b2 - 2 - sum(m_v - 1) (Grothendieck-Ogg-Shafarevich vs Shioda-Tate)")
kod = {"I": None, "II": (1, 2, 2), "III": (2, 3, 2), "IV": (3, 4, 2), "I0*": (5, 6, 2),
       "IV*": (7, 8, 2), "III*": (8, 9, 2), "II*": (9, 10, 2)}  # (m_v, e_v, f_v) tame
random.seed(40)
bad = 0; tested = 0
for _ in range(20000):
    fibers = []
    e = 0
    while e < 36:
        k = random.choice(list(kod))
        if k == "I":
            nn = random.randint(1, 9); fibers.append((nn, nn, 1)); e += nn
        else:
            fibers.append(kod[k]); e += kod[k][1]
    if e % 12:
        continue
    tested += 1
    b2 = e - 2
    h1_ST = b2 - 2 - sum(m - 1 for m, _, _ in fibers)
    degL = sum(f for _, _, f in fibers) - 4
    if h1_ST != degL:
        bad += 1
print(f"configurations with 12|e: {tested}, mismatches: {bad}")
print("rational (12 I1): h1 =", 12 - 4, " = rank 8 (rho = b2)")
print("K3 (24 I1): h1 =", 24 - 4, "; rank = rho - 2 <= 18; excess b2 - rho >= 2 p_g = 2 (transcendental)")
print("=> positive virtual dimension lives on the geometric H^1 of the base; ord = mult. of eigenvalue q (F_q) / rank cut by (1,1) classes (C). Q-analogue = O2")
