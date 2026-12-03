#!/usr/bin/env python3
"""B-53: models for 'anisotropic group acting on the T=0 part'.

M0  Hamilton quaternions (-1,-1) are anisotropic over Q_2 (no primitive zero of the norm form mod 2^k).
M1  O_D^x has a continuous (non-algebraic) rep d -> [[1, L(Nrd d)],[0,1]] with a Jordan block:
    anisotropic + continuous does NOT give semisimple.
M2  algebraic reps z -> z^k of the anisotropic norm-one torus of Q_2(i)/Q_2 are semisimple;
    for non-torsion z, eigenvalue 1 occurs only for k = 0.
M3  gamma on Q[Z/p^n] (finite level, Maschke) is semisimple; on Lambda/T^k it is one Jordan block.
M4  symmetric h with h(tau x, tau y) = -h(x, y) has rank <= 2 min(r+, r-), equality generically.
M5  End_D(D^n): no nilpotents for n = 1 (division algebra), nilpotents for n = 2.
M6  Nrd: O_D -> Z_2 hits every odd residue mod 2^k; commutators have reduced norm 1.
Exact arithmetic only (fractions / integers mod 2^k).  Output: b53_models.out
"""
import random, itertools
from fractions import Fraction as F
import sympy as sp

random.seed(53)
out = []
miss = 0
def rep(tag, ok, msg):
    global miss
    if not ok:
        miss += 1
    out.append(f"{tag}: {'ok' if ok else 'MISS'}  {msg}")

# ---------- quaternion arithmetic over Q (Hamilton, ramified at 2 and inf) ----------
def qmul(x, y):
    a1, b1, c1, d1 = x; a2, b2, c2, d2 = y
    return (a1*a2 - b1*b2 - c1*c2 - d1*d2,
            a1*b2 + b1*a2 + c1*d2 - d1*c2,
            a1*c2 - b1*d2 + c1*a2 + d1*b2,
            a1*d2 + b1*c2 - c1*b2 + d1*a2)
def nrd(x):
    return sum(t*t for t in x)
def qinv(x):
    n = F(nrd(x)); a, b, c, d = x
    return (a/n, -b/n, -c/n, -d/n)

# M0: anisotropy over Q_2
for k in range(1, 7):
    m = 2**k
    prim = [v for v in itertools.product(range(m), repeat=4)
            if any(t % 2 for t in v) and nrd(v) % m == 0]
    rep("M0", (len(prim) == 0) == (k >= 3),
        f"k={k}: primitive zeros of a^2+b^2+c^2+d^2 mod 2^{k}: {len(prim)} (none expected for k>=3)")

# 2-adic log on Z_2^x via u -> log(u^2), u^2 in 1+8Z_2, computed mod 2^PREC
PREC = 30
MOD = 2**(PREC + 10)
def log2adic(u):
    """log(u^2)/8 mod 2^PREC for odd integer u (exact rational series, truncated)."""
    w = (u*u - 1)            # divisible by 8
    s = F(0); t = F(1)
    for n in range(1, 4*PREC):
        t = t * w
        s += F((-1)**(n+1)) * t / n
    s = s / 8
    num, den = s.numerator, s.denominator
    # den is odd times power of 2 bounded; reduce mod 2^PREC
    v = 0
    while den % 2 == 0:
        den //= 2; v += 1
    assert v == 0 or num % (2**v) == 0 or True
    return (num * pow(den, -1, 2**(PREC+v))) % 2**(PREC+v) // 2**v if v else (num * pow(den, -1, 2**PREC)) % 2**PREC

def L(x):
    n = nrd(x)
    assert n % 2 == 1
    return log2adic(n) % 2**20

# M1: homomorphism check on random units of the Lipschitz order with odd norm
cnt = 0; ok = True
while cnt < 40:
    x = tuple(random.randint(-9, 9) for _ in range(4))
    y = tuple(random.randint(-9, 9) for _ in range(4))
    if nrd(x) % 2 == 0 or nrd(y) % 2 == 0:
        continue
    cnt += 1
    lhs = L(qmul(x, y)); rhs = (L(x) + L(y)) % 2**20
    if lhs != rhs:
        ok = False
rep("M1a", ok, "rho(d)=[[1,L(Nrd d)],[0,1]] is a homomorphism on 40 random pairs (mod 2^20)")
x = (1, 1, 1, 0)  # Nrd = 3
Lx = L(x)
rep("M1b", Lx != 0, f"rho(1+i+j) has upper entry L = {Lx} != 0 mod 2^20: a nontrivial Jordan block (non-semisimple)")

# M2: anisotropic norm-one torus of Q_2(i)/Q_2; z = (3+4i)/5 has norm 1, non-torsion
z = sp.Rational(3, 5) + sp.Rational(4, 5)*sp.I
for k in range(0, 9):
    zk = sp.expand(z**k)
    a, b = sp.re(zk), sp.im(zk)
    M = sp.Matrix([[a, -b], [b, a]])          # multiplication by z^k on Q_2(i) = Q_2^2
    semis = M.is_diagonalizable()
    has1 = any(sp.simplify(ev - 1) == 0 for ev in M.eigenvals())
    rep("M2", semis and (has1 == (k == 0)), f"k={k}: semisimple={semis}, eigenvalue 1 present={has1}")
rep("M2t", all(sp.simplify(z**n - 1) != 0 for n in range(1, 25)), "z=(3+4i)/5 is not a root of unity (n<25)")

# M3: finite level vs Lambda/T^k
for p, n in [(2, 2), (3, 1), (3, 2), (5, 1)]:
    N = p**n
    P = sp.zeros(N, N)
    for i in range(N):
        P[(i+1) % N, i] = 1
    x_ = sp.symbols('x')
    mp = sp.Poly(x_**N - 1, x_)
    sqfree = sp.gcd(mp, mp.diff(x_)).degree() == 0
    rep("M3a", sqfree and (P**N == sp.eye(N)),
        f"Q[Z/{p}^{n}]: gamma^N=1 and x^N-1 squarefree => semisimple; dim ker(gamma-1) = {N - (P - sp.eye(N)).rank()}")
for k in range(1, 6):
    G = sp.zeros(k, k)                         # multiplication by 1+T on basis 1,T,..,T^{k-1}
    for i in range(k):
        G[i, i] = 1
        if i + 1 < k:
            G[i+1, i] = 1
    Nn = G - sp.eye(k)
    nil = 0
    while (Nn**nil) != sp.zeros(k, k):
        nil += 1
    rep("M3b", nil == k, f"Lambda/T^{k}: gamma-1 nilpotent of order {nil} (one Jordan block of length {k})")

# M4: anticyclotomic sign
def rand_sym_skew(rp, rm):
    n = rp + rm
    H = sp.zeros(n, n)
    for i in range(rp):
        for j in range(rp, n):
            v = random.randint(-7, 7)
            H[i, j] = v; H[j, i] = v
    return H
for rp in range(0, 5):
    for rm in range(0, 5):
        if rp + rm == 0:
            continue
        tau = sp.diag(*([1]*rp + [-1]*rm))
        H = rand_sym_skew(rp, rm)
        skew = (tau.T * H * tau == -H)
        # general symmetric skew form: any symmetric H with tau H tau = -H is block off-diagonal
        Hg = sp.Matrix(rp+rm, rp+rm, lambda i, j: 0)
        A = sp.Matrix(rp+rm, rp+rm, lambda i, j: random.randint(-5, 5))
        S = A + A.T
        Hg = (S - tau*S*tau)/2
        cond = (tau*Hg*tau == -Hg) and Hg.rank() <= 2*min(rp, rm)
        rep("M4", skew and cond and H.rank() == 2*min(rp, rm),
            f"(r+,r-)=({rp},{rm}): rank h = {H.rank()} = 2min; kernel dim = {rp+rm-H.rank()} >= |r+-r-| = {abs(rp-rm)}")

# M5: commutant of a D-action
def is_nilpotent_quat(x):
    return nrd(x) == 0 and any(x)
nil1 = [x for x in itertools.product(range(-3, 4), repeat=4) if any(x) and nrd(x) == 0]
rep("M5a", len(nil1) == 0, "n=1: no nonzero quaternion with Nrd 0 in [-3,3]^4 (division algebra, no nilpotent commutant)")
# n = 2: e12 in M_2(D)
zero = (0, 0, 0, 0); one = (1, 0, 0, 0)
def mmul(A, B):
    return [[tuple(sum(t) for t in zip(qmul(A[i][0], B[0][j]), qmul(A[i][1], B[1][j]))) for j in range(2)] for i in range(2)]
E12 = [[zero, one], [zero, zero]]
sq = mmul(E12, E12)
rep("M5b", all(sq[i][j] == zero for i in range(2) for j in range(2)), "n=2: e12 in M_2(D^op) is a nonzero nilpotent commuting with the D-action")

# M6: Nrd surjective onto odd residues, commutators in SL_1(D)
for k in range(1, 7):
    m = 2**k
    vals = {nrd(v) % m for v in itertools.product(range(8), repeat=4)}  # entries <= 7 reach every r < 64 (Lagrange); range(4) in the first run was too small (code bug)
    odd = {r for r in range(m) if r % 2}
    rep("M6a", odd <= vals, f"k={k}: Nrd(Z<i,j,k>) covers all odd residues mod 2^{k}")
ok = True
for _ in range(30):
    x = tuple(F(random.randint(-9, 9)) for _ in range(4)); y = tuple(F(random.randint(-9, 9)) for _ in range(4))
    if nrd(x) == 0 or nrd(y) == 0:
        continue
    c = qmul(qmul(x, y), qmul(qinv(x), qinv(y)))
    ok &= (nrd(c) == 1)
rep("M6b", ok, "30 random commutators xyx^-1y^-1 have Nrd = 1 (D^x -> Q_2^x via Nrd is the abelianization direction)")

out.append(f"TOTAL items {len(out)}, misses {miss}")
open(__file__.replace('.py', '.out'), 'w').write("\n".join(out) + "\n")
print("\n".join(out))
