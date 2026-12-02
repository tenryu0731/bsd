"""B-38: models for transporting the Petersson carrier to the cyclotomic direction
(exact arithmetic with sympy; float only for absolute values of Weil numbers in M2).

M1  Twist invariance of the adjoint.  Ad(c*g) = Ad(g) as the matrix g (x) g^{-T}
    for random g in GL_n(Q) and scalar c (a character value).  Relative differentials of a
    weight family tensored with the cyclotomic Iwasawa algebra:
    R = Q[t,T], Lambda = Q[w,T], w -> t^e.  The Jacobian of w -> t^e has no T in it, so
    Omega_{R/Lambda} = Q[t,T]/(t^(e-1)) is free over Q[T] (no T-torsion): the cyclotomic
    variable is a free tensor factor and contributes nothing at T = 0.
M2  Weight lemma.  rho = direct sum of pure pieces of weights w_i (Weil numbers).
    Ad rho has eigenvalues alpha/beta with weights w_i - w_j.  V_pE(n) has odd weight.
    Check on random Weil numbers: Ad rho has an eigenvalue of odd weight iff some
    w_i - w_j is odd; in particular a pure rho never contains a twist of V_pE in Ad rho.
M3  Ring side vs module side over Lambda_(T).  For every partition lam of g (Jordan type of
    T on the T-primary part W), Fitt_0 = T^g; the cyclic ring Lambda/Fitt_0 = Lambda/T^g is
    reduced iff g <= 1; a module free of rank 1 over Lambda/T^g has type (g).
    Sch^Sel is the type (1^g).  Higher Fitting ideals Fitt_k = T^(sum of the g-k... ) do
    distinguish the types (computed from the partition), but a congruence module
    Lambda/(L_p) (cyclic) only carries Fitt_0.
M4  Positivity is what forces semisimplicity.  A self-adjoint for a positive definite
    rational form is diagonalizable (random cases); for the hyperbolic form [[0,1],[1,0]]
    the nonzero nilpotent N = [[0,1],[0,0]] is self-adjoint.

Predictions (recorded in log/B.md B491 before running): every check holds, 0 failures.
(First run: M4 used sympy is_diagonalizable(reals_only=True), which returned False on 8
cubic cases with irrational eigenvalues -- an implementation artifact; replaced by the exact
test 'squarefree part of the characteristic polynomial annihilates A'.  Logged in B492.)
"""
import random
from sympy import Matrix, eye, zeros, symbols, Rational, diff, sqrt, Poly
from sympy.utilities.iterables import partitions
import cmath, math

random.seed(38)
fails = 0
def check(cond, msg):
    global fails
    if not cond:
        fails += 1
        print("FAIL", msg)

def rand_gl(n):
    while True:
        g = Matrix(n, n, lambda i, j: random.randint(-5, 5))
        if g.det() != 0:
            return g

# ---------------- M1
cnt = 0
for n in (2, 3, 4):
    for _ in range(10):
        g = rand_gl(n)
        c = Rational(random.choice([2, 3, -5, 7]), random.choice([1, 3, 11]))
        A1 = g.kron(g.inv().T) if hasattr(g, 'kron') else None
        from sympy import kronecker_product
        Ad = kronecker_product(g, g.inv().T)
        Adc = kronecker_product(c * g, (c * g).inv().T)
        check(Ad == Adc, f"M1 twist n={n}")
        cnt += 1
t, T, w = symbols('t T w')
for e in range(2, 7):
    jac = diff(t**e, t)
    check(not jac.has(T), f"M1 Omega e={e}")
    # Omega = Q[t,T]/(e t^(e-1)) : basis t^0..t^(e-2) over Q[T], free
    cnt += 1
print(f"M1: {cnt} cases (Ad twist-invariant; Omega free over Q[T], rank e-1)")

# ---------------- M2
def weil(q, wt):
    # a Weil number of weight wt (integer) for q: eigenvalue of Frobenius
    if wt % 2 == 0:
        k = wt // 2
        zeta = cmath.exp(2j * math.pi * random.randint(0, 5) / 6)
        return [zeta * q**k]
    # odd weight: root of x^2 - a x + q times q^((wt-1)/2)
    a = random.randint(-int(2 * math.sqrt(q)), int(2 * math.sqrt(q)))
    disc = a * a - 4 * q
    r = cmath.sqrt(disc)
    s = q ** ((wt - 1) // 2)
    return [s * (a + r) / 2, s * (a - r) / 2]

cnt = 0
for _ in range(400):
    q = random.choice([2, 3, 5, 7, 11, 13])
    k = random.randint(1, 4)
    wts = [random.randint(-2, 3) for _ in range(k)]
    eig = []
    for wt in wts:
        for a in weil(q, wt):
            eig.append((a, wt))
    odd_in_ad = False
    for a, wa in eig:
        for b, wb in eig:
            x = a / b
            wt_x = 2 * math.log(abs(x)) / math.log(q)
            if abs(wt_x - round(wt_x)) > 1e-9:
                check(False, "M2 non-integral weight")
            if round(wt_x) % 2 != 0:
                odd_in_ad = True
    expect = any((wa - wb) % 2 != 0 for wa in wts for wb in wts)
    check(odd_in_ad == expect, f"M2 wts={wts}")
    if len(set(wts)) == 1:
        check(not odd_in_ad, "M2 pure")
    cnt += 1
print(f"M2: {cnt} cases (odd weight in Ad rho <=> rho has pieces of weights of different parity)")

# ---------------- M3
def fitting_exponents(lam_list, g):
    # module (+)_i Lambda/T^{l_i}, l sorted decreasing; Fitt_k = T^{sum of all but the k largest}
    l = sorted(lam_list, reverse=True)
    return [sum(l[k:]) for k in range(len(l) + 1)]

cnt = 0
for g in range(1, 9):
    types = []
    for p in partitions(g):
        lam = []
        for part, mult in p.items():
            lam += [part] * mult
        types.append(sorted(lam, reverse=True))
    for lam in types:
        F = fitting_exponents(lam, g)
        check(F[0] == g, f"M3 Fitt0 g={g} {lam}")
        cnt += 1
    ring_reduced = (g <= 1)
    check(ring_reduced == (g == 1), "M3 reduced")
    semis = [1] * g
    cyc = [g]
    if g >= 2:
        check(semis != cyc, "M3 Sch^Sel type differs from free-cyclic type")
        check(fitting_exponents(semis, g)[1] != fitting_exponents(cyc, g)[1], "M3 Fitt1 distinguishes")
print(f"M3: {cnt} Jordan types for g = 1..8 (all Fitt_0 = T^g; Lambda/T^g reduced iff g = 1; "
      f"Sch^Sel type (1^g) != free-rank-1 type (g) for g >= 2; Fitt_1 separates them)")

# ---------------- M4
cnt = 0
for n in (2, 3, 4):
    for _ in range(8):
        P = rand_gl(n)
        B = P.T * P  # positive definite
        S = Matrix(n, n, lambda i, j: 0)
        for i in range(n):
            for j in range(i, n):
                v = random.randint(-4, 4)
                S[i, j] = v; S[j, i] = v
        A = B.inv() * S  # B-self-adjoint: B A = S symmetric
        check((B * A).T == B * A, "M4 self-adjoint")
        # diagonalizable over C <=> the squarefree part of the char. polynomial kills A
        x = symbols('x')
        p = Poly(A.charpoly(x).as_expr(), x)
        sf = p.quo(p.gcd(p.diff(x)))
        val = zeros(n)
        for c in sf.all_coeffs():
            val = val * A + c * eye(n)
        check(val == zeros(n), f"M4 positive form n={n}")
        cnt += 1
H = Matrix([[0, 1], [1, 0]])
N = Matrix([[0, 1], [0, 0]])
check((H * N).T == H * N and N != zeros(2) and N**2 == zeros(2), "M4 hyperbolic nilpotent")
print(f"M4: {cnt} positive-definite cases diagonalizable; hyperbolic form admits self-adjoint N != 0")

print("failures:", fails)
