"""B-37: models for the Sen-direction litmus (exact arithmetic, sympy).

M1  Gamma-representations.  W = Q^n with gamma acting by a unipotent U (random Jordan type,
    hidden by a random rational change of basis).  Sen operator Theta = log(U)/c with
    c = log chi(gamma) != 0 (a formal nonzero constant; Theta is nilpotent).
    Check: rank Theta^k = rank (U-1)^k for all k, i.e. the Jordan type of the Sen operator
    equals the Jordan type of gamma-1.  Hence  W Hodge-Tate <=> W de Rham <=> Theta = 0
    <=> U = 1  ("H is a restatement", principle 38 (2)).
M2  Sen data of the coefficient family do not see the Jordan type of T on cohomology.
    Coefficient family V_A = V (x) A(kappa^-1), V with Sen weights {0,1}:
    Theta_A = diag(0,1) (x) 1 - l(T) Id, with l(T) = log(1+T)/c  -- independent of the
    global data.  Torsion module X = Q[T]^r / M(T), M(T) = T (H + T G) with H of rank s
    (the "height" matrix) and G random.  Check: Jordan type of T on X at T=0 is
    (1^s, 2^(r-s)) (computed from the Smith form over Q[T]_(T) via ranks of the
    presentation mod T^k), while Theta_A is the same matrix in every case.
M3  Eigencurve-type local model.  O = Q[[t]], weight w = t^e (ramified weight map, e=2).
    Two families of Sen operators over O with the same Sen polynomial X(X - w):
    Theta_a = diag(0, t^2), Theta_b = [[0, t], [0, t^2]].  On the fibre O/(w) = Q[t]/t^2:
    Theta_a = 0 (fibre Hodge-Tate), Theta_b nonzero nilpotent (fibre not Hodge-Tate).
    So the Sen polynomial (the weight direction) does not decide the Jordan type of the
    Sen operator on the fibre; and the Hecke-type operator t on the fibre Q[t]/t^e has one
    Jordan block of length e in both cases.

M4  Relative differentials of a smooth point.  R = Q[[t]] (DVR), Lambda_W = Q[[w]], w = t^e.
    Omega_{R/Lambda_W} = R/(e t^(e-1)) = Q[t]/t^(e-1) (adjoint-Selmer side under R = T).
    Check for e = 2..6: w acts by 0 on Omega, i.e. as a Lambda_W-module Omega is
    semisimple ((Lambda_W/w)^(e-1)), although the fibre R/(w) = Q[t]/t^e is non-reduced.

Predictions (recorded in log/B.md B481 before running): every check holds, 0 failures.
"""
import random
from sympy import Matrix, Rational, eye, zeros, symbols, diag, expand, Poly, simplify

random.seed(37)
T, t, X, c = symbols('T t X c')


def jordan_unipotent(lengths):
    n = sum(lengths)
    U = eye(n)
    pos = 0
    for k in lengths:
        for i in range(k - 1):
            U[pos + i, pos + i + 1] = 1
        pos += k
    return U


def rand_invertible(n):
    while True:
        P = Matrix(n, n, lambda i, j: Rational(random.randint(-3, 3), random.randint(1, 2)))
        if P.det() != 0:
            return P


def mat_log_unipotent(U):
    n = U.shape[0]
    Nn = U - eye(n)
    L = zeros(n, n)
    Pk = eye(n)
    for k in range(1, n + 1):
        Pk = Pk * Nn
        L += Rational((-1) ** (k + 1), k) * Pk
    return L


def ranks_of_powers(A):
    n = A.shape[0]
    out = []
    P = eye(n)
    for k in range(1, n + 1):
        P = P * A
        out.append(P.rank())
    return out


fails = 0
# ---------------- M1
m1 = 0
for trial in range(30):
    lengths = [random.randint(1, 4) for _ in range(random.randint(1, 3))]
    n = sum(lengths)
    P = rand_invertible(n)
    U = P * jordan_unipotent(lengths) * P.inv()
    Theta = mat_log_unipotent(U) / c
    rT = ranks_of_powers(Theta.subs(c, 1))  # c != 0 is a scalar, ranks unchanged
    rU = ranks_of_powers(U - eye(n))
    ok = (rT == rU) and ((Theta == zeros(n, n)) == (U == eye(n)))
    m1 += 1
    if not ok:
        fails += 1
        print("M1 FAIL", lengths)
print(f"M1: {m1} cases, Jordan type of Sen operator == Jordan type of gamma-1")


# ---------------- M2
def jordan_type_at_0(M, r, kmax=4):
    """Jordan type of T acting on (Q[T]/(T^kmax))^r / M  localised at T (M has entries in Q[T]).
    dim_Q X/T^k X for k=1..kmax via ranks: X/T^k = Q[T]^r/(M, T^k)."""
    dims = []
    for k in range(1, kmax + 1):
        # basis of Q[T]^r / T^k : r*k coordinates (coefficient of T^j in component i)
        rows = []
        for col in range(r):
            for j in range(k):
                # image of T^j * e_col under M : column col of M times T^j
                vec = [0] * (r * k)
                for i in range(r):
                    p = Poly(expand(M[i, col] * T ** j), T)
                    for (deg,), coeff in p.terms():
                        if deg < k:
                            vec[i * k + deg] += coeff
                rows.append(vec)
        rk = Matrix(rows).rank() if rows else 0
        dims.append(r * k - rk)
    # number of blocks of length >= k is dims[k-1] - dims[k-2]
    ge = [dims[0]] + [dims[k] - dims[k - 1] for k in range(1, kmax)]
    typ = []
    for k in range(1, kmax + 1):
        nk = ge[k - 1] - (ge[k] if k < kmax else 0)
        typ += [k] * nk
    return sorted(typ, reverse=True)


m2 = 0
Theta_A = diag(0, 1) - (T / c) * eye(2)  # leading term of l(T); same in every case
for trial in range(24):
    r = random.randint(1, 4)
    s = random.randint(0, r)
    A = Matrix(r, s, lambda i, j: random.randint(-3, 3))
    B = Matrix(s, r, lambda i, j: random.randint(-3, 3))
    H = A * B if s > 0 else zeros(r, r)
    s_true = H.rank()
    G = Matrix(r, r, lambda i, j: random.randint(-3, 3))
    M = T * (H + T * G)
    typ = jordan_type_at_0(M, r)
    # expected: s_true blocks of length 1, and for the rest length 2 when the reduced
    # matrix of G on ker H (mod im H) is invertible -- check that condition exactly
    Kh = H.nullspace()
    Kt = H.T.nullspace()
    if Kh:
        Gred = Matrix.hstack(*Kt).T * G * Matrix.hstack(*Kh)
        generic = Gred.det() != 0
    else:
        generic = True
    expect = sorted([2] * (r - s_true) + [1] * s_true, reverse=True)
    m2 += 1
    if generic and typ != expect:
        fails += 1
        print("M2 FAIL", r, s_true, typ, expect)
    if not generic:
        print("M2 non-generic G (longer blocks allowed):", r, s_true, typ)
print(f"M2: {m2} cases, Jordan type (1^s,2^(r-s)) with the same Theta_A = {Theta_A.tolist()}")

# ---------------- M3
w = t ** 2
Ta = Matrix([[0, 0], [0, t ** 2]])
Tb = Matrix([[0, t], [0, t ** 2]])
for name, Th in (("a", Ta), ("b", Tb)):
    cp = expand((X * eye(2) - Th).det())
    assert expand(cp - X * (X - w)) == 0, name
fib_a = Ta.applyfunc(lambda e: expand(e).subs(t ** 2, 0))
fib_b = Tb.applyfunc(lambda e: expand(e).subs(t ** 2, 0))
ok3 = (fib_a == zeros(2, 2)) and (fib_b != zeros(2, 2)) and ((fib_b * fib_b).applyfunc(lambda e: expand(e).subs(t ** 2, 0)) == zeros(2, 2))
if not ok3:
    fails += 1
    print("M3 FAIL")
# Hecke-type operator t on fibre Q[t]/t^2 : one Jordan block of length 2
Nt = Matrix([[0, 0], [1, 0]])  # multiplication by t in basis (1, t)
ok3b = (Nt != zeros(2, 2)) and (Nt * Nt == zeros(2, 2))
if not ok3b:
    fails += 1
print("M3: same Sen polynomial X(X-t^2); fibre Theta_a = 0, Theta_b =", fib_b.tolist(),
      "; t on fibre: one block of length 2")
# ---------------- M4
for e in range(2, 7):
    n = e - 1  # Omega = Q[t]/t^(e-1), basis 1..t^(e-2)
    # multiplication by w = t^e on Q[t]/t^(e-1): t^j -> t^(j+e) = 0 since j+e >= e-1
    Mw = zeros(n, n)
    for j in range(n):
        if j + e < n:
            Mw[j + e, j] = 1
    if Mw != zeros(n, n):
        fails += 1
        print("M4 FAIL", e)
print("M4: e=2..6, w acts by 0 on Omega_{R/Lambda_W} = Q[t]/t^(e-1) (no Jordan block of w)")
print("failures:", fails)
