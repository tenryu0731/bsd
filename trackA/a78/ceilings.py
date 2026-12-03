# A-78: is the transcendence ceiling ceil(r/2) (A-42) the same mechanism as A-77's degree ceiling?
# Predictions recorded BEFORE running in log/A.md A810 (N1-N4). Exact arithmetic only.
#  N1 (100%) A-42 exponent count with height degree rho: contradiction iff n < r/rho, so n_min = ceil(r/rho).
#  N2 (100%) s primes at once (Schwarz gains add in the product formula): contradiction iff min_j n_j < r/2.
#  N3 (100%) J anti-adjoint for Omega (CM / Rosati type): eigenspaces Lagrangian, Omega(delta.,.) symmetric,
#            log (factoring through the iota-eigenspace) has rank k = ceil(r/2).  J self-adjoint: eigenspaces
#            symplectic (not isotropic).
#  N4 (95%)  alternating pencil x*Omega + y*Omega_J (J self-adjoint, k distinct eigenvalues, 2-dim blocks):
#            every choice of one line per block is a common Lagrangian (a (P^1)^k family); no eigen-half.
import random
from fractions import Fraction as F
from math import ceil

Q = (1 << 61) - 1
random.seed(78)

def matmul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) % Q for j in range(p)] for i in range(n)]
def T(A): return [list(r) for r in zip(*A)]
def rank(A):
    A = [r[:] for r in A]; rk = 0; rows, cols = len(A), len(A[0])
    for c in range(cols):
        piv = next((i for i in range(rk, rows) if A[i][c] % Q), None)
        if piv is None: continue
        A[rk], A[piv] = A[piv], A[rk]; inv = pow(A[rk][c], Q - 2, Q)
        A[rk] = [x * inv % Q for x in A[rk]]
        for i in range(rows):
            if i != rk and A[i][c] % Q:
                f = A[i][c]; A[i] = [(x - f * y) % Q for x, y in zip(A[i], A[rk])]
        rk += 1
    return rk
def inv(A):
    n = len(A); M = [A[i][:] + [int(i == j) for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = next(i for i in range(c, n) if M[i][c] % Q)
        M[c], M[piv] = M[piv], M[c]; iv = pow(M[c][c], Q - 2, Q); M[c] = [x * iv % Q for x in M[c]]
        for i in range(n):
            if i != c and M[i][c] % Q:
                f = M[i][c]; M[i] = [(x - f * y) % Q for x, y in zip(M[i], M[c])]
    return [r[n:] for r in M]
def omega(k):
    n = 2 * k; W = [[0] * n for _ in range(n)]
    for i in range(k): W[i][k + i] = 1; W[k + i][i] = Q - 1
    return W
def rand_symplectic(k):
    # product of random symplectic transvections u -> u + c*Omega(v,u) v
    n = 2 * k; W = omega(k); S = [[int(i == j) for j in range(n)] for i in range(n)]
    for _ in range(3 * n):
        v = [random.randrange(Q) for _ in range(n)]; c = random.randrange(1, Q)
        Wv = [sum(v[a] * W[a][b] for a in range(n)) % Q for b in range(n)]  # u -> Omega(v,u)
        Tm = [[(int(i == j) + c * v[i] * Wv[j]) % Q for j in range(n)] for i in range(n)]
        S = matmul(Tm, S)
    return S
def is_zero(A): return all(x % Q == 0 for r in A for x in r)
def form(W, U, V): return matmul(matmul(T(U), W), V)

# ---- N1 ----
for rho in (1, 2, 3):
    for r in range(1, 201):
        nmin = min(n for n in range(1, r + 2) if not (F(r) + F(r, n) > F(r) + rho))
        assert nmin == max(1, min(r + 1, ceil(F(r, rho)))), (rho, r, nmin)
print("N1 n_min = ceil(r/rho) for rho = 1,2,3, r <= 200: ok (the 2 in ceil(r/2) is the height degree rho)")

# ---- N2 ----
import itertools
bad = 0
for r in range(1, 61):
    for s in range(1, 5):
        for ns in itertools.combinations_with_replacement(range(1, r + 2), s) if r <= 12 else \
                  [tuple(random.randint(1, r + 1) for _ in range(s)) for _ in range(200)]:
            contradiction = max(F(r) + F(r, n) for n in ns) > F(r) + 2
            if contradiction != (min(ns) < F(r, 2)): bad += 1
print(f"N2 s primes: contradiction <=> min_j n_j < r/2 ; mismatches = {bad} (each n_p >= ceil(r/2), no joint gain)")

# ---- N3 ----
okA = okS = 0
for trial in range(20):
    k = random.randint(1, 5); n = 2 * k
    a = random.randrange(2, Q); abar = random.randrange(2, Q)
    while abar == a: abar = random.randrange(2, Q)
    t = (a + abar) % Q
    S = rand_symplectic(k); Si = inv(S); W = omega(k)
    assert is_zero([[(x - y) % Q for x, y in zip(r1, r2)] for r1, r2 in zip(form(W, S, S), W)])
    D = [[(a if (i == j and i < k) else abar if i == j else 0) for j in range(n)] for i in range(n)]
    J = matmul(matmul(S, D), Si)                         # anti-adjoint: J^T W = W Jbar
    Jbar = [[((t if i == j else 0) - J[i][j]) % Q for j in range(n)] for i in range(n)]
    assert is_zero([[(x - y) % Q for x, y in zip(r1, r2)] for r1, r2 in zip(matmul(T(J), W), matmul(W, Jbar))])
    Va = [row[:k] for row in S]; Vb = [row[k:] for row in S]   # columns = eigenvectors
    lag = is_zero(form(W, Va, Va)) and is_zero(form(W, Vb, Vb))
    delta = [[(2 * J[i][j] - (t if i == j else 0)) % Q for j in range(n)] for i in range(n)]
    Wd = matmul(T(delta), W)                              # (u,v) -> Omega(delta u, v)
    sym = is_zero([[(Wd[i][j] - Wd[j][i]) % Q for j in range(n)] for i in range(n)])
    # log: V -> Q_p^N, factors through projection to V_a, l(Ju) = a l(u)
    N = n + 1; M = [[random.randrange(Q) for _ in range(k)] for _ in range(N)]
    P = matmul([[int(i == j and i < k) for j in range(n)] for i in range(n)], Si)  # coords in V_a
    Lg = matmul(M, [row for row in P[:k]])
    equiv = is_zero([[(x - a * y) % Q for x, y in zip(r1, r2)] for r1, r2 in zip(matmul(Lg, J), Lg)])
    if lag and sym and equiv and rank(Lg) == k: okA += 1
    # self-adjoint J: eigenvalues on symplectic 2-blocks (i, k+i)
    ev = [random.randrange(2, Q) for _ in range(k)]
    D2 = [[(ev[i % k] if i == j else 0) for j in range(n)] for i in range(n)]
    J2 = matmul(matmul(S, D2), Si)
    selfadj = is_zero([[(x - y) % Q for x, y in zip(r1, r2)] for r1, r2 in zip(matmul(T(J2), W), matmul(W, J2))])
    blocks_symplectic = all(not is_zero(form(W, [[S[r][i], S[r][k + i]][:1] for r in range(n)],
                                                 [[S[r][k + i]] for r in range(n)])) for i in range(k))
    if selfadj and blocks_symplectic: okS += 1
print(f"N3 anti-adjoint J: Lagrangian eigen-halves, Omega(delta.,.) symmetric, rank log = k : {okA}/20 ;"
      f" self-adjoint J: symplectic eigen-blocks : {okS}/20")

# ---- N4 ----
ok4 = 0
for trial in range(20):
    k = random.randint(1, 5); n = 2 * k
    S = rand_symplectic(k); Si = inv(S); W = omega(k)
    ev = random.sample(range(2, 10**6), k)
    D2 = [[(ev[i % k] if i == j else 0) for j in range(n)] for i in range(n)]
    J2 = matmul(matmul(S, D2), Si); WJ = matmul(W, J2)
    alt = is_zero([[(WJ[i][j] + WJ[j][i]) % Q for j in range(n)] for i in range(n)])
    # random line in each block span(S e_i, S e_{k+i})
    cols = []
    for i in range(k):
        c1, c2 = random.randrange(Q), random.randrange(Q)
        cols.append([(c1 * S[r][i] + c2 * S[r][k + i]) % Q for r in range(n)])
    U = T(cols)
    common = is_zero(form(W, U, U)) and is_zero(form(WJ, U, U)) and rank(U) == k
    # an eigen-half of a J with ONE repeated eigenvalue pair is not a common isotropic of this pencil type
    if alt and common: ok4 += 1
print(f"N4 alternating pencil (x Omega + y Omega_J, J self-adjoint): random line per block is common Lagrangian: {ok4}/20")
