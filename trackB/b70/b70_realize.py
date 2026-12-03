#!/usr/bin/env python3
"""B-70: finite-dimensional models of "(M) => O2".

Checks (exact arithmetic, Fractions, no external packages):
 R1  companion matrix of P (the operator built from L alone) has dim ker(C - 1) = 1 whenever P(1) = 0
     (principle 1: the canonical realization is cyclic).
 R2  realization lemma: for every partition lam of k = ord_{t=1} P, the block matrix
     J_lam(1) (+) companion(Q) has characteristic polynomial P and dim ker = len(lam);
     hence every m with 1 <= m <= k is dim ker of some operator with char poly P.
 R3  conversely, for random integer matrices A with P_A(1) = 0: 1 <= dim ker(A - 1) <= ord_{t=1} P_A,
     with equality to ord iff A is semisimple at 1 (rank(A-1) = rank((A-1)^2)).
Predictions (B810): R1 all, R2 all, R3 all (theorems; the script only guards against slips).
"""
import random, itertools
from fractions import Fraction as F

def polymul(a, b):
    r = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i+j] += x*y
    return r

def charpoly(M):  # det(x I - M), coefficients low->high, Faddeev-LeVerrier
    n = len(M)
    I = [[F(int(i == j)) for j in range(n)] for i in range(n)]
    c = [F(0)]*(n+1); c[n] = F(1)
    Mk = [[F(0)]*n for _ in range(n)]
    for k in range(1, n+1):
        # Mk = M*(Mk_prev + c_{n-k+1} I)
        prev = [[Mk[i][j] + c[n-k+1]*I[i][j] for j in range(n)] for i in range(n)]
        Mk = [[sum(M[i][l]*prev[l][j] for l in range(n)) for j in range(n)] for i in range(n)]
        tr = sum(Mk[i][i] for i in range(n))
        c[n-k] = -tr / k
    return c

def rank(M):
    A = [row[:] for row in M]; n = len(A); m = len(A[0]); r = 0
    for col in range(m):
        piv = next((i for i in range(r, n) if A[i][col] != 0), None)
        if piv is None: continue
        A[r], A[piv] = A[piv], A[r]
        for i in range(n):
            if i != r and A[i][col] != 0:
                f = A[i][col] / A[r][col]
                A[i] = [x - f*y for x, y in zip(A[i], A[r])]
        r += 1
    return r

def sub1(M):
    return [[M[i][j] - (1 if i == j else 0) for j in range(len(M))] for i in range(len(M))]

def matmul(A, B):
    return [[sum(A[i][l]*B[l][j] for l in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]

def companion(p):  # p monic, low->high; returns matrix with charpoly p
    n = len(p)-1
    C = [[F(0)]*n for _ in range(n)]
    for i in range(1, n): C[i][i-1] = F(1)
    for i in range(n): C[i][n-1] = F(-p[i])
    return C

def ord1(p):
    k = 0; p = [F(x) for x in p]
    while sum(p) == 0:
        # divide by (x-1)
        q = [F(0)]*(len(p)-1); acc = F(0)
        for i in range(len(p)-1, 0, -1):
            acc = p[i] + acc; q[i-1] = acc
        p = q; k += 1
    return k

def jordan(lam):
    n = sum(lam); J = [[F(0)]*n for _ in range(n)]; s = 0
    for b in lam:
        for i in range(b):
            J[s+i][s+i] = F(1)
            if i+1 < b: J[s+i][s+i+1] = F(1)
        s += b
    return J

def blockdiag(A, B):
    n, m = len(A), len(B)
    M = [[F(0)]*(n+m) for _ in range(n+m)]
    for i in range(n):
        for j in range(n): M[i][j] = A[i][j]
    for i in range(m):
        for j in range(m): M[n+i][n+j] = B[i][j]
    return M

def partitions(k, mx=None):
    if mx is None: mx = k
    if k == 0: yield (); return
    for a in range(min(k, mx), 0, -1):
        for rest in partitions(k-a, a): yield (a,)+rest

random.seed(70)
r1 = r2 = r3 = 0; n1 = n2 = n3 = 0; semis = 0
for trial in range(60):
    k = random.randint(1, 4)
    while True:
        d = random.randint(1, 3)
        Q = [random.randint(-4, 4) for _ in range(d)] + [1]
        if sum(Q) != 0: break
    P = [1]
    for _ in range(k): P = polymul(P, [-1, 1])
    P = polymul(P, Q)
    # R1
    C = companion(P); n1 += 1
    if [x for x in charpoly(C)] == [F(x) for x in P] and len(C) - rank(sub1(C)) == 1: r1 += 1
    # R2
    for lam in partitions(k):
        M = blockdiag(jordan(lam), companion(Q)); n2 += 1
        if charpoly(M) == [F(x) for x in P] and len(M) - rank(sub1(M)) == len(lam): r2 += 1
# R3: random conjugates of random block matrices (so that P_A(1) = 0 occurs)
for trial in range(200):
    k = random.randint(1, 4); lam = random.choice(list(partitions(k)))
    Q = [random.randint(-3, 3) for _ in range(random.randint(1, 2))] + [1]
    if sum(Q) == 0: continue
    B = blockdiag(jordan(lam), companion(Q)); n = len(B)
    while True:
        S = [[F(random.randint(-2, 2)) for _ in range(n)] for _ in range(n)]
        if rank(S) == n: break
    # S^{-1} via Gauss-Jordan
    Aug = [S[i] + [F(int(i == j)) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next(i for i in range(col, n) if Aug[i][col] != 0)
        Aug[col], Aug[piv] = Aug[piv], Aug[col]
        pv = Aug[col][col]; Aug[col] = [x/pv for x in Aug[col]]
        for i in range(n):
            if i != col and Aug[i][col] != 0:
                f = Aug[i][col]; Aug[i] = [x - f*y for x, y in zip(Aug[i], Aug[col])]
    Si = [row[n:] for row in Aug]
    A = matmul(matmul(S, B), Si); n3 += 1
    cp = charpoly(A); o = ord1(cp); dk = n - rank(sub1(A))
    ss = rank(sub1(A)) == rank(matmul(sub1(A), sub1(A)))
    ok = (o >= 1) and (1 <= dk <= o) and ((dk == o) == ss) and dk == len(lam) and o == k
    r3 += ok; semis += ss
print(f"R1 companion: char poly = P and dim ker = 1: {r1}/{n1}")
print(f"R2 realization: char poly = P and dim ker = #parts, all partitions: {r2}/{n2}")
print(f"R3 1 <= dim ker <= ord, equality iff semisimple at 1: {r3}/{n3} (semisimple cases {semis})")
