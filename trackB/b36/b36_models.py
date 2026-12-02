"""B-36: models for the monodromy / sigma / Frobenius ladder (exact arithmetic, sympy).

M1  monodromy world: nilpotent N, eps-adjoint for a non-degenerate symmetric B, built from
    sl2-type Jordan blocks and hidden by a random rational change of basis.
    Checks: rad(B|ker N) = ker N ∩ im N = ker N ∩ M_{-1} (monodromy weight filtration),
    and the twisted forms B(., N^k .) on primitive parts are non-degenerate
    ("LMHS-type polarization holds") although B|ker N is degenerate whenever N != 0.
M2  sigma world: W = H^1(E1) ⊗ H^1(E2), B = J⊗J, sigma acts on W(1) by (a u1)⊗(a·1)/a^2
    with u1 unipotent != 1 and cyclotomic scalar a^2 != 1.  Checks: ker(sigma-1) is
    2-dimensional, totally isotropic, and every Jordan block at 1 has length 2.
M3  Tate-curve local model: D_st = <e0,e1>, phi = diag(1, 1/p), N e0 = e1 (N phi = p phi N),
    Hodge-Tate weights {0,1} distinct, so the Sen operator is semisimple while N != 0.

Predictions (recorded in log/B.md B470/B471 before running): every check holds, 0 failures.
"""
import random
from sympy import Matrix, Rational, eye, zeros, symbols

random.seed(36)


def block_form(lengths):
    """sl2-type: returns (B, N, weights) for Jordan blocks of the given lengths.
    Odd lengths: single block with B(e_i,e_j)=(-1)^i δ_{i+j,k-1} (symmetric).
    Even lengths must come in pairs (e,f): B(e_i,f_j)=(-1)^i δ_{i+j,k-1}, symmetrised."""
    n = sum(lengths)
    B = zeros(n, n)
    N = zeros(n, n)
    wt = [0] * n
    pos = 0
    pending = []
    for k in lengths:
        idx = list(range(pos, pos + k))
        for i in range(k - 1):
            N[idx[i + 1], idx[i]] = 1  # N e_i = e_{i+1}
        for i in range(k):
            wt[idx[i]] = (k - 1) - 2 * i
        if k % 2 == 1:
            for i in range(k):
                B[idx[i], idx[k - 1 - i]] = (-1) ** i
        else:
            pending.append(idx)
            if len(pending) == 2:
                e, f = pending
                for i in range(k):
                    B[e[i], f[k - 1 - i]] = (-1) ** i
                    B[f[k - 1 - i], e[i]] = (-1) ** i
                pending = []
        pos += k
    assert not pending
    return B, N, wt


def span_basis(cols, n):
    if not cols:
        return Matrix.zeros(n, 0)
    M = Matrix.hstack(*cols)
    rs = M.columnspace()
    return Matrix.hstack(*rs) if rs else Matrix.zeros(n, 0)


def intersect(U, V, n):
    if U.shape[1] == 0 or V.shape[1] == 0:
        return Matrix.zeros(n, 0)
    ns = Matrix.hstack(U, -V).nullspace()
    vecs = [U * v[:U.shape[1], :] for v in ns]
    return span_basis(vecs, n)


def rank(M):
    return 0 if M.shape[1] == 0 else M.rank()


def same_space(U, V, n):
    return rank(U) == rank(V) == rank(Matrix.hstack(U, V)) if U.shape[1] and V.shape[1] else rank(U) == rank(V) == 0


def m1_trial(lengths):
    B0, N0, wt = block_form(lengths)
    n = B0.shape[0]
    # check sl2 model
    assert B0 == B0.T and (N0.T * B0 + B0 * N0) == zeros(n, n) and B0.det() != 0
    while True:
        P = Matrix(n, n, lambda i, j: random.randint(-3, 3))
        if P.det() != 0:
            break
    Pi = P.inv()
    N = P * N0 * Pi           # operator in new coordinates
    B = Pi.T * B0 * Pi        # form in new coordinates
    assert (N.T * B + B * N) == zeros(n, n)
    K = span_basis(N.nullspace(), n)
    I = span_basis(N.columnspace(), n)
    # radical of B restricted to K
    G = K.T * B * K
    rad = span_basis([K * v for v in G.nullspace()], n)
    KI = intersect(K, I, n)
    M_1 = span_basis([P[:, i] for i in range(n) if wt[i] <= -1], n)
    KM = intersect(K, M_1, n)
    ok1 = same_space(rad, KI, n) and same_space(KI, KM, n)
    # twisted forms on primitive vectors (top of each block): B(x, N^{k-1} x) != 0
    # (fix after first run: for paired even blocks the twisted form is alternating, so test the
    #  Gram matrix of B(., N^{k-1} .) on all primitive vectors of length k, not single diagonal values)
    ok2 = True
    starts = {}
    pos = 0
    for k in lengths:
        starts.setdefault(k, []).append(pos)
        pos += k
    for k, ps in starts.items():
        Pk = Matrix.hstack(*[P[:, q] for q in ps])
        Gk = Pk.T * B * (N ** (k - 1)) * Pk
        if Gk.det() == 0:
            ok2 = False
    degenerate = rank(rad) > 0
    return ok1, ok2, degenerate, any(k >= 2 for k in lengths)


def m1():
    shapes = [[1], [3], [1, 1], [3, 1], [5], [2, 2], [3, 3, 1], [5, 1, 1], [4, 4], [2, 2, 3], [1, 1, 1]]
    fails = 0
    for s in shapes:
        for _ in range(3):
            ok1, ok2, deg, nonzeroN = m1_trial(s)
            if not (ok1 and ok2 and deg == nonzeroN):
                fails += 1
                print("M1 FAIL", s, ok1, ok2, deg, nonzeroN)
    print(f"M1 monodromy world: {len(shapes)*3} trials, failures {fails}"
          " (rad(B|ker N) = ker N∩im N = ker N∩M_-1; twisted forms non-degenerate; degenerate ⇔ N≠0)")
    return fails


def m2():
    J = Matrix([[0, 1], [-1, 0]])
    B = Matrix(4, 4, lambda i, j: J[i // 2, j // 2] * J[i % 2, j % 2])  # J⊗J
    assert B == B.T and B.det() != 0
    fails = 0
    trials = 0
    for a in [Rational(2), Rational(3, 2), Rational(-5, 7)]:
        for c in [1, 2, Rational(1, 3)]:
            trials += 1
            u1 = Matrix([[1, c], [0, 1]])
            g = a * u1
            h = a * eye(2)
            chi = g.det()
            assert chi == h.det() == a ** 2 and chi != 1
            sigma = Matrix(4, 4, lambda i, j: g[i // 2, j // 2] * h[i % 2, j % 2]) / chi  # action on W(1)
            # sigma is an isometry of B
            if sigma.T * B * sigma != B:
                fails += 1
            K = span_basis((sigma - eye(4)).nullspace(), 4)
            G = K.T * B * K
            Nn = sigma - eye(4)
            if not (K.shape[1] == 2 and G == zeros(2, 2) and Nn != zeros(4, 4) and Nn ** 2 == zeros(4, 4)):
                fails += 1
    print(f"M2 sigma world: {trials} trials, failures {fails}"
          " (chi(sigma)=a^2≠1, sigma isometry, ker(sigma-1) 2-dim totally isotropic, blocks of length 2)")
    return fails


def m3():
    p = symbols('p', positive=True)
    phi = Matrix([[1, 0], [0, 1 / p]])
    N = Matrix([[0, 0], [1, 0]])
    ok = (N * phi - p * phi * N).applyfunc(lambda x: x.simplify()) == zeros(2, 2) and N != zeros(2, 2)
    sen = Matrix([[0, 0], [0, 1]])  # HT weights {0,1}: diagonalisable
    ok = ok and sen.is_diagonalizable()
    print(f"M3 Tate curve: N phi = p phi N, N≠0, Sen operator semisimple: {ok}")
    return 0 if ok else 1


if __name__ == "__main__":
    total = m1() + m2() + m3()
    print("TOTAL failures", total)
