"""I-23 stage 2: models for the descent obstruction c_n = #H^1(Gamma_n, E(K_n)) (lemma 'descent' of I-22).
T10 Herbrand check of lemma C2: for a Z[C_N]-lattice A (N = p^n, generator s),
    #H^1(C_N, A) = #Hhat^0(C_N, A) * p^(sum_{k>=1} m_k - n*m_0),
    m_k = multiplicity of Q(zeta_{p^k}) in A (x) Q.  Random s-stable finite-index sublattices of
    Z^{m_0} + sum_k Z[zeta_{p^k}]^{m_k}; cohomology computed by Smith normal form.
T11 S-59 desk inference 2: J^k/J^{k+1} of Z[C_{p^n}] is finite for k >= 1 (structure printed).
T12 Lambda-module worlds at T (rational, T-part only): X ~ Lambda + M + M (Howard), Z = Sha_inf^dual a
    T-stable subspace of X_tors, Y = X/Z (points E(K_inf) (x) Qp/Zp dual).  corank M_inf^Gamma = 1 + #blocks(Y_t),
    s = 1 + 2 #blocks(M), r <= corank M_inf^Gamma, c_n bounded <=> r = corank M_inf^Gamma, t = s - r.
    Search for worlds: (bounded, t>0), (bounded, r even), (unbounded, r odd, t>0), with and without
    requiring Z to be of square type N+N (Cassels-Tate shape).
Prediction (written before running): T10 0 violations; T11 all finite; T12 all four world types exist,
    also with Z of square type.
"""
import random, itertools
import sympy as sp
from sympy.matrices.normalforms import smith_normal_decomp
random.seed(2323)
out = []

def companion(poly):
    c = sp.Poly(poly, sp.Symbol('x')).all_coeffs()[::-1]  # constant first, monic
    d = len(c) - 1
    M = sp.zeros(d, d)
    for i in range(1, d):
        M[i, i - 1] = 1
    for i in range(d):
        M[i, d - 1] = -c[i]
    return M

def cyclotomic(m):
    return sp.cyclotomic_poly(m, sp.Symbol('x'))

def blockdiag(blocks):
    return sp.diag(*blocks) if blocks else sp.zeros(0, 0)

def saturated_basis(A):
    """basis (columns) of (column space of A (x) Q) cap Z^d"""
    if A.shape[1] == 0:
        return sp.zeros(A.shape[0], 0)
    D, U, V = smith_normal_decomp(A, domain=sp.ZZ)
    k = sum(1 for i in range(min(D.shape)) if D[i, i] != 0)
    Ui = U.inv()
    return Ui[:, :k]

def kernel_basis(A):
    ns = A.nullspace()
    if not ns:
        return sp.zeros(A.shape[1], 0)
    cols = []
    for v in ns:
        den = sp.ilcm(1, 1, *[sp.fraction(x)[1] for x in v])
        cols.append(v * den)
    return saturated_basis(sp.Matrix.hstack(*cols))

def coker_order_in(B, C):
    """order of (Z-span of columns of B) / (Z-span of columns of C), C inside span B, finite index assumed"""
    k = B.shape[1]
    if k == 0:
        return 1
    X = (B.T * B).inv() * B.T * C
    assert all(x.is_integer for x in X), "not in lattice"
    X = X.applyfunc(sp.Integer)
    D, U, V = smith_normal_decomp(X, domain=sp.ZZ)
    diag = [D[i, i] for i in range(min(D.shape)) if D[i, i] != 0]
    assert len(diag) == k, "infinite index"
    o = 1
    for d in diag:
        o *= abs(d)
    return o

def cohomology(S, N):
    d = S.shape[0]
    I = sp.eye(d)
    Nm = sp.zeros(d, d)
    P = sp.eye(d)
    for _ in range(N):
        Nm += P
        P = P * S
    assert P == I
    h1 = coker_order_in(kernel_basis(Nm), S - I)
    h0 = coker_order_in(kernel_basis(S - I), Nm)
    return h1, h0

def random_lattice(p, n, m):
    """m = [m_0, m_1, ..., m_n]; returns integer matrix of s on a random s-stable finite-index sublattice"""
    blocks = []
    for k, mk in enumerate(m):
        for _ in range(mk):
            blocks.append(sp.Matrix([[1]]) if k == 0 else companion(cyclotomic(p ** k)))
    S0 = blockdiag(blocks)
    d = S0.shape[0]
    a = random.randint(0, 2)
    gens = [sp.eye(d) * (p ** a)]
    for _ in range(random.randint(1, 3)):
        v = sp.Matrix([random.randint(-3, 3) for _ in range(d)])
        orb = [v]
        for _ in range(d):
            orb.append(S0 * orb[-1])
        gens.append(sp.Matrix.hstack(*orb))
    G = sp.Matrix.hstack(*gens)
    # Z-basis of the lattice spanned by G (full rank because of p^a I)
    D, U, V = smith_normal_decomp(G, domain=sp.ZZ)
    Ui = U.inv()
    B = sp.Matrix.hstack(*[Ui[:, i] * D[i, i] for i in range(d)])
    S = B.inv() * S0 * B
    assert all(x.is_integer for x in S)
    return S.applyfunc(sp.Integer), d

viol = 0; cnt = 0
for (p, n) in [(2, 1), (2, 2), (3, 1), (3, 2), (5, 1)]:
    N = p ** n
    for trial in range(40 if N <= 4 else 25):
        m = [random.randint(0, 2) for _ in range(n + 1)]
        if sum(m) == 0:
            m[0] = 1
        S, d = random_lattice(p, n, m)
        if d > 14:
            continue
        h1, h0 = cohomology(S, N)
        pred = sp.Rational(h0) * sp.Rational(p) ** (sum(m[1:]) - n * m[0])
        cnt += 1
        if pred != h1:
            viol += 1
            out.append(f"T10 VIOLATION p={p} n={n} m={m} h1={h1} h0={h0}")
out.append(f"T10 Herbrand formula: {cnt} lattices, violations {viol}")

# ---------------- T11 ----------------
for (p, n) in [(2, 1), (2, 2), (3, 1), (3, 2), (5, 1)]:
    N = p ** n
    s = sp.zeros(N, N)
    for i in range(N):
        s[(i + 1) % N, i] = 1
    J = s - sp.eye(N)
    res = []
    for k in range(1, 7):
        Jk = J ** k
        Jk1 = J ** (k + 1)
        Bk = saturated_basis(Jk) if False else None
        # lattice J^k = column span of (s-1)^k * s^i (= column span of Jk)
        D, U, V = smith_normal_decomp(Jk, domain=sp.ZZ)
        r = sum(1 for i in range(min(D.shape)) if D[i, i] != 0)
        Ui = U.inv()
        Bk = sp.Matrix.hstack(*[Ui[:, i] * D[i, i] for i in range(r)])
        X = (Bk.T * Bk).inv() * Bk.T * Jk1
        X = X.applyfunc(sp.Integer)
        D2, _, _ = smith_normal_decomp(X, domain=sp.ZZ)
        inv = [abs(D2[i, i]) for i in range(min(D2.shape)) if abs(D2[i, i]) != 1]
        assert sum(1 for i in range(min(D2.shape)) if D2[i, i] != 0) == r, "infinite quotient"
        res.append("x".join(f"Z/{x}" for x in inv) if inv else "0")
    out.append(f"T11 Z[C_{N}] (p={p},n={n}): J^k/J^(k+1), k=1..6: " + ", ".join(res))

# ---------------- T12 ----------------
def nilp_blocks(sizes):
    d = sum(sizes)
    T = sp.zeros(d, d)
    pos = 0
    for e in sizes:
        for i in range(e - 1):
            T[pos + i + 1, pos + i] = 1
        pos += e
    return T

def num_blocks_quotient(T, Z):
    """T nilpotent on Q^d, Z T-stable subspace (columns); #Jordan blocks of T on Q^d/Z = dim coker(T) on quotient"""
    d = T.shape[0]
    W = sp.Matrix.hstack(T, Z) if Z.shape[1] else T
    return d - W.rank()

def block_type(T, Z):
    """Jordan type of T restricted to Z"""
    if Z.shape[1] == 0:
        return ()
    k = Z.rank()
    ranks = [k]
    P = Z
    while True:
        P = T * P
        rk = P.rank() if P.shape[1] else 0
        ranks.append(rk)
        if rk == 0:
            break
    # number of blocks of size >= j is ranks[j-1]-ranks[j]
    ge = [ranks[j] - ranks[j + 1] for j in range(len(ranks) - 1)]
    sizes = []
    for j in range(len(ge)):
        exact = ge[j] - (ge[j + 1] if j + 1 < len(ge) else 0)
        sizes += [j + 1] * exact
    return tuple(sorted(sizes))

def is_square(bt):
    from collections import Counter
    return all(v % 2 == 0 for v in Counter(bt).values())

found = {}
for Msizes in [(1,), (2,), (1, 2), (1, 1), (2, 3), (1, 1, 2)]:
    sizes = list(Msizes) + list(Msizes)
    T = nilp_blocks(sizes)
    d = T.shape[0]
    b = len(Msizes)
    s = 1 + 2 * b
    for trial in range(60):
        g = random.randint(0, 3)
        vecs = []
        for _ in range(g):
            v = sp.Matrix([random.choice([0, 0, 1, -1, 2]) for _ in range(d)])
            orb = [v]
            for _ in range(d):
                orb.append(T * orb[-1])
            vecs += orb
        Zs = sp.Matrix.hstack(*vecs) if vecs else sp.zeros(d, 0)
        if Zs.shape[1]:
            cs = Zs.columnspace()
            Zs = sp.Matrix.hstack(*cs) if cs else sp.zeros(d, 0)
        bt = block_type(T, Zs)
        sq = is_square(bt)
        cor = 1 + num_blocks_quotient(T, Zs)   # corank M_inf^Gamma
        for r in range(0, cor + 1):
            t = s - r
            bounded = (r == cor)
            key = None
            if bounded and t > 0:
                key = "bounded,t>0"
            if bounded and r % 2 == 0:
                key2 = "bounded,r even"
                found.setdefault((key2, sq), (Msizes, bt, r, t, cor))
                found.setdefault((key2, 'any'), (Msizes, bt, r, t, cor))
            if (not bounded) and r % 2 == 1 and t > 0:
                found.setdefault(("unbounded,r odd,t>0", sq), (Msizes, bt, r, t, cor))
                found.setdefault(("unbounded,r odd,t>0", 'any'), (Msizes, bt, r, t, cor))
            if bounded and t == 0:
                found.setdefault(("bounded,t=0 (control)", sq), (Msizes, bt, r, t, cor))
                found.setdefault(("bounded,t=0 (control)", 'any'), (Msizes, bt, r, t, cor))
            if key:
                found.setdefault((key, sq), (Msizes, bt, r, t, cor))
                found.setdefault((key, 'any'), (Msizes, bt, r, t, cor))
            if r == 0 and bounded:
                out.append("T12 VIOLATION: bounded with r=0")
for typ in ["bounded,t>0", "bounded,r even", "unbounded,r odd,t>0", "bounded,t=0 (control)"]:
    for sq in [True, 'any']:
        w = found.get((typ, sq))
        out.append(f"T12 {typ:24s} Z square-type={'yes' if sq is True else 'any'}: " +
                   (f"M blocks {w[0]}, Z type {w[1]}, r={w[2]}, t={w[3]}, corank M_inf^Gamma={w[4]}" if w else "NOT FOUND"))
out.append("T12 check: no world with c_n bounded and r = 0 (corank M_inf^Gamma >= 1)")
print("\n".join(out))
