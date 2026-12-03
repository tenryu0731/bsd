"""I-28: witness models for functors other than H-coinvariants (exact, sympy).

M1  central product Q x Z (Q = S_3 finite toy for U^1, z central): N (x) A, functors
    H_0, H^0, rho-isotypic Hom_Q(rho,-), Q-linear dual, H_0(N' (x) -), Hom_Q(N',-).
    Prediction: output Jordan type of z-1 = parts of A repeated m times (m = functor applied to N).
M2  Iwasawa adjoint over Q[T]: Ext^1(M, Q[T]) via Smith form, and the involution iota.
M3  semilinear (non-central) model X = Q[S_3]^2, gamma x = A phi(x): H^0 vs H_0 types agree.
M4  two variables Q[S,T] (H = S-direction): pseudo-null witnesses and no-pseudo-null witnesses.
M5  perfect iota-epsilon-hermitian pairings on cyclic Lambda/T^k.
"""
import itertools, random
from sympy import Matrix, eye, zeros, symbols, Poly, QQ, Rational, factor_list, series, simplify
from sympy.matrices.normalforms import smith_normal_form

random.seed(28)
OUT = []
def log(*a):
    s = " ".join(str(x) for x in a); print(s); OUT.append(s)

# ---------- Jordan type of a nilpotent-at-1 operator on a subquotient ----------
def jtype_quot(Tm, W, n):
    """Jordan type at eigenvalue 0 of T acting on V/W (V = Q^n, W given by columns, T-stable)."""
    dW = W.rank() if W.shape[1] else 0
    r = []
    P = eye(n)
    for j in range(n + 2):
        M = P if not W.shape[1] else P.row_join(W)
        r.append(M.rank() - dW)
        P = Tm * P
    return parts_from_ranks(r)

def jtype_sub(Tm, B):
    """Jordan type at 0 of T restricted to T-stable subspace spanned by columns of B."""
    if B.shape[1] == 0: return []
    r = []; P = B
    for j in range(B.shape[1] + 2):
        r.append(P.rank()); P = Tm * P
    return parts_from_ranks(r)

def parts_from_ranks(r):
    # blocks of size >= j at eigenvalue 0 = r_{j-1} - r_j - (stable rank correction)
    stab = r[-1]
    ge = [r[j - 1] - r[j] for j in range(1, len(r))]
    parts = []
    for j in range(1, len(ge) + 1):
        cnt = ge[j - 1] - (ge[j] if j < len(ge) else 0)
        parts += [j] * cnt
    return sorted(parts, reverse=True)

def jordan_nil(parts):
    n = sum(parts); J = zeros(n, n); i = 0
    for k in parts:
        for t in range(k - 1): J[i + t + 1, i + t] = 1   # T e_t = e_{t+1}
        i += k
    return J

def randconj(J):
    n = J.shape[0]
    while True:
        P = Matrix(n, n, lambda i, j: random.randint(-2, 2))
        if P.det() != 0: return P * J * P.inv()

def kron(A, B):
    return Matrix(A.shape[0] * B.shape[0], A.shape[1] * B.shape[1],
                  lambda i, j: A[i // B.shape[0], j // B.shape[1]] * B[i % B.shape[0], j % B.shape[1]])

def partitions(n):
    if n == 0: yield []; return
    def rec(n, mx):
        if n == 0: yield []; return
        for k in range(min(n, mx), 0, -1):
            for p in rec(n - k, k): yield [k] + p
    yield from rec(n, n)

# ---------- S_3 ----------
perms = list(itertools.permutations(range(3)))
def pmul(a, b): return tuple(a[b[i]] for i in range(3))
def pinv(a):
    r = [0] * 3
    for i, x in enumerate(a): r[x] = i
    return tuple(r)
def sign(p):
    s = 1
    for i in range(3):
        for j in range(i + 1, 3):
            if p[i] > p[j]: s = -s
    return s
idx = {p: i for i, p in enumerate(perms)}
gens = [(1, 0, 2), (1, 2, 0)]
def reg(g): return Matrix(6, 6, lambda i, j: 1 if perms[i] == pmul(g, perms[j]) else 0)
def triv(g): return Matrix([[1]])
def sgn(g): return Matrix([[sign(g)]])
def perm3(g): return Matrix(3, 3, lambda i, j: 1 if i == g[j] else 0)
def std(g):  # standard 2-dim: perm3 on sum-zero plane, basis e0-e1, e1-e2
    B = Matrix([[1, 0], [-1, 1], [0, -1]])
    return (B.T * B).inv() * B.T * perm3(g) * B
reps = {"reg": reg, "triv": triv, "sgn": sgn, "std": std}
irreps = {"triv": triv, "sgn": sgn, "std": std}

def coinv_W(rho_of, n):
    cols = []
    for g in gens:
        D = rho_of(g) - eye(n)
        cols += [D[:, j] for j in range(n)]
    W = Matrix.hstack(*cols)
    # basis of column space
    return Matrix.hstack(*W.columnspace()) if W.rank() else zeros(n, 0)

def inv_B(rho_of, n):
    M = Matrix.vstack(*[rho_of(g) - eye(n) for g in gens])
    ns = M.nullspace()
    return Matrix.hstack(*ns) if ns else zeros(n, 0)

def dim_of(rep, functor):
    n = rep(perms[0]).shape[0]
    if functor == "H0": return n - (coinv_W(rep, n).shape[1])
    if functor == "H^0": return inv_B(rep, n).shape[1]

# ---------- M1 ----------
log("== M1 central product: N (x) A, Q = S_3, z central ==")
bad = 0; tests = 0
for nname, N in reps.items():
    dN = N(perms[0]).shape[0]
    for k in range(1, 5):
        for A_parts in partitions(k):
            J = randconj(jordan_nil(A_parts))
            n = dN * k
            rho = lambda g, N=N, k=k: kron(N(g), eye(k))
            T = kron(eye(dN), J)
            res = {}
            # H_0 and H^0
            res["H0"] = (jtype_quot(T, coinv_W(rho, n), n), dim_of(N, "H0"))
            res["H^0"] = (jtype_sub(T, inv_B(rho, n)), dim_of(N, "H^0"))
            # rho-isotypic Hom_Q(sigma, V): solve X*sigma(g) = rho(g)*X
            for sname, sg in irreps.items():
                ds = sg(perms[0]).shape[0]
                # unknown X (n x ds), vec column-major
                eqs = []
                for g in gens:
                    eqs.append(kron(sg(g).T, eye(n)) - kron(eye(ds), rho(g)))
                ns = Matrix.vstack(*eqs).nullspace()
                Bm = Matrix.hstack(*ns) if ns else zeros(n * ds, 0)
                Tbig = kron(eye(ds), T)
                eqN = [kron(sg(g).T, eye(dN)) - kron(eye(ds), N(g)) for g in gens]
                m = len(Matrix.vstack(*eqN).nullspace())   # multiplicity from N alone
                res["Hom(" + sname + ",-)"] = (jtype_sub(Tbig, Bm), m)
            # dual
            res["dual"] = (jtype_sub(T.T, eye(n)), dN)
            # H_0(std (x) V)
            rho2 = lambda g: kron(std(g), rho(g))
            res["H0(std(x)-)"] = (jtype_quot(kron(eye(2), T), coinv_W(rho2, 2 * n), 2 * n),
                                  dim_of(lambda g: kron(std(g), N(g)), "H0"))
            for fname, (got, m) in res.items():
                exp = sorted(A_parts * m, reverse=True)
                tests += 1
                if got != exp:
                    bad += 1; log("  MISMATCH", nname, A_parts, fname, got, exp)
log(f"M1: tests {tests}, mismatches {bad}")

# ---------- M2 ----------
log("== M2 Iwasawa adjoint over Q[T] and iota ==")
Tt = symbols("T")
bad = 0; tests = 0
for n in range(1, 6):
    for parts in partitions(n):
        J = randconj(jordan_nil(parts))
        pres = (Tt * eye(n) - J).T          # Ext^1(coker(T-J), Q[T]) = coker((T-J)^t)
        S = smith_normal_form(pres, domain=QQ[Tt])
        invf = [Poly(S[i, i], Tt) for i in range(n)]
        degs = sorted([p.degree() for p in invf if p.degree() > 0], reverse=True)
        ok_monomial = all(p.monic().as_expr() == Tt ** p.degree() for p in invf if p.degree() > 0)
        # iota: T -> (1+T)^{-1} - 1
        Ji = (eye(n) + J).inv() - eye(n)
        ti = jtype_sub(Ji, eye(n))
        tests += 2
        if degs != parts or not ok_monomial: bad += 1; log("  MISMATCH Ext", parts, degs)
        if ti != parts: bad += 1; log("  MISMATCH iota", parts, ti)
log(f"M2: tests {tests}, mismatches {bad}")

# ---------- M3 semilinear non-central model ----------
log("== M3 semilinear model X = Q[S_3]^2, gamma x = A phi(x) ==")
s0 = (1, 0, 2)
def phi_perm(g): return pmul(pmul(s0, g), pinv(s0))
Phi = Matrix(6, 6, lambda i, j: 1 if perms[i] == phi_perm(perms[j]) else 0)   # on Q[S_3]
def Rg(g): return Matrix(6, 6, lambda i, j: 1 if perms[i] == pmul(perms[j], g) else 0)
def rightmult_left(a):  # RIGHT multiplication by group-ring element a (left-module endomorphism)
    M = zeros(6, 6)
    for h in range(6):
        if a[h] == 0: continue
        M += a[h] * Rg(perms[h])
    return M
def aug_elt():  # random element of augmentation ideal
    v = [random.randint(-2, 2) for _ in range(6)]
    v[0] -= sum(v)
    return v
e = [1 if p == perms[0] else 0 for p in perms]
bad = 0; tests = 0
for eps_parts in ([2], [1, 1]):
    E0 = Matrix([[1, 1], [0, 1]]) if eps_parts == [2] else eye(2)
    for trial in range(12):
        blocks = [[None, None], [None, None]]
        for i in range(2):
            for j in range(2):
                a = [E0[i, j] * x for x in e]
                if random.random() < 0.7:
                    u = aug_elt(); a = [a[t] + u[t] for t in range(6)]
                blocks[i][j] = rightmult_left(a)
        Amat = Matrix.vstack(Matrix.hstack(blocks[0][0], blocks[0][1]), Matrix.hstack(blocks[1][0], blocks[1][1]))
        G = Amat * kron(eye(2), Phi)
        # check semilinearity gamma(h x) = phi(h) gamma(x)
        for g in gens:
            assert G * kron(eye(2), reg(g)) == kron(eye(2), reg(phi_perm(g))) * G
        Tm = G - eye(12)
        rho = lambda g: kron(eye(2), reg(g))
        t0 = jtype_quot(Tm, coinv_W(rho, 12), 12)
        t1 = jtype_sub(Tm, inv_B(rho, 12))
        tests += 1
        if not (t0 == t1 == eps_parts):
            bad += 1; log("  MISMATCH", eps_parts, t0, t1)
log(f"M3: tests {tests}, mismatches {bad}")

# ---------- M4 two variables ----------
log("== M4 Q[S,T], H = S-direction ==")
S_, T_ = symbols("S T")
cases = {
    # name: (T-matrix over Q[S] on a Q[S]-free basis, or finite-length matrices (S,T) on Q-basis), pseudo-null?
    "Q[S,T]/(T^2)": ("free", Matrix([[0, 0], [1, 0]]), False),
    "(Q[S,T]/(T))^2": ("free", zeros(2, 2), False),
    "Q[S,T]/(T^2-S)": ("free", Matrix([[0, S_], [1, 0]]), False),
    "Q[S,T]/(S,T^2)": ("fin", (zeros(2, 2), Matrix([[0, 0], [1, 0]])), True),
    "(Q[S,T]/(S,T))^2": ("fin", (zeros(2, 2), zeros(2, 2)), True),
}
for name, (kind, data, pn) in cases.items():
    if kind == "free":
        T0 = data.subs(S_, 0)
        h0 = jtype_sub(T0, eye(2))
        charp = (T_ * eye(2) - data).det().expand()
        fl = factor_list(charp, T_, S_)
        h1 = "0 (free over Q[S])"
        extra = f"char = {charp}, factors {fl[1]}"
    else:
        Sm, Tm = data
        h0 = jtype_quot(Tm, Sm, 2)            # M/SM
        ker = Sm.nullspace(); h1 = jtype_sub(Tm, Matrix.hstack(*ker))   # H_1 = ker S
        extra = "finite length"
    log(f"  {name}: pseudo-null={pn}, H_0 type {h0}, H_1 type {h1}; {extra}")

# ---------- M5 pairings ----------
log("== M5 perfect iota-eps-hermitian pairing on cyclic Lambda/T^k ==")
x = symbols("x")
def trunc(expr, K): return series(expr, x, 0, K).removeO()
bad = 0
for k in range(1, 7):
    K = k + 1
    iota = trunc(1 / (1 + x) - 1, K + 2)
    ratio = trunc((x / iota), K)               # T / iota(T), a unit with constant -1
    for eps in (1, -1):
        us = symbols(f"u0:{k}")
        u = sum(us[i] * x ** i for i in range(k))
        iu = trunc(u.subs(x, iota), K)
        cond = trunc(u - eps * iu * trunc(ratio ** k, K), K + 1)
        P = Poly(cond.expand(), x)
        eqs = [P.coeff_monomial(x ** i) for i in range(k)]
        Mx = Matrix([[Poly(e_, *us).coeff_monomial(v) if e_ != 0 else 0 for v in us] for e_ in eqs])
        ns = Mx.nullspace()
        exists = any(vv[0] != 0 for vv in ns)
        pred = (eps == (-1) ** k)
        if exists != pred: bad += 1
        log(f"  k={k} eps={eps:+d}: perfect cyclic pairing exists={exists} (pred {pred})")
log(f"M5: mismatches vs eps=(-1)^k: {bad}; hyperbolic (Lambda/T^k)^2 carries both eps (c21 = eps*iota(c12)) by construction")

open(__file__.replace(".py", ".out"), "w").write("\n".join(OUT) + "\n")
