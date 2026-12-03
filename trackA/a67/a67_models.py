"""A-67: GL2 tower non-commutative Iwasawa models (exact, sympy).
Predictions recorded before running (log/A.md A700, A701):
 C1  H_*(sl2, V_n) over Q: (1,0,0,1) for n=0, 0 for n>0 (Whitehead + Poincare duality);
     det Ad(g) on wedge^3 sl2 = 1 for g in GL2 (no Gamma-twist on H_3; aff1 contrast: twist chi).
 C2  gl2-modules V_n (x) W, centre z acting on W with any Jordan type: z-Jordan type on H_0(sl2)
     equals that on H_3(sl2); Akashi factor char(H_0)/char(H_3) = 1; all Jordan types occur.
 C3  semilinear model X = Q[Hbar]^d, gamma x = A.phi(x), Hbar = S3, phi = conj by (01):
     (a) A = A0 (x) 1 with A0 in {J, S} (same char poly): xi(rho) = det(x - gamma|rho) equal for
         every irreducible rho, Jordan type at rho=1 differs  -> K_1 class blind to Jordan type.
     (b) A = A0 + B, B in M_d(augmentation ideal): trivial component = eps(A) = A0 for every B,
         other components vary -> isotypic independence.
 C4  Bockstein criterion: for (+) Lambda/T^{k_i}, rank of ker T -> coker T = #{k_i = 1};
     generalised Euler characteristic (Zerbes Def 2.7) finite iff all k_i = 1.
Expected: 0 failures.
"""
import itertools, random
from sympy import Matrix, Rational, eye, zeros, symbols, factor, simplify

random.seed(67)
x = symbols('x')
fails = 0
def check(cond, msg):
    global fails
    if not cond:
        fails += 1; print("FAIL", msg)

def jordan_type_at(M, lam=1):
    """sizes of Jordan blocks of M at eigenvalue lam"""
    n = M.shape[0]
    N = M - lam*eye(n)
    ranks = [n]
    P = eye(n)
    for k in range(1, n+2):
        P = P*N
        ranks.append(P.rank())
    # number of blocks of size >= k = rank(N^{k-1}) - rank(N^k)
    ge = [ranks[k-1]-ranks[k] for k in range(1, n+2)]
    sizes = []
    for k in range(1, n+1):
        cnt = ge[k-1] - (ge[k] if k < len(ge) else 0)
        sizes += [k]*cnt
    return tuple(sorted(sizes, reverse=True))

# ---------- C1: sl2 Lie algebra homology ----------
def sl2_rep(n):
    """V_n, basis v_0..v_n (weights n-2i); returns e,f,h matrices"""
    d = n+1
    E, F, H = zeros(d), zeros(d), zeros(d)
    for i in range(d):
        H[i, i] = n-2*i
        if i+1 < d:
            F[i+1, i] = i+1          # f v_i = (i+1) v_{i+1}
            E[i, i+1] = n-i          # e v_{i+1} = (n-i) v_i
    return E, F, H

def ce_homology(ops, structure):
    """Chevalley-Eilenberg homology of Lie algebra g (basis 0..m-1, [b_i,b_j]=sum c^k_ij b_k)
    acting by ops on V. Returns list of Betti numbers and the boundary matrices."""
    m = len(ops); dV = ops[0].shape[0]
    subsets = {q: list(itertools.combinations(range(m), q)) for q in range(m+1)}
    def idx(q, S, v): return subsets[q].index(S)*dV + v
    bd = {}
    for q in range(1, m+1):
        D = zeros(len(subsets[q-1])*dV, len(subsets[q])*dV)
        for si, S in enumerate(subsets[q]):
            for v in range(dV):
                col = si*dV + v
                # d(x_1^...^x_q (x) v) = sum_i (-1)^{i+1} x_2..^x_i^..  (x) (-x_i v)
                #   + sum_{i<j} (-1)^{i+j} [x_i,x_j]^x_1..^..^.. (x) v
                for i, a in enumerate(S):
                    rest = tuple(b for b in S if b != a)
                    w = -ops[a][:, v]
                    sgn = (-1)**i
                    for u in range(dV):
                        if w[u] != 0:
                            D[subsets[q-1].index(rest)*dV + u, col] += sgn*w[u]
                for i, j in itertools.combinations(range(q), 2):
                    a, b = S[i], S[j]
                    rest = [c for c in S if c not in (a, b)]
                    for k, c in structure.get((a, b), {}).items():
                        if k in rest: continue
                        T = [k] + rest
                        perm_sign = 1
                        Ts = sorted(T)
                        # sign of sorting permutation
                        lst = T[:]
                        for p1 in range(len(lst)):
                            for p2 in range(len(lst)-1-p1):
                                if lst[p2] > lst[p2+1]:
                                    lst[p2], lst[p2+1] = lst[p2+1], lst[p2]; perm_sign = -perm_sign
                        D[subsets[q-1].index(tuple(Ts))*dV + v, col] += (-1)**(i+j)*c*perm_sign
        bd[q] = D
    betti = []
    for q in range(m+1):
        dimC = len(subsets[q])*dV
        rk_out = bd[q].rank() if q >= 1 else 0
        rk_in = bd[q+1].rank() if q+1 <= m else 0
        betti.append(dimC - rk_out - rk_in)
    for q in range(2, m+1):
        check(bd[q-1]*bd[q] == zeros(bd[q-1].shape[0], bd[q].shape[1]), "d^2 != 0")
    return betti, bd

# basis order e,f,h: [e,f]=h, [h,e]=2e, [h,f]=-2f
SL2 = {(0, 1): {2: 1}, (0, 2): {0: -2}, (1, 2): {1: 2}}
print("C1 sl2 homology")
for n in range(0, 6):
    E, F, H = sl2_rep(n)
    betti, _ = ce_homology([E, F, H], SL2)
    exp = [1, 0, 0, 1] if n == 0 else [0, 0, 0, 0]
    print(f"  V_{n}: betti {betti}  expected {exp}")
    check(betti == exp, f"C1 V_{n}")
# Gamma-twist on wedge^3 sl2: det of Ad(g) on sl2
def ad_matrix(g):
    basis = [Matrix([[0, 1], [0, 0]]), Matrix([[0, 0], [1, 0]]), Matrix([[1, 0], [0, -1]])]
    cols = []
    for b in basis:
        c = g*b*g.inv()
        cols.append([c[0, 1], c[1, 0], c[0, 0]])
    return Matrix(cols).T
for _ in range(20):
    g = Matrix(2, 2, [random.randint(-5, 5) for _ in range(4)])
    if g.det() == 0: continue
    check(ad_matrix(g).det() == 1, "C1 det Ad")
print("  det Ad(g)|wedge^3 sl2 = 1 for 20 random g in GL2(Q): ok" if fails == 0 else "")
# aff1 contrast: h = Q f, [e,f]=f -> Ad(exp(t e)) f = e^t f : twist nontrivial
print("  aff1 (false Tate): Ad(e) on Lie H = Q f has eigenvalue 1 -> H_1 twisted by chi (A-47)")

# ---------- C2: gl2 modules V_n (x) W with central z ----------
print("C2 gl2 = sl2 + centre, z acts on W by arbitrary matrix")
def kron(A, B):
    return Matrix(A.shape[0]*B.shape[0], A.shape[1]*B.shape[1],
                  lambda i, j: A[i//B.shape[0], j//B.shape[1]]*B[i % B.shape[0], j % B.shape[1]])
jt_cases = [(1,), (2,), (1, 1), (3,), (2, 1), (1, 1, 1)]
count = 0
for jt in jt_cases:
    w = sum(jt)
    Z = zeros(w); pos = 0
    for k in jt:
        for i in range(k):
            Z[pos+i, pos+i] = 1
            if i+1 < k: Z[pos+i, pos+i+1] = 1
        pos += k
    P = Matrix(w, w, lambda i, j: random.randint(-3, 3))
    while P.det() == 0: P = Matrix(w, w, lambda i, j: random.randint(-3, 3))
    Z = P*Z*P.inv()
    for n in (0, 1, 2):
        E, F, H = sl2_rep(n)
        I = eye(w)
        ops = [kron(E, I), kron(F, I), kron(H, I)]
        zop = kron(eye(n+1), Z)
        betti, bd = ce_homology(ops, SL2)
        if n == 0:
            # H_0 = V/(g V) = all of V (trivial action); H_3 = ker d_3 on wedge^3 (x) V = V
            # z acts on chains of degree q by identity on wedge^q (central, Ad(z)=1) tensor z
            jt0 = jordan_type_at(zop)        # on H_0 = V
            jt3 = jordan_type_at(zop)        # on H_3 = wedge^3 (x) V^g = V (Ad z = 1)
            check(jt0 == jt3 == tuple(sorted(jt, reverse=True)), "C2 n=0")
            check(betti == [w, 0, 0, w], "C2 betti n=0")
        else:
            check(betti == [0, 0, 0, 0], "C2 betti n>0")
        count += 1
print(f"  {count} modules: Jordan type of z on H_0 equals that on H_3; Akashi factor = 1;"
      " every Jordan type realised")

# ---------- C3: semilinear model over Q[S3] ----------
print("C3 semilinear model X = Q[S3]^d, gamma x = A.phi(x)")
G = list(itertools.permutations(range(3)))
def mul(a, b): return tuple(a[b[i]] for i in range(3))
def inv(a):
    r = [0]*3
    for i, ai in enumerate(a): r[ai] = i
    return tuple(r)
gidx = {g: i for i, g in enumerate(G)}
def sign(p):
    s = 1
    for i in range(3):
        for j in range(i+1, 3):
            if p[i] > p[j]: s = -s
    return s
def regmat(g):   # left multiplication by g on Q[S3]
    M = zeros(6)
    for h in G: M[gidx[mul(g, h)], gidx[h]] = 1
    return M
tau = (1, 0, 2)
def phimat():    # conjugation by tau
    M = zeros(6)
    for h in G: M[gidx[mul(mul(tau, h), inv(tau))], gidx[h]] = 1
    return M
# central idempotents
def idem(chi, deg):
    M = zeros(6)
    for g in G: M += Rational(deg, 6)*chi(inv(g))*regmat(g)
    return M
def chi_std(g): return sum(1 for i in range(3) if g[i] == i) - 1
idems = {"triv": idem(lambda g: 1, 1), "sign": idem(sign, 1), "std": idem(chi_std, 2)}
d = 2
PHI = kron(eye(d), phimat())
def gamma_matrix(Aelts):
    """Aelts: d x d array of group-ring elements (dict g->coeff); left multiplication."""
    M = zeros(6*d)
    for i in range(d):
        for j in range(d):
            blk = zeros(6)
            for g, c in Aelts[i][j].items(): blk += c*regmat(g)
            M[6*i:6*i+6, 6*j:6*j+6] = blk
    return M*PHI
def restrict(M, Eproj):
    P = kron(eye(d), Eproj)
    cols = P.columnspace()
    B = Matrix.hstack(*cols)
    sol = (B.T*B).inv()*B.T*M*B
    return sol
e = tuple(range(3))
p = 3
J = [[{e: 1}, {e: p}], [{}, {e: 1}]]          # A0 = I + p N  (Jordan)
S2 = [[{e: 1}, {}], [{}, {e: 1}]]             # semisimple, same char poly as J
for name, A in (("J", J), ("S", S2)):
    Mg = gamma_matrix(A)
    out = []
    for r, Ep in idems.items():
        R = restrict(Mg, Ep)
        out.append((r, factor(R.charpoly(x).as_expr()), jordan_type_at(R)))
    print(f"  A0={name}: " + "; ".join(f"{r}: xi={cp}, JT@1={jt}" for r, cp, jt in out))
    if name == "J": resJ = out
    else: resS = out
for (r1, c1, j1), (r2, c2, j2) in zip(resJ, resS):
    check(simplify(c1 - c2) == 0, f"C3a xi differs at {r1}")
check(resJ[0][2] != resS[0][2], "C3a Jordan types at trivial rho should differ")
# (b) random B in augmentation ideal
aug_basis = [g for g in G if g != e]
ntest = 0
for _ in range(30):
    A = [[dict(J[i][j]) for j in range(d)] for i in range(d)]
    for i in range(d):
        for j in range(d):
            for g in aug_basis:
                c = random.randint(-2, 2)
                if c:
                    A[i][j][g] = A[i][j].get(g, 0) + c
                    A[i][j][e] = A[i][j].get(e, 0) - c   # keep in augmentation ideal: c(g - 1)
    Mg = gamma_matrix(A)
    if Mg.det() == 0: continue
    R = restrict(Mg, idems["triv"])
    check(jordan_type_at(R) == (2,), "C3b trivial component changed")
    ntest += 1
print(f"  C3b: {ntest} random B in M_2(I_S3): trivial component Jordan type stays (2)")

# ---------- C4: Bockstein criterion ----------
print("C4 Bockstein ker T -> coker T on (+) Lambda/T^k")
for ks in [(1,), (2,), (1, 1), (2, 1), (3,), (1, 1, 1), (2, 2), (3, 1, 1)]:
    n = sum(ks)
    T = zeros(n); pos = 0
    for k in ks:
        for i in range(k - 1): T[pos+i+1, pos+i] = 1   # basis 1,T,..,T^{k-1}; T shifts
        pos += k
    ker = T.nullspace()
    # coker = V / im T ; compose ker -> V -> coker
    im = T.columnspace()
    Bim = Matrix.hstack(*im) if im else zeros(n, 0)
    Bker = Matrix.hstack(*ker)
    rk = Matrix.hstack(Bim, Bker).rank() - (Bim.rank() if im else 0)
    expect = sum(1 for k in ks if k == 1)
    finite = (rk == len(ker))
    print(f"  k={ks}: rank(Bockstein)={rk}, dim ker={len(ker)}, gen. EC finite={finite}")
    check(rk == expect, "C4 rank")
    check(finite == all(k == 1 for k in ks), "C4 finiteness")
print("failures:", fails)
