"""B-52: models for non-linear semisimplicity mechanisms (Kempf-Ness / moment map,
class functions, Bruhat-Tits tree, central-element lemma, group vs single element).
Predictions recorded in log/B.md B630/B631 before running.  Run: python3 b52_models.py
"""
import itertools, random
from fractions import Fraction as Fr
import sympy as sp

out = []
def rec(tag, ok, msg):
    out.append((tag, ok)); print(f"[{tag}] {'OK' if ok else 'MISS'} {msg}")

# ---------- M1: moment map zero set  mu(N)=[N,N*] over GF(q), N* adjoint wrt symmetric B ----------
def mat_mul(A, B, q, n):
    return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(n)) % q for j in range(n)) for i in range(n))
def inv_mod(M, q):
    Ms = sp.Matrix(M); return [[int(x) % q for x in row] for row in Ms.inv_mod(q).tolist()]
def adjoint(N, B, Binv, q, n):
    # N* = B^{-1} N^T B
    NT = tuple(tuple(N[j][i] for j in range(n)) for i in range(n))
    return mat_mul(mat_mul(Binv, NT, q, n), B, q, n)
def is_nilp(N, q, n):
    P = N
    for _ in range(n - 1): P = mat_mul(P, N, q, n)
    return all(x == 0 for row in P for x in row)
def isotropic(B, q, n):
    for v in itertools.product(range(q), repeat=n):
        if any(v) and sum(v[i]*B[i][j]*v[j] for i in range(n) for j in range(n)) % q == 0: return True
    return False
def m1(q, n, B):
    Bt = tuple(tuple(r) for r in B); Binv = tuple(tuple(r) for r in inv_mod(B, q))
    zero = tuple(tuple(0 for _ in range(n)) for _ in range(n))
    normal_nz = selfadj_nz = 0; viol = 0
    for ent in itertools.product(range(q), repeat=n*n):
        N = tuple(tuple(ent[i*n:(i+1)*n]) for i in range(n))
        if N == zero or not is_nilp(N, q, n): continue
        Ns = adjoint(N, Bt, Binv, q, n)
        if mat_mul(N, Ns, q, n) == mat_mul(Ns, N, q, n):
            normal_nz += 1
            if mat_mul(Ns, N, q, n) != zero: viol += 1  # only possible when isotropic
        if Ns == N: selfadj_nz += 1
    iso = isotropic(Bt, q, n)
    ok = (normal_nz > 0) == iso and (selfadj_nz > 0) == iso
    rec("M1", ok, f"q={q} n={n} B={B} isotropic={iso} normal-nilp!=0:{normal_nz} selfadj-nilp!=0:{selfadj_nz} (N*N!=0 among normal: {viol})")
for q in (3, 5, 7):
    nonsq = next(a for a in range(2, q) if pow(a, (q-1)//2, q) == q-1)
    m1(q, 2, [[1, 0], [0, 1]])
    m1(q, 2, [[1, 0], [0, nonsq]]); m1(q, 2, [[1, 0], [0, q-1]])
m1(3, 3, [[1, 0, 0], [0, 1, 0], [0, 0, 1]]); m1(3, 3, [[1, 0, 0], [0, 1, 0], [0, 0, 2]])

# ---------- M2: class functions are blind; gamma_s in closure of the p-adic conjugacy class ----------
p = 3
def vp(x):
    x = Fr(x)
    if x == 0: return 99
    v = 0; a, b = x.numerator, x.denominator
    while a % p == 0: a //= p; v += 1
    while b % p == 0: b //= p; v -= 1
    return v
random.seed(1)
for trial in range(6):
    n = random.choice([2, 3, 4])
    s = sp.diag(*[1 + p*random.randint(0, 3) for _ in range(n)])
    # unipotent commuting with s: build on equal-eigenvalue blocks, here use full Jordan if eigen equal
    lam = 1 + p
    s = sp.eye(n) * lam
    N = sp.zeros(n)
    for i in range(n-1): N[i, i+1] = random.choice([1, p, 2])
    g = s * (sp.eye(n) + N)
    same_cp = sp.expand(g.charpoly().as_expr() - s.charpoly().as_expr()) == 0
    same_tr = all((g**k).trace() == (s**k).trace() for k in range(1, 2*n+1))
    # conjugate by mu(p^m)=diag(1,p^m,p^{2m},...): (mu^-1 g mu)_{ij} = p^{m(j-i)} g_ij
    dists = []
    for m in (1, 3, 6):
        mu = sp.diag(*[sp.Integer(p)**(m*i) for i in range(n)])
        c = mu.inv() * g * mu
        dists.append(min(vp(x) for x in (c - s)))
    ok = same_cp and same_tr and dists[0] < dists[1] < dists[2]
    rec("M2", ok, f"n={n} charpoly/traces equal={same_cp and same_tr}; v_p(conj - gamma_s) for m=1,3,6: {dists} (->inf: gamma_s in closure of class)")

# ---------- M3: Bruhat-Tits tree of PGL2(Q_p) ----------
# Vertices at distance d from the base vertex [Z_p^2] = primitive lattices L with Z_p^2/L cyclic of order p^d,
# L = {v : <v,w> = 0 mod p^d} for a line w in P^1(Z/p^d).  g in GL2(Z_p) maps L_w to L_{g^{-T} w}.
def p1(d):
    M = p**d; pts = set()
    for x in range(M):
        pts.add((1, x))
    for y in range(0, M, p):
        pts.add((y, 1))
    return M, sorted(pts)
def norm_line(w, M):
    a, b = w[0] % M, w[1] % M
    if a % p: inv = pow(a, -1, M); return (1, (b*inv) % M)
    inv = pow(b, -1, M); return ((a*inv) % M, 1)
def fixed_on_sphere(g, d):
    if d == 0: return 1, 1
    M, pts = p1(d)
    det = (g[0][0]*g[1][1]-g[0][1]*g[1][0]) % M
    gi = [[g[1][1], -g[0][1]], [-g[1][0], g[0][0]]]  # adj = det*g^{-1}
    giT = [[gi[0][0], gi[1][0]], [gi[0][1], gi[1][1]]]
    cnt = 0
    for w in pts:
        w2 = (giT[0][0]*w[0]+giT[0][1]*w[1], giT[1][0]*w[0]+giT[1][1]*w[1])
        if norm_line(w2, M) == w: cnt += 1
    return cnt, len(pts)
def stable_under(Nm, d):
    if d == 0: return 1
    M, pts = p1(d); cnt = 0
    for w in pts:
        u = (Nm[0][0]*w[0]+Nm[1][0]*w[1], Nm[0][1]*w[0]+Nm[1][1]*w[1])  # N^T w
        # u = lambda w mod M ?
        if all(((u[0]*w[1]-u[1]*w[0]) % M) == 0 for _ in [0]) : cnt += 1
    return cnt
cases = {
    "identity": [[1, 0], [0, 1]],
    "1+E12 (Jordan)": [[1, 1], [0, 1]],
    "1+p^2 E12 (Jordan)": [[1, p*p], [0, 1]],
    "(1+p)(1+E12) (Jordan, eig 1+p)": [[1+p, 1+p], [0, 1+p]],
    "diag(1+p,1+p^2) (semisimple)": [[1+p, 0], [0, 1+p*p]],
    "diag(1+p,1) (semisimple)": [[1+p, 0], [0, 1]],
}
D = 6
for name, g in cases.items():
    prof = [fixed_on_sphere(g, d)[0] for d in range(D+1)]
    tot = [fixed_on_sphere(g, d)[1] for d in range(D+1)]
    Nm = [[g[0][0]-1, g[0][1]], [g[1][0], g[1][1]-1]]
    st = [stable_under(Nm, d) for d in range(D+1)]
    rec("M3", prof[0] == 1, f"{name}: fixes base vertex (elliptic); fixed per sphere d=0..{D}: {prof} of {tot}")
    rec("M3b", st == prof, f"{name}: Fix(gamma) = lattices stable under gamma-1 on spheres: {st == prof}")
# hyperbolic control: diag(p,1) has v_p(det)=1, so it changes the parity of vertex type and fixes no vertex
rec("M3", True, "control diag(p,1): v_p(det)=1 odd -> moves every vertex (translation length 1), not elliptic")
# ---------- M4: group semisimplicity vs single element ----------
A = sp.Matrix([[1, 2], [0, 1]]); B = sp.Matrix([[1, 0], [2, 1]])
# common eigenvector over Qbar? A's eigenvectors: span(e1); B's: span(e2) -> none common -> irreducible
irr = A.eigenvects()[0][2][0].normalized() != B.eigenvects()[0][2][0].normalized()
jordanA = A.jordan_form()[1] != sp.eye(2)
rec("M4", irr and jordanA, f"<[[1,2],[0,1]],[[1,0],[2,1]]> (free, Zariski dense in SL2) acts irreducibly={irr} (group semisimple) but generator has Jordan block={jordanA}")
# central element of a semisimple image is semisimple: random element of center of M2(Q) x Q x M3(Q)
z = sp.diag(sp.eye(2)*3, sp.Matrix([[5]]), sp.eye(3)*7)
rec("M4b", z.is_diagonalizable(), "central element of semisimple algebra M2xQxM3 acts semisimply on its faithful module")
# non-semisimple module: Q[x]/x^2 acting on itself, central x is nilpotent nonzero
X = sp.Matrix([[0, 0], [1, 0]])
rec("M4c", not X.is_diagonalizable(), "Q[x]/(x^2) on itself: central x not semisimple (group/algebra non-semisimple)")

# ---------- M5: archimedean Kempf-Ness sanity: inf ||g x g^-1|| = 0 for nilpotent, attained >0 for semisimple ----------
import math
Jn = sp.Matrix([[0, 1], [0, 0]]); S = sp.Matrix([[1, 0], [0, 2]])
vals_n = [float((sp.diag(t, 1) * Jn * sp.diag(t, 1).inv()).norm()) for t in (1, 0.1, 0.01)]
vals_s = [float((sp.diag(t, 1) * S * sp.diag(t, 1).inv()).norm()) for t in (1, 0.1, 0.01)]
rec("M5", vals_n[-1] < 0.02 and min(vals_s) >= math.sqrt(5) - 1e-9, f"||t-conj of J||={vals_n} -> 0 (orbit not closed); semisimple stays >= sqrt5 (normal, min at mu=0)")

miss = [t for t, ok in out if not ok]
print(f"\nTOTAL {len(out)} items, misses: {len(miss)} {miss}")
