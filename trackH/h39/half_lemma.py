"""H-39: random falsification test of the unified 'half' lemma (lemma U).

Setting: V = F_p^n, beta(x,y) = x^T B y with B^T = e1*B nondegenerate,
N with beta(Nx,y) = eps*beta(x,Ny)  <=>  N = B^{-1} M with M^T = e1*eps*M.
Claims tested (exact arithmetic mod p):
 (a) primary components V_f = ker f(N)^k satisfy beta(V_f, V_g) = 0 unless g ~ f^eps, f^eps(x) := f(eps*x).
 (b) for eps = -1, every V_f with f !~ f^- is totally isotropic (CM-type pair, e.g. J^2 = -D);
     forced isotropic dimension = sum over pairs {f, f^-} of dim V_f.
 (c) counter-model eps = +1 semisimple-generic: each V_f is nondegenerate, no isotropy is forced.
 (d) CM model of A-39: J = B^{-1}M with J^2 = -D built explicitly; ker(log) = V_{-c} is a Lagrangian.
"""
import random, sys
from sympy import Poly, symbols, Matrix
X = symbols('x')
p = 10007  # prime
random.seed(39)

def mat_mul(A, B):
    n, m, k = len(A), len(B[0]), len(B)
    return [[sum(A[i][t]*B[t][j] for t in range(k)) % p for j in range(m)] for i in range(n)]

def inv(A):
    n = len(A); M = [row[:] + [int(i == j) for j in range(n)] for i, row in enumerate(A)]
    for c in range(n):
        r = next((r for r in range(c, n) if M[r][c] % p), None)
        if r is None: return None
        M[c], M[r] = M[r], M[c]
        iv = pow(M[c][c], p-2, p); M[c] = [v*iv % p for v in M[c]]
        for r2 in range(n):
            if r2 != c and M[r2][c]:
                f = M[r2][c]; M[r2] = [(a - f*b) % p for a, b in zip(M[r2], M[c])]
    return [row[n:] for row in M]

def nullspace(A):
    n = len(A[0]); M = [row[:] for row in A]; piv = []; r = 0
    for c in range(n):
        rr = next((i for i in range(r, len(M)) if M[i][c] % p), None)
        if rr is None: continue
        M[r], M[rr] = M[rr], M[r]; iv = pow(M[r][c], p-2, p); M[r] = [v*iv % p for v in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c]:
                f = M[i][c]; M[i] = [(a - f*b) % p for a, b in zip(M[i], M[r])]
        piv.append(c); r += 1
    free = [c for c in range(n) if c not in piv]; basis = []
    for fc in free:
        v = [0]*n; v[fc] = 1
        for i, pc in enumerate(piv): v[pc] = (-M[i][fc]) % p
        basis.append(v)
    return basis

def rank(A):
    return len(A[0]) - len(nullspace(A)) if A else 0

def rand_form(n, e):  # e-symmetric
    while True:
        S = [[0]*n for _ in range(n)]
        for i in range(n):
            for j in range(i, n):
                v = random.randrange(p)
                if i == j: S[i][i] = v if e == 1 else 0
                else: S[i][j] = v; S[j][i] = (e*v) % p
        if inv(S) is not None: return S

def poly_at(coeffs, N):  # coeffs high->low
    n = len(N); R = [[0]*n for _ in range(n)]
    for c in coeffs:
        R = mat_mul(R, N)
        for i in range(n): R[i][i] = (R[i][i] + c) % p
    return R

def mpow(A, k):
    n = len(A); R = [[int(i == j) for j in range(n)] for i in range(n)]
    for _ in range(k): R = mat_mul(R, A)
    return R

def primary(N):
    cp = Matrix(N).charpoly(X).as_expr()
    fl = Poly(cp, X, modulus=p).factor_list()[1]
    comps = []
    for f, k in fl:
        co = [int(c) % p for c in Poly(f, X, modulus=p).all_coeffs()]
        lead = pow(co[0], p-2, p); co = [c*lead % p for c in co]
        comps.append((tuple(co), nullspace(mpow(poly_at(co, N), k))))
    return comps

def twist(co, eps):  # f(eps x) normalized monic
    d = len(co) - 1; t = [c * (eps ** (d - i)) % p for i, c in enumerate(co)]
    lead = pow(t[0], p-2, p); return tuple(c*lead % p for c in t)

def gram(B, U, W):
    return [[sum(u[i]*B[i][j]*w[j] for i in range(len(u)) for j in range(len(w))) % p for w in W] for u in U]

def run(n, e1, eps, trials):
    bad = 0; forced = []; nondeg_ok = 0; selfp = 0
    for _ in range(trials):
        B = rand_form(n, e1); M = rand_form(n, e1*eps) if not (e1*eps == -1 and n % 2) else None
        if M is None:  # odd alternating M is singular; allow singular M
            M = [[0]*n for _ in range(n)]
            for i in range(n):
                for j in range(i+1, n):
                    v = random.randrange(p); M[i][j] = v; M[j][i] = (-v) % p
        N = mat_mul(inv(B), M)
        comps = primary(N); fi = 0
        for a, (f, Vf) in enumerate(comps):
            for b, (g, Vg) in enumerate(comps):
                G = gram(B, Vf, Vg)
                if any(any(r) for r in G) and g != twist(f, eps): bad += 1
            if twist(f, eps) != f:
                fi += len(Vf)
            else:
                selfp += 1
                if rank(gram(B, Vf, Vf)) == len(Vf): nondeg_ok += 1
        forced.append(fi // 2)
    return bad, forced, (nondeg_ok, selfp)

print("p =", p)
for (n, e1, eps) in [(4,1,-1),(5,1,-1),(6,1,-1),(4,-1,-1),(6,-1,1),(5,1,1),(6,1,1),(6,-1,-1)]:
    bad, forced, nd = run(n, e1, eps, 12)
    print(f"n={n} beta {'sym' if e1==1 else 'alt'} eps={eps:+d}: violations of (a) = {bad}; "
          f"forced Lagrangian dim from pairs f<->f^eps (half of their total) = {sorted(set(forced))}; "
          f"self-paired components nondegenerate = {nd[0]}/{nd[1]}")

# (d) CM model: K = Q(sqrt(-7)), p = 10007; -7 is a square mod p?
D = 7; c = next((t for t in range(1, p) if (t*t + D) % p == 0), None)
print("sqrt(-7) mod p =", c)
if c:
    m = 3; n = 2*m
    # Gamma (x) Q_p = K-module of rank m; J = multiplication by sqrt(-D) in a Q-basis {g_i, sqrt(-D) g_i}
    J = [[0]*n for _ in range(n)]
    for i in range(m): J[m+i][i] = 1; J[i][m+i] = (-D) % p
    # functorial (Rosati) form: h(alpha x, y) = h(x, conj(alpha) y) i.e. h(Jx,y) = -h(x,Jy)
    # general such symmetric h: H with J^T H = -H J ; solve linear system for random member
    unknowns = [(i, j) for i in range(n) for j in range(i, n)]
    rows = []
    for a in range(n):
        for b in range(n):
            row = [0]*len(unknowns)
            for k, (i, j) in enumerate(unknowns):
                # (J^T H)_{ab} + (H J)_{ab} = sum_t J[t][a] H[t][b] + H[a][t] J[t][b]
                for t in range(n):
                    for (u, v) in {(i, j), (j, i)}:
                        if (t, b) == (u, v): row[k] = (row[k] + J[t][a]) % p
                        if (a, t) == (u, v): row[k] = (row[k] + J[t][b]) % p
            rows.append(row)
    sol = nullspace(rows); print("dim of Rosati-compatible symmetric forms:", len(sol))
    ok = 0
    for _ in range(10):
        coeff = [random.randrange(p) for _ in sol]
        H = [[0]*n for _ in range(n)]
        for s, cf in zip(sol, coeff):
            for k, (i, j) in enumerate(unknowns):
                H[i][j] = (H[i][j] + cf*s[k]) % p; H[j][i] = H[i][j]
        Vp = nullspace([[ (J[i][j] - (c if i == j else 0)) % p for j in range(n)] for i in range(n)])
        Vm = nullspace([[ (J[i][j] + (c if i == j else 0)) % p for j in range(n)] for i in range(n)])
        iso = not any(any(r) for r in gram(H, Vp, Vp)) and not any(any(r) for r in gram(H, Vm, Vm))
        ok += iso and len(Vp) == len(Vm) == m
    print(f"CM model: eigenspaces of J are Lagrangians (dim {m} each) for 10/10 random Rosati forms:", ok)
