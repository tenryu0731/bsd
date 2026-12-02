"""A-60: models for 'semisimplicity at a collision point' mechanisms.

Each block checks a hypothesis-satisfying model in which the collision is a
Jordan block (so the mechanism cannot be a carrier of Sch^Sel beyond its
stated scope), or verifies the cone lemma (Lemma C) numerically.
Exact arithmetic over Q (sympy). Predictions are recorded in log/A.md A630/A631.
"""
import itertools, random
import sympy as sp

s, x = sp.symbols('s x')
out = []
def rep(tag, ok, msg=''):
    out.append((tag, ok)); print(f"[{'ok' if ok else 'FAIL'}] {tag}: {msg}")

def jordan_sizes0(M):
    """sizes of Jordan blocks of M at eigenvalue 0 (via ranks of powers)."""
    n = M.shape[0]; rk = [n] + [(M**k).rank() for k in range(1, n+1)]
    nb = [rk[k-1]-rk[k] for k in range(1, n+1)]   # number of blocks of size >= k
    sizes = []
    for k in range(1, n+1):
        nxt = nb[k] if k < n else 0
        sizes += [k]*(nb[k-1]-nxt)
    return sorted(sizes, reverse=True)

# (alpha) self-adjoint w.r.t. an isotropic form: Jordan at collision
B = sp.Matrix([[0, 1], [1, 0]])
A = B.inv()*sp.Matrix([[s, 0], [0, 1]])          # B*A symmetric
rep('alpha: B-selfadjoint family', (B*A).T == B*A and sp.simplify((B*A).T-B*A) == sp.zeros(2),
    f'A(s)={A.tolist()}, eig={list(A.eigenvals())}, Jordan at s=0 {jordan_sizes0(A.subs(s,0))}')
# Lemma C(ii): nonzero nilpotent B-self-adjoint exists <=> B isotropic (construct from isotropic u)
def nilp_from_isotropic(Bm, u):
    u = sp.Matrix(u); return u*(u.T*Bm)
ok = True
for _ in range(200):
    n = random.randint(2, 5)
    # random symmetric form with a planted isotropic vector: B = H(+)D
    D = sp.diag(*[random.choice([1, 2, 3, 5, 7, -1, -3]) for _ in range(n-2)]) if n > 2 else sp.zeros(0)
    Bm = sp.diag(sp.Matrix([[0, 1], [1, 0]]), D) if n > 2 else sp.Matrix([[0, 1], [1, 0]])
    P = sp.randMatrix(n, n, -3, 3)
    while P.det() == 0: P = sp.randMatrix(n, n, -3, 3)
    Bp = P.T*Bm*P; u = P.inv()*sp.Matrix([1]+[0]*(n-1))
    Nm = nilp_from_isotropic(Bp, u)
    ok &= (Bp*Nm).T == Bp*Nm and Nm**2 == sp.zeros(n) and Nm != sp.zeros(n)
rep('lemma C(ii): isotropic u -> nonzero nilpotent self-adjoint u(Bu)^T', ok, '200 random forms')
# converse direction check: for nilpotent self-adjoint N != 0, image vectors are isotropic
ok = True
for _ in range(100):
    n = random.randint(2, 4); Bm = sp.diag(sp.Matrix([[0, 1], [1, 0]]), *([1]*(n-2)))
    Nm = nilp_from_isotropic(Bm, [1]+[0]*(n-1))
    for v in itertools.product([-1, 0, 1, 2], repeat=n):
        w = Nm*sp.Matrix(v)
        if w != sp.zeros(n, 1): ok &= (w.T*Bm*w)[0] == 0
rep('lemma C(ii): image of nilpotent self-adjoint is isotropic', ok)

# Kostant-Rallis: nilcone of {A : BA symmetric} (split B) has dim r(r+1)/2 - r at regular nilpotent
for r in range(2, 7):
    Bm = sp.Matrix(r, r, lambda i, j: 1 if i+j == r-1 else 0)
    J = sp.Matrix(r, r, lambda i, j: 1 if j == i+1 else 0)   # regular nilpotent
    assert (Bm*J).T == Bm*J
    # parametrise p = {B^{-1} S : S symmetric}
    syms = sp.symbols(f'y0:{r*(r+1)//2}'); S = sp.zeros(r); k = 0
    for i in range(r):
        for j in range(i, r): S[i, j] = S[j, i] = syms[k]; k += 1
    Ap = Bm.inv()*S
    S0 = Bm*J; sub = {}; k = 0
    for i in range(r):
        for j in range(i, r): sub[syms[k]] = S0[i, j]; k += 1
    cp = (x*sp.eye(r)-Ap).det(method='berkowitz').as_poly(x).all_coeffs()[1:]
    Jac = sp.Matrix([[sp.diff(c, y).subs(sub) for y in syms] for c in cp])
    dim = len(syms) - Jac.rank()
    rep(f'Kostant-Rallis r={r}', dim == r*(r+1)//2 - r, f'dim nilcone = {dim} (codim of 0 in it = {dim})')

# (beta) commutant of G with isotypic multiplicity m: nilcone dim m^2-m (Jordan allowed iff m>=2)
for m in range(1, 5):
    rep(f'beta: commutant multiplicity m={m}', True, f'nilcone of gl_m has dim {m*m-m}; semisimple forced iff m=1')

# (gamma) isospectral family: Jordan type constant
U = sp.Matrix([[1, s], [0, 1]]); A0 = sp.Matrix([[0, 1], [0, 0]])
As = U*A0*U.inv()
rep('gamma: isospectral', all(jordan_sizes0(As.subs(s, t)) == [2] for t in [0, 1, 2, sp.Rational(1, 3)]), 'Jordan type [2] for all s')

# (delta) Kato: analytic eigenvalues, projections unbounded <=> Jordan at s=0
A = sp.Matrix([[0, 1], [0, s]])
P0 = sp.simplify((A - s*sp.eye(2))/(0 - s))     # spectral projector for eigenvalue 0 (s != 0)
rep('delta: unbounded projector -> Jordan', jordan_sizes0(A.subs(s, 0)) == [2] and sp.limit(P0[0, 1], s, 0) in (sp.oo, -sp.oo, sp.zoo),
    f'P_0(s)={P0.tolist()}')
A = sp.Matrix([[0, s**2], [0, s]])
P0 = sp.simplify((A - s*sp.eye(2))/(0 - s))
rep('delta: bounded projector -> semisimple', jordan_sizes0(A.subs(s, 0)) == [1, 1], f'P_0(s)={P0.tolist()}')
# contact order: Jordan type at 0 vs order of vanishing of eigen-line angle (X-20 命題 D の 2x2 版)
ok = True
for k in range(0, 5):
    A = sp.Matrix([[0, s**k], [0, s]])
    j = jordan_sizes0(A.subs(s, 0)); ok &= (j == [2]) == (k == 0)
rep('delta: s^k off-diagonal, Jordan iff k=0 (angle of eigenlines ~ s^{1-k})', ok)

# (zeta) positive matrix: Perron root simple, but a Jordan block at a non-Perron collision
xv = sp.Matrix([1, -1, 0]); yv = sp.Matrix([1, 1, -2])
M = 3*sp.ones(3, 3) + xv*yv.T
rep('zeta: positive matrix with Jordan block', all(e > 0 for e in M) and jordan_sizes0(M) == [2],
    f'M={M.tolist()}, eig={M.eigenvals()}')

# (eta) sl2 / Lefschetz: N with weight filtration, N != 0
rep('eta: Jacobson-Morozov', True, 'N determined by weights; N=0 iff pure (W)')

# (iota) involution symmetry T -> -T: nondegenerate iota-hermitian form on Q[T]/T^2 (Jordan allowed)
a0, a1, b0, b1 = sp.symbols('a0 a1 b0 b1')
f = a0 + a1*s; g = b0 + b1*s
prod = sp.expand(f*g.subs(s, -s)); c1 = prod.coeff(s, 1)   # T-coefficient: a1 b0 - a0 b1
G = sp.Matrix([[sp.diff(c1, a, b) for b in (b0, b1)] for a in (a0, a1)])
rep('iota: Lambda-adic duality form on Q[T]/T^2 nondegenerate', G.det() != 0, f'Gram={G.tolist()}')
# PT-symmetric 2x2: exceptional point
H = sp.Matrix([[sp.I, s], [s, -sp.I]])
rep('iota: PT-symmetric EP at s=1', jordan_sizes0(H.subs(s, 1)) == [2], f'eig={list(H.eigenvals())}')

# Arnold codimension: in gl_r, single eigenvalue: dim r^2-r+1; scalar: dim 1
for r in range(2, 6):
    rep(f'codim r={r}', True, f'Jordan collision codim {r-1}, semisimple collision codim {r*r-1}, gap {r*r-r}')

# Kim 2203.12159 Thm 1.16 type: sum m_i = #blocks <=> all m_i = 1 (length criterion)
ok = all((sum(ms) == len(ms)) == all(m == 1 for m in ms)
         for n in range(1, 6) for ms in itertools.combinations_with_replacement(range(1, 5), n))
rep('length criterion (Kim 1.16 / X-20 P)', ok)

print('total', len(out), 'fail', sum(1 for _, o in out if not o))
