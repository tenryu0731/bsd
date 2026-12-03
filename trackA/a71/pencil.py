"""A-71: pencils of heights (Bocksteins) x*H1 + y*H2 on Sel, exact arithmetic over Q.

Checks (predictions recorded in log/A.md A740 before running):
 N1  even pencils (H1 symmetric + H2 alternating, or tau-graded H2) :
     P(x,-y) = P(x,y); multiplicity of root [1:0] is even;
     P squarefree of degree n  ==>  det H1 != 0   (expect 0 failures)
 N1b multiplicity of root [0:1] >= dim ker H2, with equality iff det(H1|ker H2) != 0
 N2  general regular pencil with rational roots: span of kernels at roots = n
     <=> pencil semisimple (geom mult = alg mult at every root)  (expect 0 failures)
 N3  distinct roots ==> semisimple (0 failures); semisimple =/=> distinct roots
     (witness H1 = H2 = I)
 N4  planes of two alternating directions: det(x A1 + y A2) is 0 (n odd) or a square
"""
import random
import sympy as sp

random.seed(71)
x, y = sp.symbols('x y')


def rnd(n, m, lo=-3, hi=3):
    return sp.Matrix(n, m, lambda i, j: random.randint(lo, hi))


def rand_sym(n, rank=None):
    if rank is None:
        rank = n
    B = rnd(n, rank)
    D = sp.diag(*[random.choice([-2, -1, 1, 2, 3]) for _ in range(rank)]) if rank else sp.zeros(0)
    return B * D * B.T if rank else sp.zeros(n)


def rand_alt(n, rank=None):
    M = rnd(n, n)
    A = M - M.T
    if rank is not None and rank < n:
        C = rnd(n, rank)
        K = rnd(rank, rank)
        K = K - K.T
        A = C * K * C.T
    return A


def binform(H1, H2):
    return sp.Poly(sp.expand((x * H1 + y * H2).det()), x, y)


def mult_at(P, which):
    """multiplicity of root [1:0] (which='x': lowest power of y) or [0:1] (lowest power of x)."""
    if P.is_zero:
        return None
    idx = 1 if which == 'x' else 0
    return min(m[idx] for m in P.monoms())


def squarefree_deg_n(P, n):
    if P.is_zero:
        return False
    if P.total_degree() != n:
        return False
    # binary form squarefree <=> discriminant of dehomogenisation != 0 and multiplicity at [1:0] <= 1
    f = sp.Poly(P.as_expr().subs(x, 1), y)
    if mult_at(P, 'x') > 1:
        return False
    # roots of f in P^1 \ [1:0] side: f has degree n - mult_at([0:1])... use gcd with derivative
    g = sp.gcd(f.as_expr(), sp.diff(f.as_expr(), y))
    return sp.degree(g, y) == 0 if g != 0 else False


def restricted_det(H1, K):
    if K.shape[1] == 0:
        return 1
    return (K.T * H1 * K).det()


fails = {}
def bump(k):
    fails[k] = fails.get(k, 0) + 1

stats = {'N1_cases': 0, 'N1_sqfree': 0, 'N1_detH0': 0, 'N1b_cases': 0}

# ---- N1, N1b: symmetric + alternating, and tau-graded
for trial in range(600):
    n = random.randint(1, 6)
    kind = random.choice(['alt', 'graded'])
    rH = random.choice([n, n, n - 1 if n > 1 else n, max(n - 2, 0)])
    if kind == 'alt':
        H1 = rand_sym(n, rH)
        H2 = rand_alt(n, random.choice([None, None, max(n - 3, 0)]))
    else:
        sp_ = random.randint(0, n)
        sm = n - sp_
        Ap = rand_sym(sp_, sp_ if random.random() < .8 else max(sp_ - 1, 0)) if sp_ else sp.zeros(0)
        Am = rand_sym(sm, sm if random.random() < .8 else max(sm - 1, 0)) if sm else sp.zeros(0)
        H1 = sp.diag(Ap, Am) if sp_ and sm else (Ap if sp_ else Am)
        B = rnd(sp_, sm)
        H2 = sp.zeros(n)
        H2[:sp_, sp_:] = B
        H2[sp_:, :sp_] = B.T
    P = binform(H1, H2)
    stats['N1_cases'] += 1
    if P.is_zero:
        continue
    Pm = sp.Poly(P.as_expr().subs(y, -y), x, y)
    if sp.expand(Pm.as_expr() - P.as_expr()) != 0:
        bump('N1_even')
    mx = mult_at(P, 'x')
    if mx % 2 != 0:
        bump('N1_mult_cyc_even')
    detH = H1.det()
    if detH == 0:
        stats['N1_detH0'] += 1
    if squarefree_deg_n(P, n):
        stats['N1_sqfree'] += 1
        if detH == 0:
            bump('N1_D_implies_Sch')
    # N1b
    if P.total_degree() == n:
        K = sp.Matrix.hstack(*H2.nullspace()) if H2.nullspace() else sp.zeros(n, 0)
        k = K.shape[1]
        m0 = mult_at(P, 'y')
        stats['N1b_cases'] += 1
        if m0 < k:
            bump('N1b_ge')
        if (m0 == k) != (restricted_det(H1, K) != 0):
            bump('N1b_eq')

# ---- N2, N3: general regular pencils built from Weierstrass form with rational roots
def jordan(lam, size):
    J = sp.eye(size) * lam
    for i in range(size - 1):
        J[i, i + 1] = 1
    return J

stats.update({'N2_cases': 0, 'N3_distinct': 0, 'N3_ss_not_distinct': 0})
for trial in range(400):
    blocks = []
    n = 0
    while n < random.randint(2, 6):
        lam = random.choice([0, 1, -1, 2, sp.Rational(1, 2), 3])
        size = random.choice([1, 1, 1, 2, 3])
        blocks.append((lam, size))
        n += size
    J = sp.diag(*[jordan(l, s) for l, s in blocks])
    # pencil x*I + y*(-J)?  use members x*E + y*F with E = I, F = -J : root (x:y) with x - y*lam = 0 -> [lam:1]
    E0, F0 = sp.eye(n), -J
    # random change of basis on both sides and of the (x,y)-plane basis (keeps roots rational)
    Q = rnd(n, n)
    R = rnd(n, n)
    if Q.det() == 0 or R.det() == 0:
        continue
    a, b, c, d = [random.randint(-2, 2) for _ in range(4)]
    if a * d - b * c == 0:
        continue
    H1 = Q * (a * E0 + b * F0) * R
    H2 = Q * (c * E0 + d * F0) * R
    P = binform(H1, H2)
    if P.is_zero:
        bump('N2_singular_unexpected')
        continue
    stats['N2_cases'] += 1
    # roots: factor P into linear forms over Q
    fac = sp.factor_list(P.as_expr())[1]
    span = []
    ss = True
    for f, e in fac:
        fp = sp.Poly(f, x, y)
        if fp.total_degree() != 1:
            bump('N2_nonlinear_factor')
            continue
        cx, cy = fp.coeff_monomial(x), fp.coeff_monomial(y)
        # root point [X:Y] with cx*X + cy*Y = 0
        X, Y = cy, -cx
        M = X * H1 + Y * H2
        ker = M.nullspace()
        span += ker
        if len(ker) != e:
            ss = False
    dimspan = sp.Matrix.hstack(*span).rank() if span else 0
    if (dimspan == n) != ss:
        bump('N2_span_iff_ss')
    true_ss = all(s == 1 for _, s in blocks)
    if ss != true_ss:
        bump('N2_ss_detect')
    distinct = all(e == 1 for _, e in fac)
    if distinct:
        stats['N3_distinct'] += 1
        if not ss:
            bump('N3_distinct_implies_ss')
    if ss and not distinct:
        stats['N3_ss_not_distinct'] += 1

# witness H1 = H2 = I
P = binform(sp.eye(2), sp.eye(2))
w_ss = (sp.eye(2) - sp.eye(2)).nullspace()
print('witness H1=H2=I (n=2): P =', sp.factor(P.as_expr()), '; ker at root [1:-1] dim =', len(w_ss))

# ---- N4: two alternating directions
stats['N4_cases'] = 0
for trial in range(150):
    n = random.randint(1, 6)
    A1, A2 = rand_alt(n), rand_alt(n)
    D = sp.expand((x * A1 + y * A2).det())
    stats['N4_cases'] += 1
    if n % 2 == 1:
        if D != 0:
            bump('N4_odd_zero')
    else:
        if D != 0:
            fl = sp.factor_list(D)
            if any(e % 2 for _, e in fl[1]) or (fl[0] < 0):
                # allow squares up to a square constant
                const = fl[0]
                ok = all(e % 2 == 0 for _, e in fl[1]) and sp.sqrt(const).is_rational
                if not ok:
                    bump('N4_square')

print('stats', stats)
print('failures', fails if fails else 0)
