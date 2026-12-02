"""A-47: false Tate (Kummer, twist-1) direction as a litmus world inside Q.  Exact checks (sympy / GF(p)).

Predictions recorded BEFORE running (log/A.md A500):
  (Q1) aff_1 relation [e,f] = f  (gamma h gamma^-1 = h^chi(gamma), e = log gamma / log chi(gamma), f = log h):
       every solution f is nilpotent and maps the generalized e-eigenspace V_lam into V_{lam+1};
       on V_lam -> V_{lam+1} it intertwines the nilpotent parts (f n = n' f).            100%
  (Q2) independence: there are aff_1 models with (a) e semisimple on V_0 and f != 0 into and out of V_0,
       (b) e non-semisimple on V_0 and f != 0, (c) e non-semisimple on V_0 and f = 0.     100%
  (Q3) first-order extension 0 -> X_H(1) -> X/T_H^2 -> X_H -> 0 of Lambda(Gamma)-modules always splits
       when spec(chi g) and spec(g) are disjoint; a non-split class exists only if some eigenvalue
       ratio equals chi(gamma) (twist coincidence).                                        95%
  (Q4) Kummer derived pairing pairs omega^i with omega^{1-i}; no i with 2i = 1 mod (p-1) for odd p,
       so no isotypic piece is self-dual; the cyclotomic pairing pairs omega^i with omega^{-i}
       (self-dual at i = 0 and (p-1)/2).                                                    100%
  (Q5) chi-twisted equivariant bilinear forms on a Gal(F_1/Q)-module over GF(p) vanish on the
       invariant (Q-rational) part; untwisted ones need not.                                100%
"""
import random
import sympy as sp

random.seed(47)
fails = 0


def report(name, ok):
    global fails
    print(f"{name}: {'ok' if ok else 'FAIL'}")
    if not ok:
        fails += 1


def jordan(lam, k):
    return sp.Matrix(k, k, lambda i, j: lam if i == j else (1 if j == i + 1 else 0))


def blockdiag(*bs):
    return sp.diag(*bs)


def rand_inv(n):
    while True:
        P = sp.Matrix(n, n, lambda i, j: random.randint(-3, 3))
        if P.det() != 0:
            return P


# ---------- M1: solutions of [e,f] = f ----------
def solve_f(e):
    n = e.shape[0]
    xs = sp.symbols(f"x0:{n*n}")
    F = sp.Matrix(n, n, xs)
    eqs = list(e * F - F * e - F)
    sol = sp.linsolve(eqs, xs)
    (vec,) = list(sol)
    free = sorted(set().union(*[sp.Matrix(vec).free_symbols]), key=str)
    return F.subs(dict(zip(xs, vec))), free


def gen_eigspace(e, lam):
    n = e.shape[0]
    return ((e - lam * sp.eye(n)) ** n).nullspace()


m1_cases = [
    [(0, 2), (1, 1), (-1, 1)],
    [(0, 2), (1, 2), (2, 1)],
    [(0, 1), (sp.Rational(1, 2), 2), (sp.Rational(3, 2), 1)],
    [(0, 3), (1, 1)],
    [(0, 1), (0, 1), (1, 1), (5, 1)],
]
ok_all = True
cnt = 0
for blocks in m1_cases:
    e0 = blockdiag(*[jordan(l, k) for l, k in blocks])
    for _ in range(2):
        P = rand_inv(e0.shape[0])
        e = P * e0 * P.inv()
        F, free = solve_f(e)
        n = e.shape[0]
        for _t in range(3):
            Fv = F.subs({s: random.randint(-4, 4) for s in free})
            cnt += 1
            if not (Fv ** n).is_zero_matrix:
                ok_all = False
            lams = set(l for l, _ in blocks)
            for lam in lams:
                for v in gen_eigspace(e, lam):
                    w = Fv * v
                    if w.is_zero_matrix:
                        continue
                    if not ((e - (lam + 1) * sp.eye(n)) ** n * w).is_zero_matrix:
                        ok_all = False
            # intertwining of nilpotent parts: f (e - lam) = (e - lam - 1) f on V_lam
            for lam in lams:
                for v in gen_eigspace(e, lam):
                    lhs = Fv * (e - lam * sp.eye(n)) * v
                    rhs = (e - (lam + 1) * sp.eye(n)) * Fv * v
                    if not (lhs - rhs).is_zero_matrix:
                        ok_all = False
report(f"M1 [e,f]=f: f nilpotent, V_lam -> V_lam+1, intertwines nilpotent parts ({cnt} cases)", ok_all)

# ---------- M2: independence of e-semisimplicity on V_0 from f ----------
# basis order: V_-1 | V_0 | V_1
def check_aff(e, f):
    return (e * f - f * e - f).is_zero_matrix


# (a) e semisimple: eigenvalues -1, 0, 1 ; f: chain -1 -> 0 -> 1
ea = sp.diag(-1, 0, 1)
fa = sp.Matrix([[0, 0, 0], [1, 0, 0], [0, 1, 0]])
# (b) e Jordan on V_0 = <a, b> (e b = a), V_1 = <c>; f b = c, f a = 0 forced
eb = sp.Matrix([[0, 1, 0], [0, 0, 0], [0, 0, 1]])
fb = sp.Matrix([[0, 0, 0], [0, 0, 0], [0, 1, 0]])
# (c) e Jordan on V_0, f = 0
ec = jordan(0, 2)
fc = sp.zeros(2, 2)
okb = check_aff(ea, fa) and check_aff(eb, fb) and check_aff(ec, fc)
# forced vanishing in (b): solve with general f, check f(a) = 0 for all solutions
Fb, freeb = solve_f(eb)
forced = (Fb * sp.Matrix([1, 0, 0])).is_zero_matrix
semis_a = sp.Matrix(ea).is_diagonalizable()
semis_b = not eb[:2, :2].is_diagonalizable()
report("M2 models (a) ss+f!=0, (b) Jordan+f!=0, (c) Jordan+f=0 are aff_1-reps", okb and semis_a and semis_b)
report("M2' in (b) every solution kills the radical a = e b (f n = n' f with V_1 semisimple)", forced)

# ---------- M3: first-order extension X/T_H^2 splits unless twist coincidence ----------
c = sp.Integer(4)  # chi(gamma) for p = 3, gamma generator of 1+3Z_3

def ext_splits_always(g):
    """block [[c g, phi],[0, g]] ~ split for every phi  <=>  Sylvester map Y -> c g Y - Y g surjective."""
    n = g.shape[0]
    ys = sp.symbols(f"y0:{n*n}")
    Y = sp.Matrix(n, n, ys)
    M = sp.Matrix([[sp.diff(expr, y) for y in ys] for expr in list(c * g * Y - Y * g)])
    return M.rank() == n * n

g_generic = blockdiag(jordan(1, 2), sp.Matrix([[sp.Integer(7)]]))      # Sch fails at T=0, other root 7
g_coinc = blockdiag(jordan(1, 2), sp.Matrix([[c]]))                   # root at chi(gamma): twist +1 coincidence
g_coinc2 = blockdiag(sp.Matrix([[1]]), sp.Matrix([[1 / c]]))          # root at chi(gamma)^-1
r1 = ext_splits_always(g_generic)
r2 = ext_splits_always(g_coinc)
r3 = ext_splits_always(g_coinc2)
report("M3 generic spectrum: every first-order extension splits", r1)
report("M3 twist coincidence (root chi(gamma) or chi(gamma)^-1): non-split classes exist", (not r2) and (not r3))

# ---------- M4: isotypic shift ----------
ok4 = True
for p in sp.primerange(3, 200):
    m = p - 1
    kummer_selfdual = [i for i in range(m) if (2 * i - 1) % m == 0]
    cyc_selfdual = [i for i in range(m) if (2 * i) % m == 0]
    if kummer_selfdual or sorted(cyc_selfdual) != [0, m // 2]:
        ok4 = False
report("M4 Kummer pairing omega^i x omega^(1-i): no self-dual piece; cyclotomic: i = 0, (p-1)/2 (p < 200)", ok4)

# ---------- M5: chi-twisted equivariant forms vanish on invariants (GF(p)) ----------
ok5 = True
cnt5 = 0
for p in [5, 7, 11]:
    F = sp.GF(p)
    m = p - 1
    gen = sp.primitive_root(p)
    # module: regular representation of the cyclic group (Z/p)^x of order m over GF(p), plus a trivial summand
    n = m + 1
    R = sp.zeros(n, n)
    for i in range(m):
        R[(i + 1) % m, i] = 1
    R[m, m] = 1
    for twist, expect_zero in [(gen, True), (1, False)]:
        bs = sp.symbols(f"b0:{n*n}")
        B = sp.Matrix(n, n, bs)
        eqs = list(R.T * B * R - twist * B)
        A = sp.Matrix([[sp.diff(q, b) for b in bs] for q in eqs])
        # nullspace mod p
        Ap = A.applyfunc(lambda t: int(t) % p)
        from sympy.polys.matrices import DomainMatrix
        dm = DomainMatrix.from_Matrix(Ap).convert_to(F)
        ns = dm.nullspace().to_Matrix()
        # invariant vectors: ker(R - 1) mod p
        inv = DomainMatrix.from_Matrix((R - sp.eye(n)).applyfunc(lambda t: int(t) % p)).convert_to(F).nullspace().to_Matrix()
        allzero = True
        for row in range(ns.shape[0]):
            Bv = sp.Matrix(n, n, list(ns.row(row)))
            for i in range(inv.shape[0]):
                for j in range(inv.shape[0]):
                    val = (inv.row(i) * Bv * inv.row(j).T)[0] % p
                    if val != 0:
                        allzero = False
        cnt5 += 1
        if allzero != expect_zero:
            ok5 = False
report(f"M5 chi-twisted forms vanish on invariants, untwisted do not ({cnt5} cases, p = 5, 7, 11)", ok5)

print(f"failures: {fails}")
