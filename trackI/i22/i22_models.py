"""I-22 stage 2: models for 'alternating pairings on the point Lambda-module' (principle 18, last retry condition).
T7  sign rule for the Heegner distribution theta = sum_sigma sigma z (x) sigma^{-1} over F_p[Gamma_n]:
    if tau z = -eps * sigma0 * z (tau sigma tau^{-1} = sigma^{-1}), the leading coefficient y of theta
    (in M (x) J^rho/J^{rho+1}) is Gamma-invariant and tau y = -eps * (-1)^rho * y.
    Checked on free M = R (x) V (no descent obstruction) and on non-free M = R/(x^a) (x) V.
T8  rank-parity-violating worlds of I-21 T4 extended by point-module data
    (Heegner distribution order rho = varrho/2, sign of the universal-norm line, pointness of y):
    every known constraint holds; the point version of the Bertolini-Darmon order conjecture fails,
    the Selmer version holds.
T9  rank-one Hermitian Lambda-adic height: f^iota = +-f forces ord_T f even/odd independently of eps.
Prediction (written before running): T7 0 violations, T8 all constraints satisfied in both placements
of P and BD-point fails, T9 0 violations.
"""
import random, itertools
import sympy as sp
random.seed(2222)
out = []

# ---------------- T7 ----------------
def poly_mod(c, N, p):
    c = [x % p for x in c[:N]] + [0] * max(0, N - len(c))
    return c

def mul(a, b, N, p):
    r = [0] * N
    for i, x in enumerate(a):
        if x == 0: continue
        for j, y in enumerate(b):
            if i + j >= N: break
            r[i + j] = (r[i + j] + x * y) % p
    return r

def gpow(a, N, p):
    # (1+x)^a in F_p[x]/(x^N), a may be negative (mod p^n order)
    base = [1, 1] + [0] * (N - 2)
    r = [1] + [0] * (N - 1)
    e = a % N  # order of group is N = p^n, (1+x)^N = 1 + x^N = 1 here
    for _ in range(e):
        r = mul(r, base, N, p)
    return r

def run_T7(p, n, d, eps, a_trunc, trials=40):
    N = p ** n
    trunc = N if a_trunc is None else a_trunc   # M = R/(x^trunc) (x) V
    G = [gpow(s, N, p) for s in range(N)]       # group elements sigma = gamma^s
    viol = 0; tests = 0; rhos = []
    for _ in range(trials):
        # tau_V: random involution on F_p^d
        while True:
            Q = sp.Matrix(d, d, lambda i, j: random.randint(0, p - 1))
            if Q.det() % p != 0: break
        D = sp.diag(*[random.choice([1, -1]) for _ in range(d)])
        Qi = Q.inv_mod(p)
        TV = (Q * D * Qi).applyfunc(lambda v: v % p)
        s0 = random.randrange(N)
        # M elements: list of d polynomials (coefficient lists length trunc)
        def act(sig_poly, m):  # Gamma action: multiply each component by sigma (poly)
            return [poly_mod(mul(sig_poly, c, N, p), trunc, p)[:trunc] for c in m]
        def iota(c):  # x -> (1+x)^{-1}-1, i.e. sum c_j x^j -> sum c_j ((1+x)^{-1}-1)^j
            y = [(v - (1 if k == 0 else 0)) % p for k, v in enumerate(gpow(-1, N, p))]
            r = [0] * N; pw = [1] + [0] * (N - 1)
            for j, cj in enumerate(c):
                if cj: r = [(r[k] + cj * pw[k]) % p for k in range(N)]
                pw = mul(pw, y, N, p)
            return r[:trunc]
        def tau(m):  # semilinear: tau(lambda v) = iota(lambda) tau_V(v)
            comps = [iota(c + [0] * (N - len(c))) for c in m]
            res = [[0] * trunc for _ in range(d)]
            for i in range(d):
                for j in range(d):
                    t = int(TV[i, j])
                    if t: res[i] = [(res[i][k] + t * comps[j][k]) % p for k in range(trunc)]
            return res
        w = [[random.randrange(p) for _ in range(trunc)] for _ in range(d)]
        # S(w) = -eps sigma0^{-1} tau(w); z = w + S w  => tau z = -eps sigma0 z
        Sw = act(G[(-s0) % N], tau(w)); Sw = [[(-eps * v) % p for v in c] for c in Sw]
        z = [[(a + b) % p for a, b in zip(c1, c2)] for c1, c2 in zip(w, Sw)]
        lhs = tau(z); rhs = act(G[s0], z); rhs = [[(-eps * v) % p for v in c] for c in rhs]
        assert lhs == rhs
        # theta = sum_s sigma^s z (x) sigma^{-s}; expand second factor in basis x^j
        coef = [[[0] * trunc for _ in range(d)] for _ in range(N)]
        for s in range(N):
            sz = act(G[s], z); g = G[(-s) % N]
            for j in range(N):
                if g[j]:
                    for i in range(d):
                        coef[j][i] = [(coef[j][i][k] + g[j] * sz[i][k]) % p for k in range(trunc)]
        rho = next((j for j in range(N) if any(any(c) for c in coef[j])), None)
        if rho is None: continue
        y = coef[rho]; tests += 1; rhos.append(rho)
        # Gamma-invariance of y
        gy = act(G[1], y)
        inv_ok = (gy == y)
        ty = tau(y); sign = (-eps * (-1) ** rho) % p
        sgn_ok = (ty == [[(sign * v) % p for v in c] for c in y])
        if not (inv_ok and sgn_ok): viol += 1
    return tests, viol, sorted(set(rhos))

tot = 0; totv = 0
for (p, n, d, a) in [(3, 1, 1, None), (3, 1, 2, None), (3, 2, 1, None), (5, 1, 2, None), (7, 1, 1, None),
                     (3, 2, 2, 5), (5, 1, 2, 3), (7, 1, 2, 4), (3, 2, 1, 4)]:
    for eps in (1, -1):
        t, v, rh = run_T7(p, n, d, eps, a, trials=25)
        tot += t; totv += v
        out.append(f"T7 p={p} n={n} d={d} trunc={a} eps={eps:+d}: tests={t} violations={v} rho in {rh}")
out.append(f"T7 total tests={tot} violations={totv}")

# ---------------- T8 ----------------
def T8_world(eps, s_plus, s_minus, e, P_basis, U, label, r_plus, r_minus):
    """e: dict r->e_r for finite r (Selmer side, Howard), e_inf=1 line U (vector, tau-sign given).
    Checks: Howard Cor 4.3(d) e_r even for even r; tau-structure: all finite e_r even;
    Conj 4.4 dims; sign rule for line; rho = varrho/2; BD point/Selmer predictions."""
    varrho = sum(r * er for r, er in e.items())
    checks = {}
    checks['e_r even (all finite r, tau-structure)'] = all(er % 2 == 0 for er in e.values())
    checks['s+ + s- = sum e_r + 1'] = (s_plus + s_minus == sum(e.values()) + 1)
    checks['Conj4.4 dim S2 = |s+-s-|'] = (sum(er for r, er in e.items() if r >= 2) + 1 == abs(s_plus - s_minus))
    checks['Conj4.4 e1 = 2 min'] = (e.get(1, 0) == 2 * min(s_plus, s_minus))
    checks['p-parity s+ == (1-eps)/2 mod 2'] = (s_plus % 2 == (1 - eps) // 2)
    rho = varrho // 2
    checks['varrho even'] = (varrho % 2 == 0)
    line_sign = -eps * (-1) ** rho
    checks['sign rule: U in S^{sign}'] = ((line_sign == 1 and U[1] == '+') or (line_sign == -1 and U[1] == '-'))
    checks['BD Selmer order rho = max(s+,s-)-1'] = (rho == max(s_plus, s_minus) - 1)
    bd_point = (rho == max(r_plus, r_minus) - 1)
    rank_parity = ((r_plus % 2) == (1 - eps) // 2)
    pointness = U[0] in P_basis
    out.append(f"T8 {label}: eps={eps:+d} s+={s_plus} s-={s_minus} r+={r_plus} r-={r_minus} e={e} varrho={varrho} rho={rho} "
               f"line_sign={line_sign:+d} y_is_point={pointness} | known constraints ok={all(checks.values())} "
               f"| BD point-order={bd_point} rank parity={rank_parity}")
    for k, v in checks.items():
        if not v: out.append(f"   FAILED: {k}")
    return all(checks.values()), bd_point, rank_parity

ok = []
# eps=-1, s+=3, s-=0 (K with L(E^K,1)!=0), r=2, t=1 : u0 universal norm line in S+
ok.append(T8_world(-1, 3, 0, {1: 0, 2: 2}, ['u0', 'u1'], ('u0', '+'), 'T4a (P contains line)', 2, 0))
ok.append(T8_world(-1, 3, 0, {1: 0, 2: 2}, ['u1', 'u2'], ('u0', '+'), 'T4b (P transversal)', 2, 0))
# eps=+1, s+=2, s-=1 (K with L'(E^K,1)!=0, GZK r-=1), r+=1, t=1
ok.append(T8_world(+1, 2, 1, {1: 2}, ['u0'], ('u0', '+'), 'T4c eps=+1 (P+ = line)', 1, 1))
ok.append(T8_world(+1, 2, 1, {1: 2}, ['v1'], ('u0', '+'), 'T4d eps=+1 (P+ transversal)', 1, 1))
# control: a world satisfying rank parity (eps=-1, s+=3, r=3, t=0)
ok.append(T8_world(-1, 3, 0, {1: 0, 2: 2}, ['u0', 'u1', 'u2'], ('u0', '+'), 'control (t=0)', 3, 0))
out.append("T8 summary: " + "; ".join(f"ok={a} BDpt={b} parity={c}" for a, b, c in ok))

# ---------------- T9 ----------------
T = sp.symbols('T')
iT = 1 / (1 + T) - 1
viol = 0; tests = 0
for _ in range(60):
    g = sum(sp.Rational(random.randint(-4, 4), random.randint(1, 3)) * T ** k for k in range(random.randint(0, 3), 7))
    if g == 0: continue
    for sgn in (1, -1):
        f = sp.expand(sp.series(g + sgn * g.subs(T, iT), T, 0, 10).removeO())
        if f == 0: continue
        o = min(m.as_poly(T).degree() if m.has(T) else 0 for m in sp.Add.make_args(f))
        tests += 1
        if (o % 2) != (0 if sgn == 1 else 1): viol += 1
out.append(f"T9 f = g +- g^iota: tests={tests} violations={viol} (ord even for +, odd for -)")
print("\n".join(out))
