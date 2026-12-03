"""A-64: middle coefficients of the two-variable leading form P(x,y) = det(x A + y Bt),
A = A+ (+) A- symmetric (cyclotomic heights of E, E^K), Bt = [[0,B],[B^T,0]] (anticyclotomic, off-diagonal).
P = sum_j c_j x^{s-2j} y^{2j}, j = 0..m, m = min(s+,s-).
(P1) c_j = eps_j * tr( adj_j(A+) . wedge^j B . adj_j(A-) . wedge^j B^T ),
     adj_j(M)[C,R] = (-1)^{sum R + sum C} det M[R^c, C^c]  (j-subsets R,C; higher adjugate).
(P2) generic support on stratum (d+,d-,b) = coranks of A+,A- and rank B.
(P3) independence of (c_0..c_m) under Heegner/tau constraints (u in rad B).
"""
import itertools, random, sys
import sympy as sp
random.seed(64)
x, y = sp.symbols('x y')

def subsets(n, j): return list(itertools.combinations(range(n), j))

def adj_j(M, j):
    n = M.shape[0]; S = subsets(n, j)
    out = sp.zeros(len(S), len(S))
    for a, C in enumerate(S):
        for b, R in enumerate(S):
            Rc = [i for i in range(n) if i not in R]; Cc = [i for i in range(n) if i not in C]
            d = M.extract(Rc, Cc).det() if Rc else sp.Integer(1)
            out[a, b] = (-1)**(sum(R)+sum(C)) * d
    return out

def wedge(M, j):
    Rs = subsets(M.shape[0], j); Cs = subsets(M.shape[1], j)
    out = sp.zeros(len(Rs), len(Cs))
    for a, R in enumerate(Rs):
        for b, C in enumerate(Cs):
            out[a, b] = M.extract(list(R), list(C)).det() if j else sp.Integer(1)
    return out

def full(Ap, Am, B):
    sp_, sm = Ap.shape[0], Am.shape[0]; s = sp_+sm
    M = sp.zeros(s, s)
    M[:sp_, :sp_] = x*Ap; M[sp_:, sp_:] = x*Am
    M[:sp_, sp_:] = y*B; M[sp_:, :sp_] = y*B.T
    return M

def coeffs(Ap, Am, B):
    """P homogeneous of degree s: coefficient of x^{s-k} y^k = coefficient of x^{s-k} in P(x,1).
    Numeric matrices: exact interpolation of P(x,1) at s+1 integer points (Bareiss dets).
    Symbolic matrices: Berkowitz in the single variable x."""
    sp_, sm = Ap.shape[0], Am.shape[0]; s = sp_+sm; m = min(sp_, sm)
    numeric = not (Ap.free_symbols | Am.free_symbols | B.free_symbols)
    F = full(Ap, Am, B).subs(y, 1)
    if numeric:
        pts = list(range(-(s//2), s - s//2 + 1))
        vals = [F.subs(x, v).det(method='bareiss') for v in pts]
        P1 = sp.Poly(sp.interpolate(list(zip(pts, vals)), x), x) if any(vals) else sp.Poly(0, x)
    else:
        P1 = sp.Poly(sp.expand(F.det(method='berkowitz')), x)
    co = lambda e: P1.coeff_monomial(x**e) if e > 0 else P1.coeff_monomial(1)
    odd = [k for k in range(1, s+1, 2) if co(s-k) != 0]
    return [co(s-2*j) for j in range(m+1)], odd

def formula(Ap, Am, B, j):
    return (adj_j(Ap, j)*wedge(B, j)*adj_j(Am, j)*wedge(B.T, j)).trace()

def rsym(n, lo=-3, hi=3):
    M = sp.zeros(n, n)
    for i in range(n):
        for k in range(i, n):
            M[i, k] = M[k, i] = random.randint(lo, hi)
    return M

def rmat(r, c, lo=-3, hi=3):
    return sp.Matrix(r, c, lambda i, k: random.randint(lo, hi))

def sym_of_corank(n, d):
    # random symmetric n x n of rank exactly n-d: Q^T D Q with D = diag(nonzero..., 0*d), Q random invertible
    while True:
        Q = rmat(n, n)
        if Q.det() != 0: break
    D = sp.diag(*([random.choice([-2, -1, 1, 2, 3]) for _ in range(n-d)] + [0]*d)) if n else sp.zeros(0, 0)
    return Q.T*D*Q

def mat_of_rank(r, c, b, zero_row=None):
    while True:
        U = rmat(r, b); V = rmat(b, c)
        M = U*V if b else sp.zeros(r, c)
        if zero_row is not None: M[zero_row, :] = sp.zeros(1, c)
        if M.rank() == b: return M

def section1():
    print("== (P1) formula c_j = eps_j tr(adj_j A+ . w^j B . adj_j A- . w^j B^T) ==")
    eps = {}
    bad = 0; tot = 0
    for (sp_, sm) in [(1,1),(2,1),(1,2),(2,2),(3,1),(3,2),(2,3),(3,3),(4,3),(4,4),(5,4)]:
        trials = 30 if sp_+sm <= 6 else 8
        for t in range(trials):
            Ap, Am, B = rsym(sp_), rsym(sm), rmat(sp_, sm)
            cs, odd = coeffs(Ap, Am, B)
            if odd: bad += 1
            for j, c in enumerate(cs):
                f = formula(Ap, Am, B, j)
                tot += 1
                if f == 0 and c == 0: continue
                if f == 0 or c == 0: bad += 1; continue
                r = sp.nsimplify(c/f)
                if r not in (1, -1): bad += 1; continue
                eps.setdefault(j, set()).add(int(r))
    print("checks", tot, "bad", bad, "eps_j:", {j: sorted(v) for j, v in eps.items()})
    # symbolic check for (2,2) and (2,1)
    for (sp_, sm) in [(2,1),(2,2),(3,1)]:
        a = sp.symbols('a0:%d' % (sp_*sp_)); b = sp.symbols('b0:%d' % (sm*sm)); c = sp.symbols('c0:%d' % (sp_*sm))
        Ap = sp.Matrix(sp_, sp_, lambda i, k: a[min(i,k)*sp_+max(i,k)])
        Am = sp.Matrix(sm, sm, lambda i, k: b[min(i,k)*sm+max(i,k)])
        B = sp.Matrix(sp_, sm, lambda i, k: c[i*sm+k])
        cs, odd = coeffs(Ap, Am, B)
        ok = all(sp.expand(cs[j] - (-1)**j*formula(Ap, Am, B, j)) == 0 for j in range(len(cs)))
        print("symbolic", (sp_, sm), "odd y powers:", len(odd), "c_j == (-1)^j * trace formula:", ok)

def section2():
    print("== (P2) generic support of (c_0..c_m) on strata (d+,d-,b) [sigma: u in rad B if Heegner] ==")
    bad = 0; rows = 0
    for (sp_, sm, sig) in [(2,1,'+'),(1,2,'-'),(3,2,'+'),(2,3,'-'),(3,3,None),(4,3,'+'),(2,2,None)]:
        m = min(sp_, sm)
        bmax = min(sp_-1, sm) if sig == '+' else (min(sp_, sm-1) if sig == '-' else m)
        for dp in range(sp_+1):
            for dm in range(sm+1):
                for b in range(bmax+1):
                    supp = set()
                    for t in range(4):
                        Ap, Am = sym_of_corank(sp_, dp), sym_of_corank(sm, dm)
                        if sig == '+': B = mat_of_rank(sp_, sm, b, zero_row=0)
                        elif sig == '-': B = mat_of_rank(sm, sp_, b, zero_row=0).T
                        else: B = mat_of_rank(sp_, sm, b)
                        cs, _ = coeffs(Ap, Am, B)
                        supp |= {j for j, c in enumerate(cs) if c != 0}
                    pred = {j for j in range(m+1) if max(dp, dm) <= j <= b}
                    rows += 1
                    if supp != pred:
                        bad += 1
                        print("  mismatch", (sp_, sm, sig), "d+,d-,b =", (dp, dm, b), "supp", sorted(supp), "pred", sorted(pred))
    print("strata", rows, "mismatch", bad)

def section3():
    print("== (P3) independence: Frobenius construction A+ = N, A- = M, B = I  =>  P = det(x^2 N M - y^2 I) ==")
    # every square matrix is a product of two symmetric matrices (Frobenius 1910; Taussky-Zassenhaus 1959)
    # so (c_0..c_m) = coefficients of det(N M - t I) up to sign: any monic polynomial.  Check on companion matrices.
    t = sp.symbols('t'); bad = 0; tot = 0
    for m in [2, 3, 4]:
        for trial in range(10):
            target = [random.randint(-3, 3) for _ in range(m)]  # t^m + ... ; force target[0]=0 sometimes (c_0=0)
            if trial % 2 == 0: target[0] = 0
            Cmp = sp.zeros(m, m)
            for i in range(1, m): Cmp[i, i-1] = 1
            for i in range(m): Cmp[i, m-1] = -target[i]
            # Frobenius: C = S1 S2 with S1, S2 symmetric; companion: C = H * (H^{-1} C), H = Hankel symmetric making H^{-1}C symmetric
            # use: C^T = S C S^{-1} for symmetric S (exists, Taussky-Zassenhaus) => C = S^{-1} (S C), both symmetric.
            Ssym = sp.Matrix(m, m, lambda i, k: sp.Symbol('s%d_%d' % (min(i,k), max(i,k))))
            eqs = list(Cmp.T*Ssym - Ssym*Cmp)
            sol = sp.solve(eqs, list(Ssym.free_symbols), dict=True)[0]
            S = Ssym.subs(sol)
            free = list(S.free_symbols)
            S = S.subs({f: random.randint(1, 5) for f in free})
            if S.det() == 0: continue
            N = S.inv(); M = S*Cmp  # N symmetric, M symmetric? check
            assert N == N.T and (M - M.T) == sp.zeros(m, m)
            # here N*M = S^{-1} S C = C  ; so A+ = N, A- = M, B = I
            cs, _ = coeffs(N, M, sp.eye(m))
            poly = sp.Poly(sp.expand((t*sp.eye(m) - Cmp).det()), t).all_coeffs()[::-1]  # charpoly coeffs low->high
            # det(x^2 C - y^2 I) = x^{2m} det(C - tI), t = y^2/x^2 ; det(C - tI) = (-1)^m charpoly(t)
            pred = [(-1)**m * poly[j] * (sp.Integer(1)) for j in range(m+1)]
            # c_j (coefficient of x^{2m-2j} y^{2j}) should equal det(N) * ... ; N M = C exactly, so det(x^2 N M - y^2 I) with blocks
            tot += 1
            if [sp.simplify(c) for c in cs] != [sp.simplify(p) for p in pred]:
                bad += 1; print("  mismatch m=%d" % m, cs, pred)
    print("Frobenius realisations", tot, "mismatch", bad, "(c_0 = 0 realised with c_1..c_m arbitrary)")
    # Heegner shape s+ = s- + 1, u = e_0 in Sel^+, a_u = h_cyc(u,u): P = x*a_u * P_inner
    print("Heegner (s+,s-)=(m+1,m): with w=0, P = a_u x P'(N',M,B') -- c_j = a_u c'_j ; checked symbolically:")
    for m in [1, 2]:
        N, M = rsym(m), rsym(m); B = rmat(m, m); au = sp.Symbol('a_u')
        Ap = sp.diag(au, N) if m else sp.Matrix([[au]])
        Bf = sp.zeros(1, m).col_join(B)
        cs, _ = coeffs(Ap, M, Bf); cs2, _ = coeffs(N, M, B)
        print("  m=%d" % m, all(sp.expand(cs[j] - au*cs2[j]) == 0 for j in range(m+1)))

if __name__ == '__main__':
    sec = sys.argv[1:] or ['1', '2', '3']
    if '1' in sec: section1()
    if '2' in sec: section2()
    if '3' in sec: section3()

def section4():
    """lowest y-power: d+ = d- = d  =>  c_d = 0  <=>  det(K+^T B K-) = 0  (K^pm = basis of ker A^pm).
    i.e. the y-order of the leading form is 2*max(d+,d-) unless the anticyclotomic height B restricted to
    ker A+ x ker A- degenerates (dual of I-25 (d))."""
    print("== (P2') lowest y-coefficient c_d vs det(B | ker A+ x ker A-) ==")
    bad = 0; tot = 0
    for (sp_, sm) in [(2,2),(3,2),(3,3),(4,3)]:
        for d in range(1, min(sp_, sm)+1):
            for t in range(6):
                Ap, Am = sym_of_corank(sp_, d), sym_of_corank(sm, d)
                Kp = sp.Matrix.hstack(*Ap.nullspace()); Km = sp.Matrix.hstack(*Am.nullspace())
                B = rmat(sp_, sm)
                if t % 2 == 0:  # tune B so that Kp^T B Km is singular
                    Mx = Kp.T*B*Km
                    v = Mx.nullspace()
                    if not v:
                        # kill one direction: B <- B - (B Km e_0)(e_0-dual) via adding rank-1 correction inside ker
                        w = (Kp.T*Kp).inv()*Kp.T*B*Km[:, 0]
                        B = B - Kp*w*(Km[:, 0].T)/(Km[:, 0].T*Km[:, 0])[0]
                cs, _ = coeffs(Ap, Am, B)
                Mx = Kp.T*B*Km
                lhs = (cs[d] == 0); rhs = (Mx.det() == 0)
                tot += 1; nsing = globals().setdefault("nsing", [0]); nsing[0] += rhs
                bad += (lhs != rhs) or any(cs[j] != 0 for j in range(d))
    print("tests", tot, "mismatch", bad, "singular-restriction cases", globals().get("nsing", [0])[0])

if __name__ == '__main__' and '4' in sys.argv[1:]:
    section4()
