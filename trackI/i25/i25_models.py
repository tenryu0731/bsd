"""I-25: 2-variable (cyclotomic x, anticyclotomic y) local models of X_2 (x) Q_p[[x,y]].
Presentation Phi(x,y) (s x s), skew-Hermitian: Phi(-x,-y)^T = -Phi(x,y)  (iota-duality, Cassels-Tate alternating),
tau-equivariant: Phi(x,-y) = D Phi(x,y) D, D = diag(+1 on Sel^+, -1 on Sel^-).
Linear part x*A + y*Bt : A symmetric block-diag (cyclotomic height), Bt symmetric off-diag (anticyclotomic height).
Heegner: universal norm u = e_0 in Sel^sigma, free rank exactly 1 on the anticyclotomic line x=0.
Conditions compared:
  CP  = Sch^Sel(E/Q)   : cyclotomic line y=0, + block, all elementary exponents <=1 (and torsion)
  CM  = Sch^Sel(E^K/Q) : same on - block
  AA  = anticyclotomic accidental semisimplicity: #(exponent 1) on x=0 equals 2*maxrank(B) (forced maximum)
  LP  = semisimple along the p-line y=x (h_p = (A+Bt)/2 nondegenerate)  [p split]
"""
import itertools, random, sympy as sp
x, y, t = sp.symbols('x y t')
random.seed(25)

def val(p, var):
    p = sp.expand(p)
    if p == 0: return None
    P = sp.Poly(p, var)
    return min(m[0] for m in P.monoms())

def exps(M, var):
    """elementary divisor exponents of M over Q[var]_(var); None entries = free part"""
    n = M.shape[0]
    d = [0]
    for k in range(1, n+1):
        vs = []
        for r in itertools.combinations(range(n), k):
            for c in itertools.combinations(range(n), k):
                v = val(M.extract(list(r), list(c)).det(), var)
                if v is not None: vs.append(v)
        if not vs:
            return [d[i+1]-d[i] for i in range(len(d)-1)] + [None]*(n-len(d)+1)
        d.append(min(vs))
    return [d[i+1]-d[i] for i in range(n)]

def build(sp_, sm, sigma, A, B, C2, D3, E2):
    s = sp_+sm
    plus = list(range(sp_)); minus = list(range(sp_, s))
    Dm = sp.diag(*([1]*sp_ + [-1]*sm))
    Phi = x*A + y*B + y**2*C2 + x**3*D3 + x**2*E2
    return Phi, Dm, plus, minus

def rand_sym(n, lo=-2, hi=2):
    M = sp.zeros(n, n)
    for i in range(n):
        for j in range(i, n):
            M[i, j] = M[j, i] = random.randint(lo, hi)
    return M

def rand_alt(n):
    M = sp.zeros(n, n)
    for i in range(n):
        for j in range(i+1, n):
            v = random.randint(-2, 2); M[i, j] = v; M[j, i] = -v
    return M

def world(sp_, sm, sigma, want):
    """random search for a world with the wanted truth values (CP, CM, AA). u = index 0 if sigma=+ else index sp_."""
    s = sp_+sm
    u = 0 if sigma == '+' else sp_
    plus = list(range(sp_)); minus = list(range(sp_, s))
    for trial in range(1500):
        A = sp.zeros(s, s); C2 = sp.zeros(s, s); D3 = sp.zeros(s, s); E2 = sp.zeros(s, s)
        for blk in (plus, minus):
            if not blk: continue
            n = len(blk)
            Ab = rand_sym(n); Cb = rand_alt(n); Db = rand_sym(n); Eb = rand_alt(n)
            # optionally force cyclotomic degeneracy by making A_blk singular
            for i, a in enumerate(blk):
                for j, b in enumerate(blk):
                    A[a, b] = Ab[i, j]; C2[a, b] = Cb[i, j]; D3[a, b] = Db[i, j]; E2[a, b] = Eb[i, j]
        Bm = sp.zeros(sp_, sm)
        for i in range(sp_):
            for j in range(sm):
                Bm[i, j] = random.choice([0, 0, -1, 1, 2])
        # Heegner: u in radical of anticyclotomic part
        if sigma == '+':
            Bm[0, :] = sp.zeros(1, sm)
        else:
            if sm: Bm[:, 0] = sp.zeros(sp_, 1)
        Bt = sp.zeros(s, s)
        for i in range(sp_):
            for j in range(sm):
                Bt[i, sp_+j] = Bt[sp_+j, i] = Bm[i, j]
        # u must also be in the radical of the y^2 term (free on anti line)
        for k in range(s):
            C2[u, k] = 0; C2[k, u] = 0
        # y^3 term: symmetric, off-diagonal (tau-odd), u in its radical; xy term: antisymmetric, off-diagonal
        G3 = sp.zeros(s, s); H2 = sp.zeros(s, s)
        for i in range(sp_):
            for j in range(sp_, s):
                if u in (i, j): continue
                g = random.choice([0, 1, -1, 2]); G3[i, j] = G3[j, i] = g
                h = random.choice([0, 0, 1, -1]); H2[i, j] = h; H2[j, i] = -h
        Phi = x*A + y*Bt + y**2*C2 + x**3*D3 + x**2*E2 + y**3*G3 + x*y*H2
        # symmetry checks
        assert sp.expand(Phi.subs({x: -x, y: -y}, simultaneous=True).T + Phi) == sp.zeros(s, s)
        Dm = sp.diag(*([1]*sp_ + [-1]*sm))
        assert sp.expand(Phi.subs(y, -y) - Dm*Phi*Dm) == sp.zeros(s, s)
        if sp.expand(Phi.det()) == 0: continue
        anti = exps(Phi.subs(x, 0), y)
        if anti.count(None) != 1: continue
        cyc = Phi.subs(y, 0)
        ep = exps(cyc.extract(plus, plus), x) if plus else []
        em = exps(cyc.extract(minus, minus), x) if minus else []
        if None in ep or None in em: continue  # Kato: cyclotomic torsion
        CP = all(e <= 1 for e in ep); CM = all(e <= 1 for e in em)
        rk = Bm.rank()
        maxrk = min(sp_-1, sm) if sigma == '+' else min(sp_, sm-1)
        n1 = sum(1 for e in anti if e == 1)
        AA = (n1 == 2*maxrk)
        pairs = sorted(e for e in anti if e is not None)
        paired = all(pairs.count(v) % 2 == 0 for v in set(pairs))
        LP = all(e <= 1 for e in exps(Phi.subs(y, x), x) if e is not None) and None not in exps(Phi.subs(y, x), x)
        if (CP, CM, AA) == want:
            P = sp.Poly(sp.expand((x*A + y*Bt).det()), x, y)
            return dict(A=A.tolist(), B=Bm.tolist(), cyc_plus=ep, cyc_minus=em, anti=anti, paired=paired,
                        LP=LP, lead=str(P.as_expr()), trial=trial)
    return None

def lowest_coeff_check(sp_, sm, ntest=30):
    """I25-b: coefficient of lowest x power in det(xA+yBt) = (-1)^{min} det(B_C)^2 det(A^big|kerB) (generic)."""
    bad = 0
    for _ in range(ntest):
        s = sp_+sm
        Ap = rand_sym(sp_, -5, 5); Am = rand_sym(sm, -5, 5)
        Bm = sp.Matrix(sp_, sm, lambda i, j: random.randint(-5, 5))
        A = sp.diag(Ap, Am)
        Bt = sp.zeros(s, s); Bt[:sp_, sp_:] = Bm; Bt[sp_:, :sp_] = Bm.T
        P = sp.Poly(sp.expand((x*A + y*Bt).det()), x, y)
        k0 = abs(sp_-sm)
        c = P.coeff_monomial(x**k0 * y**(s-k0))
        big, small, Bb = (Ap, Am, Bm) if sp_ >= sm else (Am, Ap, Bm.T)
        K = Bb.T.nullspace()  # left kernel of Bb (vectors in big side killed by B)
        Kmat = sp.Matrix.hstack(*K)
        # complement basis & Gram-type normalisation: c = (-1)^m * det(Bb restricted)^2 * det(K^T big K) / det(K^T K)?? use invariant form
        # invariant statement: c != 0  <=> rank B = min  and det(K^T big K) != 0
        pred = (Bb.rank() == min(sp_, sm)) and (Kmat.T*big*Kmat).det() != 0
        if (c != 0) != pred: bad += 1
        # odd powers of y vanish (tau)
        for (i, j) in P.monoms():
            if j % 2 == 1: bad += 1
        if P.coeff_monomial(y**s) != 0: bad += 1  # forced vanishing on anti line
    return bad

if __name__ == '__main__':
    print('== I25-b lowest-coefficient lemma & tau-evenness & forced anti vanishing ==')
    for (a, b) in [(2, 1), (1, 2), (3, 2), (2, 3), (4, 1), (3, 0), (4, 3)]:
        print((a, b), 'mismatches:', lowest_coeff_check(a, b), flush=True)
    print('== truth-table worlds (CP=Sch(E/Q), CM=Sch(E^K/Q), AA=anti accidental semisimple) ==')
    tot = 0; found = 0
    for (a, b, sg) in [(2, 1, '+'), (1, 2, '-'), (3, 2, '+'), (2, 3, '-'), (3, 0, '+'), (1, 2, '+'), (2, 1, '-')]:
        for want in itertools.product([True, False], repeat=3):
            tot += 1
            w = world(a, b, sg, want)
            if w: found += 1
            print((a, b, sg), want, 'FOUND' if w else 'none',
                  '' if not w else f"cyc+={w['cyc_plus']} cyc-={w['cyc_minus']} anti={w['anti']} paired={w['paired']} LP={w['LP']} lead={w['lead']}", flush=True)
    print('worlds found', found, '/', tot)
