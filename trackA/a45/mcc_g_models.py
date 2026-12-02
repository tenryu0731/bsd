"""A-45: the Dasgupta--Kakde matrix coefficient conjecture (MCC) transported to the
extension G of E by G_m^r, tested against the polynomial relations forced by the symmetry
of p-adic heights.  Exact computation (sympy, rationals).  Log A480--A482.

Setting (A-36, X-17, A-41).  Row i of the data is log_G P~_i = (l_i, X_i) in a Q-rational
splitting; c is the vector of a symmetric splitting (e.g. the unit-root one), so that the
height h = X - l c^T is symmetric.  Hence X = S + l c^T with S symmetric and
    A := X - X^T = l c^T - c l^T            (rank <= 2).
Brumer_G (A-41) says the r(r+1) numbers l_i, X_ij are Q-bar-linearly independent, so in a
matrix M whose entries are Q-linear forms in these numbers, "w^T M v = 0 for rational
w, v != 0" can only hold if the linear form vanishes identically (M compressible).

Predictions (written before running):
 (P1) rank A <= 2 symbolically; Pf(A) = 0 for r = 4; rank [l|A] <= 2; rank [l|c|A] <= 2.  100%.
 (P2) r = 6: the 3x3 block M = A[{1,2,3},{4,5,6}] has det 0 on the model and is incompressible
      -> MCC over span(X) with 3x3 matrices is false for r >= 6 under Brumer_G.  95%.
 (P3) r = 5, span(l, X): M = P (l a^T + A Q) incompressible for random P (3x5), Q (5x3), a.  85%.
 (P4) r = 4, span(l, c, X): M = P (l a^T + c b^T + A Q) incompressible for random data.  80%.
 (P5) the same families are always compressible in the smaller ranks (X: r <= 5, l: r <= 4,
      c: r <= 3); 50 random trials each (reduced from 200 before the first complete run: too slow), no exception.  100% (proved on paper: dimension count).
 (P6) generic number of polynomial relations among the coordinates (Jacobian rank deficit):
      X alone (r-2)(r-3)/2, (l,X) (r-1)(r-2)/2, (l,c,X) r(r-1)/2.  95%.
 (P7) AS-13 matrix: det [[1, c^T],[l, X]] = det(X - l c^T) = det S.  100%.
"""
import itertools, random
import sympy as sp

random.seed(45)

def model(r):
    l = sp.Matrix(sp.symbols(f'l1:{r+1}'))
    c = sp.Matrix(sp.symbols(f'c1:{r+1}'))
    s = {}
    S = sp.zeros(r, r)
    for i in range(r):
        for j in range(i, r):
            s[(i, j)] = sp.Symbol(f's{i+1}{j+1}')
            S[i, j] = S[j, i] = s[(i, j)]
    X = S + l * c.T
    return l, c, S, X

def coords(r):
    """formal independent coordinates: x_ij (X entries), m_i (l entries), k_i (c entries)"""
    x = sp.Matrix(r, r, lambda i, j: sp.Symbol(f'x{i+1}_{j+1}'))
    m = sp.Matrix(sp.symbols(f'm1:{r+1}'))
    k = sp.Matrix(sp.symbols(f'k1:{r+1}'))
    return x, m, k

def compressible(M, vars_):
    """Is there (w, v) != 0 over Q-bar with w^T E v = 0 for all coefficient matrices E of M?"""
    n = M.shape[0]
    Es = [M.applyfunc(lambda e: sp.diff(e, t)) for t in vars_]
    Es = [E for E in Es if any(E)]
    # keep a basis of span{E_k} (compressibility depends only on the span)
    basis, rows = [], sp.zeros(0, n * n)
    for E in Es:
        cand = rows.col_join(sp.Matrix([list(E)]))
        if cand.rank() > rows.rows:
            rows = cand; basis.append(E)
    Es = basis
    w = sp.symbols(f'w1:{n+1}')
    B = sp.Matrix([[sum(w[a] * E[a, b] for a in range(n)) for b in range(n)] for E in Es])
    minors = set()
    for rows in itertools.combinations(range(B.shape[0]), n):
        d = sp.expand(B.extract(list(rows), list(range(n))).det())
        if d != 0:
            minors.add(d)
    if not minors:
        return True
    G = sp.groebner(list(minors), *w, order='grevlex')
    for wi in w:
        if not any(G.reduce(wi**N)[1] == 0 for N in range(1, 12)):
            return True   # a nonzero common zero exists (some w_i not nilpotent mod I)
    return False

def randmat(a, b, lo=-3, hi=3):
    return sp.Matrix(a, b, lambda i, j: random.randint(lo, hi))

def check_P1():
    out = []
    for r in (3, 4, 5, 6):
        l, c, S, X = model(r)
        A = X - X.T
        rk = A.subs({t: random.randint(-9, 9) for t in A.free_symbols}).rank()
        out.append((r, 'rank A', rk, 'rank[l|A]', l.row_join(A).subs(
            {t: random.randint(-9, 9) for t in A.free_symbols | l.free_symbols}).rank()))
        if r == 4:
            pf = sp.expand(A[0, 1]*A[2, 3] - A[0, 2]*A[1, 3] + A[0, 3]*A[1, 2])
            out.append(('Pf(A), r=4', pf))
    return out

def family(r, n, use_l, use_c):
    """M = P (l a^T + c b^T + A Q) in formal coordinates and on the model."""
    l, c, S, X = model(r)
    x, m, k = coords(r)
    P = randmat(n, r); Q = randmat(r, n); a = randmat(n, 1); b = randmat(n, 1)
    Af = x - x.T
    Mf = Af * Q
    Mm = (X - X.T) * Q
    if use_l:
        Mf += m * a.T; Mm += l * a.T
    if use_c:
        Mf += k * b.T; Mm += c * b.T
    Mf = P * Mf; Mm = P * Mm
    vars_ = list(x) + (list(m) if use_l else []) + (list(k) if use_c else [])
    return Mf, Mm, vars_

def check_P2():
    r = 6
    l, c, S, X = model(r)
    x, m, k = coords(r)
    Af = x - x.T
    A = X - X.T
    Mf = Af.extract([0, 1, 2], [3, 4, 5]); Mm = A.extract([0, 1, 2], [3, 4, 5])
    return sp.expand(Mm.det()), compressible(Mf, list(x))

def search(r, n, use_l, use_c, trials):
    found = None; comp = 0
    for t in range(trials):
        Mf, Mm, vars_ = family(r, n, use_l, use_c)
        if sp.expand(Mm.det()) != 0:
            return ('DET NONZERO', t)
        if compressible(Mf, vars_):
            comp += 1
        else:
            found = Mf
            break
    return comp, found

def jac_deficit(r, which):
    l, c, S, X = model(r)
    params = sorted(X.free_symbols | l.free_symbols | c.free_symbols, key=str)
    if which == 'X':
        F = list(X)
    elif which == 'lX':
        F = list(l) + list(X)
    else:
        F = list(l) + list(c) + list(X)
    J = sp.Matrix([[sp.diff(f, p) for p in params] for f in F])
    pt = {p: sp.Rational(random.randint(-50, 50), random.randint(1, 9)) for p in params}
    return len(F) - J.subs(pt).rank()

if __name__ == '__main__':
    print('P1', check_P1())
    d, comp = check_P2()
    print('P2 r=6 block A[123,456]: det on model =', d, '; compressible =', comp)
    res = search(5, 3, True, False, 20)
    print('P3 r=5 span(l,X): compressible trials before hit =', res[0], '; found =', res[1] is not None)
    if res[1] is not None: print('   example M =', res[1].tolist())
    res = search(4, 3, True, True, 20)
    print('P4 r=4 span(l,c,X): compressible trials before hit =', res[0], '; found =', res[1] is not None)
    if res[1] is not None: print('   example M =', res[1].tolist())
    for (r, ul, uc, lab) in [(5, False, False, 'X r=5'), (4, True, False, 'l,X r=4'),
                             (3, True, True, 'l,c,X r=3'), (3, True, False, 'l,X r=3')]:
        comp, found = search(r, 3, ul, uc, 50)
        print('P5', lab, ': compressible', comp, '/ 50, incompressible found =', found is not None)
    for r in (2, 3, 4, 5, 6):
        print('P6 r=%d deficits X, (l,X), (l,c,X):' % r,
              [jac_deficit(r, w) for w in ('X', 'lX', 'lcX')],
              'predicted', [(r-2)*(r-3)//2, (r-1)*(r-2)//2, r*(r-1)//2])
    for r in (2, 3):
        l, c, S, X = model(r)
        N = sp.Matrix([[1] + list(c)]).col_join(l.row_join(X))
        print('P7 r=%d: det N - det S =' % r, sp.expand(N.det() - S.det()),
              '; det N - det(X - l c^T) =', sp.expand(N.det() - (X - l*c.T).det()))
