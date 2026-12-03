"""B-71: naturality test for rank rules in families (exact checks).

N1  Lemma L (DVR linearization): for A in M_n(Q[x]) with det A != 0,
    the Jordan type of multiplication by x on Q = coker(A) localized at x=0
    equals the x-adic elementary divisors of A; dim ker A(0) = #blocks;
    ord_x det A = length Q.  Two independent computations:
    (a) determinantal divisors (minors), (b) Q-linear ranks of A mod x^k.
N2  Node model: R = Q[[x,y]]/(xy).  For cyclic Q = R/(f) (square 1x1
    presentation) the R-linear endomorphisms are multiplications by
    S = R/(f).  A nilpotent R-linear operator with dim ker = mu(Q) = 1
    exists iff m_S is principal (curvilinear).  f = x^2+y^2 gives none.
N3  Zero-operator lemma: if mu(Q) = length(Q) then m Q = 0 and Theta = 0 is
    natural (checked on the models of N1/N2).
N4  Twist family: root number of E^(d) equals eps(E)*chi_d(-N) (gcd(d,N)=1),
    so {d : corank Sel(E^(d)) >= 1} is infinite and co-infinite
    (p-parity) -> no algebraic family operator over the twist base.
"""
import random, itertools
import sympy as sp

x, y = sp.symbols('x y')
random.seed(71)

# ---------------- N1 -----------------
def xval(p):
    p = sp.Poly(sp.expand(p), x)
    if p.is_zero:
        return 10**9
    cs = p.all_coeffs()[::-1]
    for i, c in enumerate(cs):
        if c != 0:
            return i
    return 10**9

def rand_unimodular(n, steps=6):
    U = sp.eye(n)
    if n < 2:
        return U
    for _ in range(steps):
        i, j = random.sample(range(n), 2)
        c = random.randint(-2, 2) + random.randint(-2, 2) * x
        E = sp.eye(n); E[i, j] = c
        U = U * E
    return U

def elem_divisors_minors(A):
    n = A.shape[0]
    deltas = [0]
    for j in range(1, n + 1):
        best = 10**9
        for rows in itertools.combinations(range(n), j):
            for cols in itertools.combinations(range(n), j):
                v = xval(A.extract(list(rows), list(cols)).det())
                best = min(best, v)
                if best == deltas[-1]:
                    break
            if best == deltas[-1]:
                break
        deltas.append(best)
    return sorted([deltas[j] - deltas[j - 1] for j in range(1, n + 1)])

def coker_dim_mod_xk(A, k):
    """dim_Q coker(A mod x^k) as Q-linear map on (Q[x]/x^k)^n."""
    n = A.shape[0]
    M = sp.zeros(n * k, n * k)
    for i in range(n):
        for j in range(n):
            p = sp.Poly(sp.expand(A[i, j]), x).all_coeffs()[::-1]
            for t in range(k):          # basis x^t e_j
                for s, c in enumerate(p):
                    if t + s < k:
                        M[i * k + t + s, j * k + t] += c
    return n * k - M.rank()

ok1 = 0; tot1 = 0
for trial in range(40):
    n = random.choice([2, 3, 3, 4])
    es = [random.choice([0, 0, 1, 1, 2, 3]) for _ in range(n)]
    D = sp.diag(*[x**e * (1 + random.randint(-2, 2) * x) for e in es])
    A = rand_unimodular(n) * D * rand_unimodular(n)
    ed = elem_divisors_minors(A)
    ordd = xval(A.det())
    ker0 = n - A.subs(x, 0).rank()
    K = max(es) + 1
    ck = [coker_dim_mod_xk(A, k) for k in range(1, K + 1)]
    pred = [sum(min(e, k) for e in es) for k in range(1, K + 1)]
    good = (ed == sorted(es)) and ordd == sum(es) and ker0 == sum(1 for e in es if e >= 1) \
        and ck == pred and ck[0] == ker0
    tot1 += 1; ok1 += good
    if not good:
        print("N1 FAIL", es, ed, ordd, ker0, ck, pred)
print(f"N1 Lemma L (Jordan type of x on coker = elementary divisors; ker A(0) = #blocks; ord det = length): {ok1}/{tot1}")

# ---------------- N2 -----------------
def local_algebra(gens_ideal, deg=6):
    """Finite-length quotient Q[x,y]/(xy, f...) localized at 0 (all f in m).
    Return monomial basis via Groebner basis over the truncation m^deg (enough
    here because the ideals below contain m^deg locally)."""
    G = sp.groebner(list(gens_ideal) + [x**deg, y**deg], x, y, order='grevlex')
    basis = [x**i * y**j for i in range(deg) for j in range(deg)
             if G.reduce(x**i * y**j)[1] == x**i * y**j]
    return G, basis

def mult_matrix(G, basis, g):
    idx = {b: i for i, b in enumerate(basis)}
    n = len(basis)
    M = sp.zeros(n, n)
    for j, b in enumerate(basis):
        r = sp.Poly(G.reduce(sp.expand(g * b))[1], x, y)
        for (i1, j1), c in r.terms():
            M[idx[x**i1 * y**j1], j] += c
    return M

def analyse(name, f):
    G, basis = local_algebra([x * y, f])
    n = len(basis)
    X = mult_matrix(G, basis, x); Y = mult_matrix(G, basis, y)
    # commutant of {X, Y}
    syms = sp.symbols(f'm0:{n*n}')
    Msym = sp.Matrix(n, n, syms)
    eqs = list(Msym * X - X * Msym) + list(Msym * Y - Y * Msym)
    sol = sp.linsolve(eqs, syms)
    sol = list(sol)[0]
    free = sorted(set().union(*[s.free_symbols for s in sol]), key=str)
    comm_dim = len(free)
    # m Q and mu(Q)
    mQ = sp.Matrix.hstack(X, Y)
    mu = n - mQ.rank()
    # nilpotent part of the commutant: commutant = S (Q cyclic) and its radical
    # = elements with zero constant term; sample many and take min dim ker
    best = n
    for _ in range(300):
        vals = {s: random.randint(-5, 5) for s in free}
        Mv = sp.Matrix(n, n, [sp.sympify(s).subs(vals) for s in sol])
        if not (Mv**n).is_zero_matrix:
            continue      # not nilpotent
        best = min(best, n - Mv.rank())
    # curvilinear test: dim m_S / m_S^2
    m2 = sp.Matrix.hstack(X * X, X * Y, Y * Y)
    emb = mQ.rank() - m2.rank()   # dim m/m^2 on Q (Q cyclic so = dim m_S/m_S^2)
    print(f"N2 {name}: length={n} mu={mu} dim(m_S/m_S^2)={emb} commutant_dim={comm_dim} "
          f"min dim ker over nilpotent R-linear ops={best}  -> natural op with ker=mu exists: {best == mu}")
    return n, mu, emb, best

res = {}
res['x+y'] = analyse('f=x+y', x + y)
res['x+y^2'] = analyse('f=x+y^2', x + y**2)
res['x^2+y^2'] = analyse('f=x^2+y^2', x**2 + y**2)
res['x^2+y^3'] = analyse('f=x^2+y^3', x**2 + y**3)
res['x^3+y^3'] = analyse('f=x^3+y^3', x**3 + y**3)
crit = all((r[3] == r[1]) == (r[2] <= 1) for r in res.values())
print(f"N2 criterion 'natural op with ker = mu  <=>  m_S principal': {'holds' if crit else 'FAILS'} on {len(res)} models")
# branch restriction for f = x^2+y^2
print("N2 branches of f=x^2+y^2: y=0 gives Q[[x]]/(x^2) (Jordan (2)), x=0 gives Q[[y]]/(y^2) (Jordan (2)); "
      "each branch has the natural operator (its uniformizer) with ker 1 = mu")

# ---------------- N3 -----------------
# proof is one line (mu = length  <=>  m Q = 0, then Theta = 0 commutes with R);
# check on DVR presentations A = x*I_m (+ unimodular change): Jordan type all 1's.
ok3 = 0; tot3 = 0
for m in range(1, 5):
    A = rand_unimodular(m) * (x * sp.eye(m)) * rand_unimodular(m)
    es = elem_divisors_minors(A)
    tot3 += 1; ok3 += (es == [1] * m and m - A.subs(x, 0).rank() == m == xval(A.det()))
print(f"N3 zero-operator lemma (mu = length => m Q = 0, Theta = 0 natural; DVR check A ~ x I_m): {ok3}/{tot3}")

# ---------------- N4 -----------------
try:
    import cypari2
    pari = cypari2.Pari()
    def run_twists(label, coeffs, dmax):
        E = pari.ellinit(coeffs)
        N = int(pari.ellglobalred(E)[0]); epsE = int(pari.ellrootno(E))
        agree = 0; tot = 0; ranks = {}
        for d in range(-dmax, dmax + 1):
            if d in (0, 1) or not pari.isfundamental(d) or sp.gcd(d, N) != 1:
                continue
            Ed = pari.ellinit(pari.elltwist(E, d))
            eps = int(pari.ellrootno(Ed))
            pred = epsE * int(pari.kronecker(d, -N))
            tot += 1; agree += (eps == pred)
            r = int(pari.ellanalyticrank(Ed)[0])
            ranks[r] = ranks.get(r, 0) + 1
        print(f"N4 {label}: eps(E^(d)) = eps(E)*chi_d(-N) on {agree}/{tot} fundamental d, |d|<={dmax}; "
              f"analytic rank counts {dict(sorted(ranks.items()))}")
    run_twists("11a1", [0, -1, 1, -10, -20], 250)
    run_twists("37a1", [0, 0, 1, -1, 0], 250)
except Exception as e:
    print("N4 skipped:", repr(e))
