"""I-40 sanity check (p-adic linear algebra of integral positions).
Predictions recorded in log/I.md I360 before running:
 Q1: for injections k,k': Z_p^r -> Z_p^n, (exists g in GL_n(Z_p), g k = k')  <=>  L_k == L_k'  where L_k = k^{-1}(Z_p^n) in Q_p^r.   expect 100%
 Q2: same elementary divisors does NOT imply same GL_n(Z_p)-orbit (fixed N).                  expect >0 counterexamples
 Q3: k pure (coker torsion-free) <=> all elementary divisors are units <=> rank(k mod p) = r. expect 100%
Work over Z_(p) inside Q (denominators prime to p)."""
import random, sys
from sympy import Matrix, Rational, zeros, eye, gcd
p = 5
random.seed(40)

def vp(q):
    q = Rational(q)
    if q == 0: return 10**9
    n, d, v = q.p, q.q, 0
    while n % p == 0: n//=p; v+=1
    while d % p == 0: d//=p; v-=1
    return v

def integral(M): return all(vp(x) >= 0 for x in M)
def unimod(M): return integral(M) and vp(M.det()) == 0

def rand_unimod(n):
    while True:
        U = Matrix(n, n, lambda i,j: random.randint(-6,6))
        if U.det() % p != 0: return U

def rank_mod_p(M):
    # rank of an integral (at p) matrix mod p via elimination over GF(p)
    A = [[int((Rational(x).p * pow(Rational(x).q, -1, p)) % p) for x in M.row(i)] for i in range(M.rows)]
    r = 0; cols = M.cols
    for c in range(cols):
        piv = next((i for i in range(r, len(A)) if A[i][c] % p), None)
        if piv is None: continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], -1, p)
        A[r] = [(a*inv) % p for a in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c]:
                f = A[i][c]; A[i] = [(a - f*b) % p for a, b in zip(A[i], A[r])]
        r += 1
    return r

def elem_divs(k):
    # p-adic valuations of elementary divisors: via gcds of minors (determinantal divisors)
    from itertools import combinations
    r = k.cols; ds = []
    for t in range(1, r+1):
        m = min(vp(k.extract(list(R), list(C)).det()) for R in combinations(range(k.rows), t) for C in combinations(range(r), t))
        ds.append(m)
    return [ds[0]] + [ds[i]-ds[i-1] for i in range(1, r)]

def lattice_basis(k):
    """basis (columns) of L_k = {x in Q^r : k x in Z_(p)^n}, normalized: return a matrix Bi with L_k = Bi Z_(p)^r."""
    # Smith-like: k = j * B with j pure, then L_k = B^{-1} Z^r. Find B by saturating column span.
    r = k.cols; B = eye(r); j = k[:, :]
    while rank_mod_p(j) < r:
        # find integral combination c (mod p) with j c == 0 mod p, c primitive; then j c / p is integral
        A = j.applyfunc(lambda x: x)  # find kernel mod p by brute force over small vectors
        found = None
        for _ in range(20000):
            c = Matrix([random.randint(0, p-1) for _ in range(r)])
            if all(x == 0 for x in c): continue
            v = j*c
            if all(vp(x) >= 1 for x in v): found = c; break
        assert found is not None
        # replace basis: new column = (j c)/p ; adjust B so that k = j_new * B_new
        idx = next(i for i in range(r) if found[i] % p)
        Cm = eye(r); Cm[:, idx] = found          # j*Cm has column idx = j c
        Cm2 = eye(r); Cm2[idx, idx] = Rational(1, p)
        j = j*Cm*Cm2                              # column idx divided by p
        B = (Cm*Cm2).inv()*B
    return B.inv(), j, B   # L_k = B^{-1} Z^r ; k = j B with j pure

def same_lattice(Bi1, Bi2):
    return unimod(Bi1.inv()*Bi2)

def orbit_exists(k1, k2):
    # g k1 = k2 with g in GL_n(Z_(p)) exists iff phi=k2 k1^{-1} maps Z^n∩span(k1) onto Z^n∩span(k2):
    _, j1, B1 = lattice_basis(k1); _, j2, B2 = lattice_basis(k2)
    # j1, j2 are bases of saturations; phi(j1) = k2 B1^{-1}; need it = j2 * (unimodular)
    T = (j2.T*j2).inv()*j2.T*(k2*B1.inv())
    return unimod(T)

res = {"Q1": [0,0], "Q2": 0, "Q3": [0,0]}
for trial in range(150):
    n, r = random.choice([(3,2),(4,2),(4,3),(3,1)])
    def mk():
        j = rand_unimod(n)[:, :r]
        Bm = Matrix(r, r, lambda a,b: random.choice([0,0,1,-1,p,2*p,p*p]) if a!=b else random.choice([1,p,p*p,3]))
        if Bm.det() == 0: Bm = eye(r)
        return j*Bm
    k1 = mk()
    k2 = rand_unimod(n)*k1 if random.random() < 0.4 else mk()
    L1, L2 = lattice_basis(k1)[0], lattice_basis(k2)[0]
    a, b = orbit_exists(k1, k2), same_lattice(L1, L2)
    res["Q1"][0] += (a == b); res["Q1"][1] += 1
    if sorted(elem_divs(k1)) == sorted(elem_divs(k2)) and not a: res["Q2"] += 1
    for k in (k1, k2):
        pure = (rank_mod_p(k) == r); ed_units = all(e == 0 for e in elem_divs(k))
        Bi = lattice_basis(k)[0]; latN = unimod(Bi)   # L_k == N
        res["Q3"][0] += (pure == ed_units == latN); res["Q3"][1] += 1
print("p =", p)
print("Q1 orbit <=> same lattice L_k :", res["Q1"])
print("Q2 same elementary divisors but different orbit (count):", res["Q2"])
print("Q3 pure <=> elem divs units <=> L_k = N :", res["Q3"])
