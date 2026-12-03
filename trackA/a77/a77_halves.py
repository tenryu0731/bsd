"""A-77: which 'half' a self-dual family selects, and the ceiling ceil(n/2) via bordered Pfaffians.
Exact arithmetic mod Q = 2^61-1 (rank over F_Q = rank over Q with high probability).
Predictions: log/A.md A800 (recorded before running).

U = span of ker phi(p) over generic p (phi = alternating matrix-valued form in d variables).
beta: V^* -> polynomials, beta(lam)(p) = Pf [[phi(p), lam],[-lam^T, 0]]  (bordered Pfaffian), computed
directly by a skew elimination (independent of the kernel computation).  rank beta is measured as the
rank of the evaluation matrix [beta(e_i)(p_j)].
 N1 generic 2-direction pencils: rank beta = dim U = m+1, ker beta = U^perp.
 N2 pencils with a regular part R (2x2 blocks (x+mu y)J), congruent to S (+) R: dim U = eps+1, U ∩ R = 0,
    U (+) (any line in each block) is a common isotropic subspace of dim ceil(n/2).
 N3 B-66 graded pencil (Sel+ dim a, Sel- dim b; W tau-even, A tau-odd): dim(U ∩ Sel+) vs min(ceil(a/2), ceil((b+1)/2)).
 N4 B-67 graded 3-direction net (chars 1, chi_K, chi_K' on Sel(E/L) = 4 components): dim(U ∩ Sel(E/Q)) = rank of
    beta on Sel(E/Q)^*, and parity of beta(lam) under y -> -y, z -> -z.
 N5 degree ceiling: d variables, degree e: dim U vs min(n, C(e*m + d - 1, d - 1)).
"""
import random, itertools, sys
from math import comb
Q = 2**61 - 1
R = random.Random(77)
def rnd(): return R.randrange(Q)

def rank(M):
    A = [[v % Q for v in r] for r in M]; r = 0
    if not A: return 0
    for c in range(len(A[0])):
        piv = next((i for i in range(r, len(A)) if A[i][c]), None)
        if piv is None: continue
        A[r], A[piv] = A[piv], A[r]; inv = pow(A[r][c], Q-2, Q); A[r] = [v*inv % Q for v in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c]:
                f = A[i][c]; A[i] = [(a - f*b) % Q for a, b in zip(A[i], A[r])]
        r += 1
    return r

def kernel(M):
    n = len(M[0]); A = [[v % Q for v in r] for r in M]; pc = []; r = 0
    for c in range(n):
        piv = next((i for i in range(r, len(A)) if A[i][c]), None)
        if piv is None: continue
        A[r], A[piv] = A[piv], A[r]; inv = pow(A[r][c], Q-2, Q); A[r] = [v*inv % Q for v in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c]:
                f = A[i][c]; A[i] = [(a - f*b) % Q for a, b in zip(A[i], A[r])]
        pc.append(c); r += 1
    out = []
    for f in [c for c in range(n) if c not in pc]:
        v = [0]*n; v[f] = 1
        for i, c in enumerate(pc): v[c] = (-A[i][f]) % Q
        out.append(v)
    return out

def pfaff(M):
    """Pfaffian of a skew matrix mod Q by skew Gaussian elimination."""
    A = [[v % Q for v in r] for r in M]; n = len(A)
    if n % 2: return 0
    res = 1
    for k in range(0, n, 2):
        piv = next((j for j in range(k+1, n) if A[k][j]), None)
        if piv is None: return 0
        if piv != k+1:   # swap k+1 <-> piv (rows and cols), sign flip
            A[k+1], A[piv] = A[piv], A[k+1]
            for r_ in A: r_[k+1], r_[piv] = r_[piv], r_[k+1]
            res = -res
        a = A[k][k+1]; res = res * a % Q; inv = pow(a, Q-2, Q)
        for i in range(k+2, n):   # eliminate using rows/cols k, k+1 (congruence keeps skew)
            f = A[i][k+1] * inv % Q   # clears column k entries ... use standard: subtract
            g = A[i][k] * inv % Q
            # row_i -= f*row_k - g*row_{k+1} ; same on columns
            A[i] = [(A[i][j] - f*A[k][j] + g*A[k+1][j]) % Q for j in range(n)]
        for i in range(k+2, n):
            f = A[k+1][i] * inv % Q; g = A[k][i] * inv % Q
            for r_ in range(n):
                A[r_][i] = (A[r_][i] - f*A[r_][k] + g*A[r_][k+1]) % Q
    return res % Q

def skew(n, rk=None):
    rk = n - (n % 2) if rk is None else rk
    X = [[rnd() for _ in range(n)] for _ in range(rk)]
    M = [[0]*n for _ in range(n)]
    for a in range(0, rk, 2):
        for i in range(n):
            for j in range(n):
                M[i][j] = (M[i][j] + X[a][i]*X[a+1][j] - X[a+1][i]*X[a][j]) % Q
    return M

def lin(mats, c):
    n = len(mats[0]); return [[sum(ci*M[i][j] for ci, M in zip(c, mats)) % Q for j in range(n)] for i in range(n)]

def monos(d, e): return [m for m in itertools.product(range(e+1), repeat=d) if sum(m) == e]
def mval(m, p):
    v = 1
    for a, b in zip(m, p): v = v * pow(b, a, Q) % Q
    return v
def phi_at(mats, mons, p): return lin(mats, [mval(m, p) for m in mons])

def span_U(phi, d, n, npts=None):
    vecs = []
    for _ in range(npts or 3*n + 12):
        k = kernel(phi([rnd() for _ in range(d)]))
        if len(k) == 1: vecs.append(k[0])
    return vecs

def bordered(M, lam):
    n = len(M); B = [row[:] + [lam[i] % Q] for i, row in enumerate(M)] + [[(-x) % Q for x in lam] + [0]]
    return pfaff(B)

def beta_rank(phi, d, n, lams, npts):
    pts = [[rnd() for _ in range(d)] for _ in range(npts)]
    Ms = [phi(p) for p in pts]
    return rank([[bordered(M, l) for M in Ms] for l in lams]), pts, Ms

def isotropic(vecs, M):
    return all(sum(u[i]*M[i][j]*v[j] for i in range(len(u)) for j in range(len(u))) % Q == 0 for u in vecs for v in vecs)

def unit(n, i): v = [0]*n; v[i] = 1; return v

if __name__ == '__main__':
    print("== N0 sanity: pfaff^2 == det-free check via rank: Pf(M) != 0 iff M invertible (10 cases)")
    ok = 0
    for _ in range(10):
        M = skew(6); ok += (pfaff(M) != 0) == (rank(M) == 6)
        M = skew(6, 4); ok += (pfaff(M) == 0)
    print("  ", ok, "/ 20")
    print("== N1 generic 2-direction skew pencil, n = 2m+1: dim U | rank beta | ker beta == U^perp | U isotropic for W and A")
    for m in range(1, 6):
        n = 2*m+1
        for t in range(2):
            W, A = skew(n), skew(n); phi = lambda p: lin([W, A], p)
            U = span_U(phi, 2, n); dU = rank(U)
            rb, pts, Ms = beta_rank(phi, 2, n, [unit(n, i) for i in range(n)], m + 6)
            perp = kernel(U)   # lam with lam . u = 0
            zero = all(bordered(M, l) == 0 for l in perp for M in Ms[:4])
            print(f"  n={n} dimU={dU} (m+1={m+1}) rank beta={rb} ker⊇U^perp:{zero} iso:{isotropic(U, W) and isotropic(U, A)}")
    print("== N2 pencil = S (+) R, S generic of size 2eps+1, R = k blocks (x + mu_i y) J2, random congruence G")
    for eps, k in [(1, 1), (1, 2), (2, 1), (2, 2), (3, 2), (0, 2)]:
        n = 2*eps+1+2*k
        WS, AS = skew(2*eps+1), skew(2*eps+1)
        W0 = [[0]*n for _ in range(n)]; A0 = [[0]*n for _ in range(n)]
        for i in range(2*eps+1):
            for j in range(2*eps+1): W0[i][j] = WS[i][j]; A0[i][j] = AS[i][j]
        for b in range(k):
            i = 2*eps+1+2*b; mu = rnd()
            W0[i][i+1] = 1; W0[i+1][i] = Q-1; A0[i][i+1] = mu; A0[i+1][i] = (-mu) % Q
        G = [[rnd() for _ in range(n)] for _ in range(n)]
        cong = lambda M: [[sum(G[a][i]*M[a][b]*G[b][j] for a in range(n) for b in range(n) if M[a][b]) % Q for j in range(n)] for i in range(n)]
        W, A = cong(W0), cong(A0); phi = lambda p: lin([W, A], p)
        U = span_U(phi, 2, n); dU = rank(U)
        # in original coordinates: v = G x  (x in new coords); U ∩ R = 0 means the S-coordinates of G U have full rank
        GU = [[sum(G[i][j]*u[j] for j in range(n)) % Q for i in range(n)] for u in U]
        dS = rank([v[:2*eps+1] for v in GU])
        # completion: U + G^{-1}(one random line in each R-block)
        Ginv_cols = None
        # solve G x = w for w = line in block b
        def solve(w):
            M = [G[i][:] + [w[i]] for i in range(n)]
            # gaussian elimination
            ker = kernel([row for row in M])  # vectors (x, t) with G x + t w = 0
            v = next(v for v in ker if v[-1])
            t = (-pow(v[-1], Q-2, Q)) % Q
            return [x*t % Q for x in v[:-1]]
        lines = []
        for b in range(k):
            i = 2*eps+1+2*b; w = [0]*n; w[i] = rnd(); w[i+1] = rnd(); lines.append(solve(w))
        Bas = [U[j] for j in range(len(U))]
        L = Bas + lines
        print(f"  eps={eps} k={k} n={n}: dimU={dU} (eps+1={eps+1}) dim of S-part of U={dS} | completion dim={rank(L)} (ceil(n/2)={(n+1)//2}) iso W,A: {isotropic(L, W) and isotropic(L, A)}")
    print("== N3 B-66 graded pencil: Sel+ (a), Sel- (b), W = W+ (+) W-, A = [[0,C],[-C^T,0]]; dim(U∩Sel+) vs min(ceil(a/2), ceil((b+1)/2)); dim(U∩Sel-)")
    bad = 0; tot = 0
    for a in range(1, 10):
        row = []
        for b in range(1, 10):
            if (a+b) % 2 == 0: continue
            n = a+b
            Wp, Wm = skew(a), skew(b)
            C = [[rnd() for _ in range(b)] for _ in range(a)]
            W = [[0]*n for _ in range(n)]; A = [[0]*n for _ in range(n)]
            for i in range(a):
                for j in range(a): W[i][j] = Wp[i][j]
            for i in range(b):
                for j in range(b): W[a+i][a+j] = Wm[i][j]
            for i in range(a):
                for j in range(b): A[i][a+j] = C[i][j]; A[a+j][i] = (-C[i][j]) % Q
            phi = lambda p: lin([W, A], p)
            U = span_U(phi, 2, n)
            # U is graded: project
            up = rank([u[:a] for u in U]); um = rank([u[a:] for u in U]); dU = rank(U)
            pred = min((a+1)//2, (b+2)//2)
            tot += 1; bad += (up != pred) or (up + um != dU)
            row.append(f"b={b}:{up}/{pred}" + ("" if up + um == dU else "!g"))
        print(f"  a={a}: " + " ".join(row))
    print(f"  mismatches {bad}/{tot}")
    sys.stdout.flush()
