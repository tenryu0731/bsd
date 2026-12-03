"""X-38 numerical falsification tests (written before running; predictions below).

T1 (P6): fix the traces of n generators A_i in SL2(R) (elliptic, |tr|<2, i.e. "Frobenius
    data").  The differential of A -> (tr A_i, tr A_iA_j, tr A_iA_jA_k) has rank 3n-3
    (character variety of F_n), and with tr A_i fixed the remaining free directions are
    2n-3.  Prediction: ranks n=2:3/1, n=3:6/3, n=4:9/5 (total/with traces fixed).
    Also tr(g h^{-1}) = 2 + 2 sin^2(a)(cosh d - 1) for rotations by a about points at
    hyperbolic distance d: pair traces are a free continuous parameter.
T2 (P5): h^1 via Fox calculus. Same image, same trace function on every element:
    F2=<a,b>  -> h1 = 2 ; F3=<a,b,c> with rho(c)=rho(a)rho(b) -> h1 = 4 ;
    <a,b,c | c^{-1}ab> (=F2) with same rho -> h1 = 2.  Prediction exactly 2,4,2.
T3 (P4): bad multiplicative prime N of 11a1, 37a1, 389a1 (prime conductor):
    a_N = N - #affine points of the reduction.  Prediction a_11=+1, a_37=-1, a_389=+1
    (= root number eps = -w_N), and the normalised Weil-Deligne Frobenius trace
    a_N (N+1)/sqrt(N) has |.|>2 (hyperbolic).  Good primes stay |a_l|/sqrt(l)<2.
T4: Fricke matrix [[0,-1],[N,0]]/sqrt(N): trace 0, square = -1 (elliptic, order 2 in PSL2).
    Hecke double coset diag(1,l)/sqrt(l): trace (l+1)/sqrt(l), independent of E.
"""
import numpy as np, itertools, math
rng = np.random.default_rng(38)

def rot(a, center_d=0.0, phi=0.0):
    # rotation by angle a about the point at distance d from i in direction phi
    R = np.array([[math.cos(a/2), -math.sin(a/2)], [math.sin(a/2), math.cos(a/2)]])
    D = np.array([[math.exp(center_d/2), 0], [0, math.exp(-center_d/2)]])
    K = np.array([[math.cos(phi/2), -math.sin(phi/2)], [math.sin(phi/2), math.cos(phi/2)]])
    X = K @ D
    return X @ R @ np.linalg.inv(X)

def exp_sl2(Y):
    # matrix exponential for 2x2 traceless
    dl = -np.linalg.det(Y)  # Y^2 = dl * I
    if dl > 0:
        r = math.sqrt(dl); return math.cosh(r) * np.eye(2) + math.sinh(r) / r * Y
    if dl < 0:
        r = math.sqrt(-dl); return math.cos(r) * np.eye(2) + math.sin(r) / r * Y
    return np.eye(2) + Y

basis = [np.array([[1.,0],[0,-1]]), np.array([[0,1.],[0,0]]), np.array([[0,0],[1.,0]])]

def trace_map(As, fixed=False):
    n = len(As)
    out = []
    if not fixed:
        out += [np.trace(A) for A in As]
    for i, j in itertools.combinations(range(n), 2):
        out.append(np.trace(As[i] @ As[j]))
    for i, j, k in itertools.combinations(range(n), 3):
        out.append(np.trace(As[i] @ As[j] @ As[k]))
    return np.array(out)

def T1():
    res = {}
    for n in (2, 3, 4):
        As = [rot(rng.uniform(0.3, 2.8), rng.uniform(0.1, 2.0), rng.uniform(0, 6.28)) for _ in range(n)]
        eps = 1e-6
        # tangent directions: A_i -> A_i exp(eps Y)
        cols_all, cols_fixed = [], []
        f0 = trace_map(As)
        for i in range(n):
            for Y in basis:
                Bs = [A.copy() for A in As]
                Bs[i] = As[i] @ exp_sl2(eps * Y)
                cols_all.append((trace_map(Bs) - f0) / eps)
        J = np.array(cols_all).T
        r_all = np.linalg.matrix_rank(J, tol=1e-4)
        # fixed traces: restrict to kernel of d(tr A_i)
        Jtr = J[:n, :]
        # null space of Jtr
        u, s, vt = np.linalg.svd(Jtr)
        null = vt[np.sum(s > 1e-6):].T
        r_fixed = np.linalg.matrix_rank(J[n:, :] @ null, tol=1e-4)
        res[n] = (r_all, r_fixed)
    # pair-trace formula
    errs = []
    for _ in range(2000):
        a = rng.uniform(0.1, 3.0); d = rng.uniform(0, 4); phi = rng.uniform(0, 6.28)
        g = rot(a); h = rot(a, d, phi)
        lhs = np.trace(g @ np.linalg.inv(h))
        # rotation by matrix angle a/2 in SO(2) acts on H by angle a; formula in terms of half-angle
        s = math.sin(a/2)
        rhs = 2 + 2 * s**2 * (math.cosh(d) - 1)
        errs.append(abs(lhs - rhs))
    return res, max(errs)

def fox_h1(gens_imgs, rels):
    """gens_imgs: list of 2x2 matrices; rels: list of words (list of (index, +-1)).
    Z^1 = {(v_g)}: for each relation word w, Fox derivative sum = 0. B^1 = (rho(g)-1)v."""
    n = len(gens_imgs)
    inv = [np.linalg.inv(M) for M in gens_imgs]
    rows = []
    for w in rels:
        # cocycle: c(xy) = c(x) + x c(y); c(x^{-1}) = -x^{-1} c(x)
        blk = [np.zeros((2, 2)) for _ in range(n)]
        prefix = np.eye(2)
        for (i, e) in w:
            if e == 1:
                blk[i] += prefix
                prefix = prefix @ gens_imgs[i]
            else:
                prefix = prefix @ inv[i]
                blk[i] -= prefix
        rows.append(np.hstack(blk))
    Z = np.vstack(rows) if rows else np.zeros((0, 2 * n))
    dimZ = 2 * n - (np.linalg.matrix_rank(Z, tol=1e-8) if rows else 0)
    B = np.vstack([M - np.eye(2) for M in gens_imgs])
    dimB = np.linalg.matrix_rank(B, tol=1e-8)
    return dimZ - dimB

def T2():
    A = rot(1.1, 0.0); Bm = rot(0.7, 1.3, 0.4)
    C = A @ Bm
    h_F2 = fox_h1([A, Bm], [])
    h_F3 = fox_h1([A, Bm, C], [])
    h_pres = fox_h1([A, Bm, C], [[(2, -1), (0, 1), (1, 1)]])
    return h_F2, h_F3, h_pres, np.trace(C)

def count_affine(a1, a2, a3, a4, a6, p):
    xs = np.arange(p)
    cnt = 0
    for x in range(p):
        rhs = (x**3 + a2 * x * x + a4 * x + a6) % p
        for y in range(p):
            if (y * y + a1 * x * y + a3 * y - rhs) % p == 0:
                cnt += 1
    return cnt

def T3():
    curves = {"11a1": ((0, -1, 1, -10, -20), 11), "37a1": ((0, 0, 1, -1, 0), 37), "389a1": ((0, 1, 1, -2, 0), 389)}
    out = {}
    for name, (ai, N) in curves.items():
        aN = N - count_affine(*ai, N)
        hyp = aN * (N + 1) / math.sqrt(N)
        good = [l for l in (2, 3, 5, 7, 13, 17, 19, 23) if l != N]
        mx = max(abs(l - count_affine(*ai, l)) / math.sqrt(l) for l in good)
        out[name] = (aN, round(hyp, 4), round(mx, 4))
    return out

def T4():
    res = []
    for N in (11, 37, 389):
        F = np.array([[0, -1.], [N, 0]]) / math.sqrt(N)
        res.append((N, np.trace(F), np.allclose(F @ F, -np.eye(2))))
    hecke = [(l, (l + 1) / math.sqrt(l)) for l in (2, 3, 5, 7)]
    return res, hecke

if __name__ == "__main__":
    r1, e1 = T1()
    print("T1 ranks (total, traces fixed):", r1, " pair-trace formula max err:", e1)
    print("T2 h1(F2), h1(F3 same image), h1(<a,b,c|c=ab>), tr C:", T2())
    print("T3 (a_N, a_N(N+1)/sqrt N, max_good |a_l|/sqrt l):", T3())
    print("T4 Fricke (N, tr, F^2=-1); Hecke diag(1,l) traces:", T4())
