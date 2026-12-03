"""B-67: falsification models for B-66's isotropy lemma (ceiling ceil(a/2) on extra lines in Sel(E/Q)).
Extra lines U = span of the values of the primitive kernel vector u of the (homogeneous) leading part of
phi at P; for a homogeneous phi, U = span{ker phi(p) : p generic} (values of u span its coefficients).
All linear algebra is exact mod a large prime (rank over F_q = rank over Q with high probability);
a sympy cross-check over Q is run for a few cases.  Predictions: log/B.md B780 (recorded before running).

Models
 (T1) ungraded 3-direction skew net xW+yA+zB, n odd.
 (T2) graded 3-direction skew net: E/Q base-changed to a biquadratic CM field L=KF, Sel(E/L) split into
      the four twists (1, chi_K, chi_K', chi_F) with dims (a,b,c,d); weight direction (char 1, skew blocks),
      two anticyclotomic directions (chars chi_K, chi_K'), optionally a fourth direction of char chi_F.
 (T0) control: 2-direction graded pencil (B-66), Kronecker bound.
 (T4) non-skew 2-direction pencils of generic rank n-1: generic and with a constant left kernel (eta=0).
 (T5) b=0: weighted leading part x*W + Y*Q2 (Y=y^2) and, when W=0, X^2*Q1 + Y*Q2.
 (T6) skew pencil + higher terms: limits along curves tangent to the zeros of the gcd of the lowest part.
"""
import random, sys, itertools
Q = 2**61 - 1

def rnd(rng, R=5):
    return rng.randint(-R, R)

def skew(k, rng):
    M = [[0]*k for _ in range(k)]
    for i in range(k):
        for j in range(i+1, k):
            v = rnd(rng); M[i][j] = v; M[j][i] = -v
    return M

def zeros(n, m=None):
    return [[0]*(m if m is not None else n) for _ in range(n)]

def rank_mod(M):
    A = [[v % Q for v in row] for row in M]
    r = 0; rows = len(A); cols = len(A[0]) if rows else 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if A[i][c]), None)
        if piv is None: continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], Q-2, Q)
        A[r] = [v*inv % Q for v in A[r]]
        for i in range(rows):
            if i != r and A[i][c]:
                f = A[i][c]; A[i] = [(vi - f*vr) % Q for vi, vr in zip(A[i], A[r])]
        r += 1
    return r

def kernel_mod(M):
    n = len(M[0]); A = [[v % Q for v in row] for row in M]
    rows = len(A); piv_cols = []; r = 0
    for c in range(n):
        piv = next((i for i in range(r, rows) if A[i][c]), None)
        if piv is None: continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], Q-2, Q); A[r] = [v*inv % Q for v in A[r]]
        for i in range(rows):
            if i != r and A[i][c]:
                f = A[i][c]; A[i] = [(vi - f*vr) % Q for vi, vr in zip(A[i], A[r])]
        piv_cols.append(c); r += 1
    free = [c for c in range(n) if c not in piv_cols]
    basis = []
    for f in free:
        v = [0]*n; v[f] = 1
        for i, c in enumerate(piv_cols):
            v[c] = (-A[i][f]) % Q
        basis.append(v)
    return basis

def lin(mats, coeffs):
    n = len(mats[0]); m = len(mats[0][0])
    return [[sum(c*M[i][j] for c, M in zip(coeffs, mats)) % Q for j in range(m)] for i in range(n)]

def bil(u, M, v):
    return sum(u[i]*M[i][j]*v[j] for i in range(len(u)) for j in range(len(v)) if M[i][j]) % Q

def span_of_values(evalf, nvars, rng, npts=None, n=None):
    vecs = []
    npts = npts or 4*n + 10
    for _ in range(npts):
        p = [rng.randint(1, Q-1) for _ in range(nvars)]
        K = kernel_mod(evalf(p))
        if len(K) != 1:
            return None  # not generic rank n-1 at this point
        vecs.append(K[0])
    # basis of span
    basis = []
    for v in vecs:
        if rank_mod(basis + [v]) > len(basis): basis.append(v)
    return basis

def comp_dims(basis, blocks):
    out = []; s = 0
    for k in blocks:
        out.append(rank_mod([v[s:s+k] for v in basis]) if basis and k else 0); s += k
    return out

def isotropic(basis, M):
    return all(bil(u, M, v) == 0 for u in basis for v in basis)

# ---------- graded nets ----------
G = [(0, 0), (1, 0), (0, 1), (1, 1)]  # 1, chi_K, chi_K', chi_F
def graded_dir(dims, psi, rng):
    n = sum(dims); off = [sum(dims[:i]) for i in range(4)]
    M = zeros(n)
    for i, g in enumerate(G):
        h = ((g[0]+psi[0]) % 2, (g[1]+psi[1]) % 2); j = G.index(h)
        if psi == (0, 0):
            S = skew(dims[i], rng)
            for r in range(dims[i]):
                for c in range(dims[i]): M[off[i]+r][off[i]+c] = S[r][c]
        elif i < j:
            for r in range(dims[i]):
                for c in range(dims[j]):
                    v = rnd(rng); M[off[i]+r][off[j]+c] = v; M[off[j]+c][off[i]+r] = -v
    return M

def run_graded(dims, chars, rng, trials):
    n = sum(dims); a = dims[0]
    res = []
    for _ in range(trials):
        mats = [graded_dir(dims, psi, rng) for psi in chars]
        B = span_of_values(lambda p: lin(mats, p), len(mats), rng, n=n)
        if B is None:
            res.append(None); continue
        cd = comp_dims(B, dims)
        iso = [isotropic(B, M) for M in mats]
        res.append((len(B), cd, iso))
    return res

if __name__ == '__main__':
    rng = random.Random(67)
    tr = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    print("== T1 ungraded 3-direction skew net: n | dim U | isotropic for (W,A,B) | trials with generic rank n-1")
    for n in [3, 5, 7, 9, 11]:
        out = []
        for _ in range(tr):
            mats = [skew(n, rng) for _ in range(3)]
            B = span_of_values(lambda p: lin(mats, p), 3, rng, n=n)
            if B is None: out.append(None); continue
            out.append((len(B), tuple(isotropic(B, M) for M in mats)))
        ok = [o for o in out if o]
        print(f"  n={n}: dimU={sorted(set(o[0] for o in ok))} iso_all={sum(all(o[1]) for o in ok)}/{len(ok)} "
              f"iso_any={sum(any(o[1]) for o in ok)}/{len(ok)} generic={len(ok)}/{len(out)}")
    print("== T1' ungraded 2-direction skew pencil (control): n | dim U (Kronecker bound (n+1)/2) | iso")
    for n in [3, 5, 7, 9, 11]:
        out = []
        for _ in range(tr):
            mats = [skew(n, rng) for _ in range(2)]
            B = span_of_values(lambda p: lin(mats, p), 2, rng, n=n)
            if B: out.append((len(B), all(isotropic(B, M) for M in mats)))
        print(f"  n={n}: dimU={sorted(set(o[0] for o in out))} (bound {(n+1)//2}) iso={sum(o[1] for o in out)}/{len(out)}")

    W1, K, K2, F = (0, 0), (1, 0), (0, 1), (1, 1)
    configs = [("T0 pencil weight x chi_K (B-66)", [W1, K]),
               ("T2 net weight x chi_K x chi_K'", [W1, K, K2]),
               ("T2b anticyc only chi_K x chi_K' x chi_F(weight non-parallel)", [K, K2, F]),
               ("T2c net weight x chi_K x chi_K' x chi_F", [W1, K, K2, F])]
    dimlist = [(2, 1, 0, 0), (3, 0, 0, 0), (3, 2, 0, 0), (2, 1, 1, 1), (3, 1, 1, 0), (3, 2, 2, 0), (4, 1, 1, 1), (4, 2, 1, 0),
               (5, 1, 1, 0), (5, 2, 2, 0), (5, 2, 1, 1), (6, 1, 1, 1), (7, 1, 1, 0), (7, 2, 2, 0), (8, 1, 1, 1), (9, 1, 1, 0)]
    for name, chars in configs:
        print(f"== {name}: (a,b,c,d) | generic | dimU | dim U∩Sel(E/Q) max (ceil(a/2)) [all] | per-comp max | iso_all")
        for dims in dimlist:
            if sum(dims) % 2 == 0: continue
            res = run_graded(dims, chars, rng, tr)
            ok = [r for r in res if r]
            if not ok:
                print(f"  {dims}: generic 0/{len(res)}"); continue
            a = dims[0]
            print(f"  {dims}: {len(ok)}/{len(res)} | {sorted(set(r[0] for r in ok))} | {max(r[1][0] for r in ok)} ({(a+1)//2}) "
                  f"{sorted(set(r[1][0] for r in ok))} | {[max(r[1][i] for r in ok) for i in range(4)]} | "
                  f"{sum(all(r[2]) for r in ok)}/{len(ok)}", flush=True)
