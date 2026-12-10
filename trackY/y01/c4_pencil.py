"""Y-01 claims C4/C5 (B-66 lemma isotropic, H-39 Lemma U (d)=U3, B-67 Kronecker minimal index,
A-77 lemma 'unique half').
Alternating pencil xW + yA on F_p^n.
 S_D = homogeneous polynomial kernel vectors of degree D (coefficients over F_p).
 k = dim_{F(x,y)} ker = dim S_n - dim S_{n-1};  U = span of all coefficients of S_n.
Claims tested (k = 1, i.e. generic rank n-1):
 C4a  U is totally isotropic for W and for A.
 C4b  dim U = eps+1 <= ceil(n/2), eps = minimal degree.
 C5   (n = 2m+1, dim U = m+1) every (m+1)-dim subspace isotropic for both W and A equals U.
Also recorded (no claim): same quantities when k >= 2.
Usage: python3 c4_pencil.py p n samples  (samples = 0 -> exhaustive)
"""
import sys, itertools, math
import numpy as np
import gf


def alt_from(vals, n):
    A = np.zeros((n, n), dtype=np.int64)
    idx = 0
    for i in range(n):
        for j in range(i + 1, n):
            A[i, j] = vals[idx]; A[j, i] = -vals[idx]
            idx += 1
    return A


def poly_kernel(W, A, D, p):
    n = W.shape[0]
    rows = (D + 2) * n
    cols = (D + 1) * n
    M = np.zeros((rows, cols), dtype=np.int64)
    for j in range(D + 2):
        if j <= D:
            M[j * n:(j + 1) * n, j * n:(j + 1) * n] = W
        if 1 <= j <= D + 1:
            M[j * n:(j + 1) * n, (j - 1) * n:j * n] = A
    return gf.nullspace(M % p, p)  # rows: concatenated (v_0..v_D)


def analyse(W, A, p):
    n = W.shape[0]
    dims = []
    Sn = None
    for D in range(n + 1):
        S = poly_kernel(W, A, D, p)
        dims.append(S.shape[0])
        if D == n:
            Sn = S
    k = dims[n] - dims[n - 1]
    eps = next((D for D in range(n + 1) if dims[D] > 0), None)
    if Sn.shape[0]:
        U = gf.rowspace(Sn.reshape(-1, n), p)
    else:
        U = np.zeros((0, n), dtype=np.int64)
    return k, eps, U


def main():
    p = int(sys.argv[1]); n = int(sys.argv[2]); samples = int(sys.argv[3])
    rng = np.random.default_rng(1209 + 31 * n + p)
    m2 = n * (n - 1) // 2
    m = (n - 1) // 2
    Ls = None
    if n % 2 == 1 and n <= 5:
        Ls = np.array(list(gf.all_subspaces(n, m + 1, p)))
    if samples == 0:
        it = ((a, b) for a in itertools.product(range(p), repeat=m2) for b in itertools.product(range(p), repeat=m2))
    else:
        it = ((rng.integers(0, p, size=m2), rng.integers(0, p, size=m2)) for _ in range(samples))
    stat = {}
    bad = {'C4a': 0, 'C4b': 0, 'C5': 0}
    shown = 0
    for a, b in it:
        W = alt_from(a, n) % p; A = alt_from(b, n) % p
        k, eps, U = analyse(W, A, p)
        du = U.shape[0]
        iso = (not du) or (not np.any((U @ W @ U.T) % p) and not np.any((U @ A @ U.T) % p))
        key = (k, eps if k == 1 else None, du, iso)
        stat[key] = stat.get(key, 0) + 1
        if k == 1:
            if not iso:
                bad['C4a'] += 1
                if shown < 5:
                    print('C4a COUNTEREXAMPLE W=', W.tolist(), 'A=', A.tolist(), 'U=', U.tolist()); shown += 1
            if not (du == eps + 1 and du <= math.ceil(n / 2)):
                bad['C4b'] += 1
                if shown < 5:
                    print('C4b COUNTEREXAMPLE', du, eps, W.tolist(), A.tolist()); shown += 1
            if Ls is not None and du == m + 1:
                gW = np.einsum('kij,jl,kml->kim', Ls, W, Ls) % p
                gA = np.einsum('kij,jl,kml->kim', Ls, A, Ls) % p
                ok = ~(gW.reshape(len(Ls), -1).any(1) | gA.reshape(len(Ls), -1).any(1))
                cand = Ls[ok]
                Ucan = gf.rowspace(U, p)
                others = [L for L in cand if not np.array_equal(gf.rowspace(L, p), Ucan)]
                if len(cand) != 1 or others:
                    bad['C5'] += 1
                    if shown < 5:
                        print('C5 COUNTEREXAMPLE ncommon=', len(cand), 'W=', W.tolist(), 'A=', A.tolist(), 'U=', U.tolist(),
                              'other=', others[0].tolist() if others else None); shown += 1
    print(f'p={p} n={n} mode={"all" if samples == 0 else samples}')
    for key in sorted(stat, key=lambda t: tuple(-1 if v is None else int(v) for v in t)):
        print('  (k, eps, dimU, U_isotropic)=', key, 'count=', stat[key])
    print('BAD', bad)


if __name__ == '__main__':
    main()
