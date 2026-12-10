"""Y-01 claim C7 (A-77 lemma 'bordered half'): for an alternating pencil phi = W + tA on F_p^n, n = 2m+1,
beta(lambda) := Pf [[phi, lambda],[-lambda^T, 0]] (a polynomial in t, linear in lambda).
Claim: U^perp = ker beta and dim U = rank beta  (U = coefficient span of polynomial kernel vectors).
Tested with generic rank n-1 (k = 1) and recorded for k >= 2.
Usage: python3 c7_bordered.py p n samples
"""
import sys
import numpy as np
import gf
from c4_pencil import alt_from, analyse


def padd(a, b, p):
    L = max(len(a), len(b))
    return [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(L)]


def pfaff(M, p):
    """M: list of lists of polynomials (coef lists), alternating, even size."""
    n = len(M)
    if n == 0:
        return [1]
    res = [0]
    for j in range(1, n):
        if not any(M[0][j]):
            continue
        idx = [k for k in range(n) if k not in (0, j)]
        sub = [[M[a][b] for b in idx] for a in idx]
        term = gf.poly_mul(M[0][j], pfaff(sub, p), p)
        if j % 2 == 0:
            term = [(-c) % p for c in term]
        res = padd(res, term, p)
    return res


def main():
    p = int(sys.argv[1]); n = int(sys.argv[2]); samples = int(sys.argv[3])
    rng = np.random.default_rng(77 + p + n)
    m2 = n * (n - 1) // 2
    bad = 0; stats = {}
    for _ in range(samples):
        W = alt_from(rng.integers(0, p, size=m2), n) % p
        A = alt_from(rng.integers(0, p, size=m2), n) % p
        k, eps, U = analyse(W, A, p)
        phi = [[[int(W[i, j]), int(A[i, j])] for j in range(n)] for i in range(n)]
        # beta(e_i): bordered matrix
        cols = []
        for i in range(n):
            lam = [[1, 0] if r == i else [0, 0] for r in range(n)]
            M = [row[:] + [lam[r]] for r, row in enumerate(phi)]
            M.append([[(-c) % p for c in lam[r]] for r in range(n)] + [[0]])
            pf = pfaff(M, p)
            cols.append(pf + [0] * (n + 2 - len(pf)))
        Bm = np.array(cols, dtype=np.int64).T % p  # rows: coefficient of t^d ; cols: lambda = e_i
        kerb = gf.nullspace(Bm, p)  # lambdas with beta(lambda) == 0
        rb = gf.rank(Bm, p)
        du = U.shape[0]
        if du:
            Uperp = gf.nullspace(U, p)
        else:
            Uperp = np.eye(n, dtype=np.int64)
        same = gf.same_space(kerb, Uperp, p) if kerb.shape[0] and Uperp.shape[0] else (kerb.shape[0] == Uperp.shape[0])
        ok = same and rb == du
        key = (k, du, rb, bool(same))
        stats[key] = stats.get(key, 0) + 1
        if k == 1 and not ok:
            bad += 1
            if bad <= 3:
                print('C7 COUNTEREXAMPLE', W.tolist(), A.tolist(), U.tolist(), rb)
    print(f'p={p} n={n} samples={samples}')
    for key in sorted(stats):
        print('  (k, dimU, rank beta, U^perp==ker beta)=', key, stats[key])
    print('BAD(k=1)', bad)


if __name__ == '__main__':
    main()
