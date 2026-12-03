"""A-72: 2-variable regularity of the height pencil without 1-direction nondegeneracy.

Predictions recorded BEFORE running (log/A.md A750):
 (N1) #(regular & det H1 = 0 & det H2 = 0): 0 for n = 2 in both geometries;
      > 0 for (A) n >= 3 and for (B) with s+ != s- and n >= 3.   (95%)
 (N2) lowest-x coefficient (x^k, k = dim ker H2) equals
      det(L^T H1 K) * det(M^T H2 C) / (det[L|M] det[K|C])  (K,L right/left kernels of H2),
      zero failures (95%).
 (N3) regular => corank H1 <= rank H2 and corank H2 <= rank H1, zero failures (100%).
 (N4) for every degenerate H1 (det = 0) there is an H2 of the allowed type making the pencil
      regular iff corank H1 <= max allowed rank of H2 (90%): regularity is not a function of
      the cyclotomic data alone (4 bits).

Geometries (lemma 'even', A-71):
 (A) H1 symmetric, H2 alternating  (cyclotomic x Hida weight, Venerucci's A_wt)
 (B) J = diag(I_{s+}, -I_{s-}); H1 block diagonal symmetric, H2 off-diagonal (cyc x anticyc)
Exact rational arithmetic (fractions).
"""
import random
from fractions import Fraction as F

random.seed(72)

def det(M):
    n = len(M)
    A = [[F(x) for x in row] for row in M]
    d = F(1)
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None:
            return F(0)
        if p != c:
            A[c], A[p] = A[p], A[c]
            d = -d
        d *= A[c][c]
        for r in range(c + 1, n):
            if A[r][c] != 0:
                f = A[r][c] / A[c][c]
                A[r] = [A[r][j] - f * A[c][j] for j in range(n)]
    return d

def rank(M):
    if not M:
        return 0
    A = [[F(x) for x in row] for row in M]
    n, m = len(A), len(A[0])
    rk = 0
    for c in range(m):
        p = next((r for r in range(rk, n) if A[r][c] != 0), None)
        if p is None:
            continue
        A[rk], A[p] = A[p], A[rk]
        for r in range(n):
            if r != rk and A[r][c] != 0:
                f = A[r][c] / A[rk][c]
                A[r] = [A[r][j] - f * A[rk][j] for j in range(m)]
        rk += 1
    return rk

def kernel(M):
    """basis of right kernel (list of column vectors)."""
    n = len(M)
    m = len(M[0])
    A = [[F(x) for x in row] for row in M]
    piv = []
    rk = 0
    for c in range(m):
        p = next((r for r in range(rk, n) if A[r][c] != 0), None)
        if p is None:
            continue
        A[rk], A[p] = A[p], A[rk]
        pv = A[rk][c]
        A[rk] = [x / pv for x in A[rk]]
        for r in range(n):
            if r != rk and A[r][c] != 0:
                f = A[r][c]
                A[r] = [A[r][j] - f * A[rk][j] for j in range(m)]
        piv.append(c)
        rk += 1
    free = [c for c in range(m) if c not in piv]
    basis = []
    for f_ in free:
        v = [F(0)] * m
        v[f_] = F(1)
        for i, c in enumerate(piv):
            v[c] = -A[i][f_]
        basis.append(v)
    return basis

def T(M):
    return [list(r) for r in zip(*M)]

def mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]

def complement(K, n):
    """columns completing K (list of vectors) to a basis of Q^n."""
    cols = [list(v) for v in K]
    for i in range(n):
        e = [F(int(i == j)) for j in range(n)]
        if rank(T(cols + [e])) > len(cols):
            cols.append(e)
    return cols[len(K):]

def pencil_coeffs(H1, H2):
    """a[i] = coefficient of x^i y^(n-i) in det(x H1 + y H2)."""
    n = len(H1)
    pts = list(range(n + 1))
    vals = [det([[t * H1[i][j] + H2[i][j] for j in range(n)] for i in range(n)]) for t in pts]
    # Lagrange -> coefficients of polynomial in t (t = x/y)
    coeffs = [F(0)] * (n + 1)
    for k, tk in enumerate(pts):
        num = [F(1)]
        den = F(1)
        for m, tm in enumerate(pts):
            if m == k:
                continue
            num = [F(0)] + num
            for i in range(len(num) - 1):
                num[i] -= tm * num[i + 1]
            den *= (tk - tm)
        for i in range(n + 1):
            coeffs[i] += vals[k] * num[i] / den
    return coeffs

def rvec(n, lo=-3, hi=3):
    return [random.randint(lo, hi) for _ in range(n)]

def sym_rank(n, r):
    M = [[0] * n for _ in range(n)]
    for _ in range(r):
        v = rvec(n)
        c = random.choice([-2, -1, 1, 2])
        for i in range(n):
            for j in range(n):
                M[i][j] += c * v[i] * v[j]
    return M

def alt_rank(n, m):
    M = [[0] * n for _ in range(n)]
    for _ in range(m):
        u, v = rvec(n), rvec(n)
        for i in range(n):
            for j in range(n):
                M[i][j] += u[i] * v[j] - v[i] * u[j]
    return M

def model_A(n):
    r1 = random.randint(0, n)
    m = random.randint(0, n // 2)
    return sym_rank(n, r1), alt_rank(n, m)

def model_B(sp, sm, sign):
    n = sp + sm
    Ap = sym_rank(sp, random.randint(0, sp)) if sp else []
    Am = sym_rank(sm, random.randint(0, sm)) if sm else []
    rb = random.randint(0, min(sp, sm))
    B = [[0] * sm for _ in range(sp)]
    for _ in range(rb):
        u, v = rvec(sp), rvec(sm)
        for i in range(sp):
            for j in range(sm):
                B[i][j] += u[i] * v[j]
    H1 = [[0] * n for _ in range(n)]
    H2 = [[0] * n for _ in range(n)]
    for i in range(sp):
        for j in range(sp):
            H1[i][j] = Ap[i][j]
    for i in range(sm):
        for j in range(sm):
            H1[sp + i][sp + j] = Am[i][j]
    for i in range(sp):
        for j in range(sm):
            H2[i][sp + j] = B[i][j]
            H2[sp + j][i] = sign * B[i][j]
    return H1, H2

def endpoint_check(H1, H2, a):
    n = len(H1)
    K = kernel(H2)
    L = kernel(T(H2))
    k = len(K)
    if k == 0:
        return a[0] == det(H2), k
    C = complement(K, n)
    Mc = complement(L, n)
    KC = T(K + C)
    LM = T(L + Mc)
    pred = det(mul(mul(T(T(L)), H1), T(K))) * det(mul(mul(T(T(Mc)), H2), T(C))) / (det(LM) * det(KC))
    low_ok = all(a[i] == 0 for i in range(k))
    return (low_ok and a[k] == pred), k

def run(label, gen, trials):
    stats = dict(total=0, regular=0, reg_both_degen=0, endpoint_fail=0, nec_fail=0, even_fail=0)
    example = None
    for _ in range(trials):
        H1, H2 = gen()
        n = len(H1)
        a = pencil_coeffs(H1, H2)
        reg = any(x != 0 for x in a)
        d1, d2 = det(H1), det(H2)
        r1, r2 = rank(H1), rank(H2)
        stats['total'] += 1
        # lemma 'even': only x^{n-2j} y^{2j} terms
        if any(a[i] != 0 for i in range(n + 1) if (n - i) % 2 == 1):
            stats['even_fail'] += 1
        if reg:
            stats['regular'] += 1
            if d1 == 0 and d2 == 0:
                stats['reg_both_degen'] += 1
                if example is None:
                    example = (H1, H2, a)
            if not (n - r1 <= r2 and n - r2 <= r1):
                stats['nec_fail'] += 1
        ok, _ = endpoint_check(H1, H2, a)
        if not ok:
            stats['endpoint_fail'] += 1
    print(label, stats)
    if example:
        H1, H2, a = example
        print('   example H1 =', H1, ' H2 =', H2, ' coeffs(x^i y^(n-i)) =', [str(x) for x in a])
    return stats

print('== (N1)-(N3) geometry (A): H1 symmetric, H2 alternating')
for n in range(2, 7):
    run(f'(A) n={n}', lambda n=n: model_A(n), 300)
print('== (N1)-(N3) geometry (B): J-graded, H2 off-diagonal (sign +1: symmetric, -1: skew)')
for sp, sm in [(1, 1), (2, 0), (2, 1), (3, 1), (2, 2), (3, 2), (4, 1), (3, 3)]:
    for sign in (1, -1):
        run(f'(B) s+={sp} s-={sm} sign={sign:+d}', lambda sp=sp, sm=sm, sign=sign: model_B(sp, sm, sign), 200)

print('== (N4) regularity is not a function of H1 (cyclotomic data) alone')
fails = 0
tot = 0
for n in range(2, 7):
    for _ in range(60):
        c = random.randint(1, n)
        H1 = sym_rank(n, n - c)
        if rank(H1) != n - c:
            continue
        tot += 1
        maxrank2 = 2 * (n // 2)
        expect = c <= maxrank2
        found_reg = False
        found_nonreg = False
        for _ in range(40):
            H2 = alt_rank(n, random.randint(0, n // 2))
            a = pencil_coeffs(H1, H2)
            if any(x != 0 for x in a):
                found_reg = True
            else:
                found_nonreg = True
            if found_reg and found_nonreg:
                break
        if found_reg != expect or not found_nonreg:
            fails += 1
print(f'(A) degenerate H1 tested: {tot}, mismatches with prediction (regular H2 exists iff corank<=2[n/2], and H2=0 always non-regular): {fails}')
