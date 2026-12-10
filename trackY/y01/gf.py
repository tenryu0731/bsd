"""Small exact linear algebra over prime fields F_p (p small), for Y-01 counter-model search.
All matrices are numpy int64 arrays with entries in [0, p)."""
import itertools
import numpy as np


def rref(M, p):
    """Return (R, pivots) reduced row echelon form of M over F_p."""
    A = np.array(M, dtype=np.int64) % p
    rows, cols = A.shape
    piv = []
    r = 0
    for c in range(cols):
        if r >= rows:
            break
        nz = np.nonzero(A[r:, c])[0]
        if len(nz) == 0:
            continue
        i = r + nz[0]
        if i != r:
            A[[r, i]] = A[[i, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        A[r] = (A[r] * inv) % p
        for i2 in range(rows):
            if i2 != r and A[i2, c]:
                A[i2] = (A[i2] - A[i2, c] * A[r]) % p
        piv.append(c)
        r += 1
    return A[:r], piv


def rank(M, p):
    if M.size == 0:
        return 0
    return len(rref(M, p)[1])


def nullspace(M, p):
    """Basis (as rows) of {x : M x = 0}."""
    M = np.array(M, dtype=np.int64) % p
    n = M.shape[1]
    if M.shape[0] == 0:
        return np.eye(n, dtype=np.int64)
    R, piv = rref(M, p)
    free = [c for c in range(n) if c not in piv]
    basis = []
    for f in free:
        v = np.zeros(n, dtype=np.int64)
        v[f] = 1
        for i, c in enumerate(piv):
            v[c] = (-R[i, f]) % p
        basis.append(v)
    if not basis:
        return np.zeros((0, n), dtype=np.int64)
    return np.array(basis, dtype=np.int64)


def rowspace(V, p):
    """Canonical basis (rref rows) of the span of the rows of V."""
    V = np.array(V, dtype=np.int64).reshape(-1, V.shape[-1]) % p
    if V.shape[0] == 0:
        return V
    R, _ = rref(V, p)
    return R


def same_space(U, V, p):
    a, b = rowspace(U, p), rowspace(V, p)
    return a.shape == b.shape and np.array_equal(a, b)


def mat_pow(A, k, p):
    n = A.shape[0]
    R = np.eye(n, dtype=np.int64)
    B = A % p
    while k:
        if k & 1:
            R = (R @ B) % p
        B = (B @ B) % p
        k >>= 1
    return R


def det(M, p):
    A = np.array(M, dtype=np.int64) % p
    n = A.shape[0]
    d = 1
    for c in range(n):
        nz = np.nonzero(A[c:, c])[0]
        if len(nz) == 0:
            return 0
        i = c + nz[0]
        if i != c:
            A[[c, i]] = A[[i, c]]
            d = -d
        d = d * int(A[c, c]) % p
        inv = pow(int(A[c, c]), p - 2, p)
        for i2 in range(c + 1, n):
            if A[i2, c]:
                A[i2] = (A[i2] - A[i2, c] * inv * A[c]) % p
    return d % p


def all_subspaces(n, k, p):
    """Yield all k-dim subspaces of F_p^n as rref k x n matrices."""
    for piv in itertools.combinations(range(n), k):
        # free positions: (i, c) with c > piv[i], c not in piv
        free = [(i, c) for i in range(k) for c in range(piv[i] + 1, n) if c not in piv]
        for vals in itertools.product(range(p), repeat=len(free)):
            M = np.zeros((k, n), dtype=np.int64)
            for i in range(k):
                M[i, piv[i]] = 1
            for (i, c), v in zip(free, vals):
                M[i, c] = v
            yield M


def rand_alt(n, p, rng):
    A = rng.integers(0, p, size=(n, n))
    A = np.triu(A, 1)
    return (A - A.T) % p


def poly_mul(a, b, p):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] = (r[i + j] + x * y) % p
    return r


def poly_trim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def charpoly(A, p):
    """Characteristic polynomial det(tI - A) over F_p, coefficients low->high. (Faddeev-LeVerrier fails in char p; use Hessenberg-free interpolation.)"""
    n = A.shape[0]
    # interpolate at n+1 points in F_p if p > n, else use Berkowitz-like naive expansion via evaluation in extension is heavy;
    # use the Berkowitz algorithm (division free).
    return berkowitz(A, p)


def berkowitz(A, p):
    A = np.array(A, dtype=np.int64) % p
    n = A.shape[0]
    # returns coeffs of det(tI - A) high->low then reversed
    vect = [1]
    for r in range(n):
        # submatrix A[:r+1,:r+1]; partition
        a = int(A[r, r])
        R = A[r, :r]
        C = A[:r, r]
        Ar = A[:r, :r]
        # Toeplitz column: [1, -a, -R C, -R A C, ..., -R A^{r-1} C]
        col = [1, (-a) % p]
        v = C.copy()
        for k in range(r):
            col.append((-int(R @ v)) % p)
            v = (Ar @ v) % p
        # Toeplitz lower triangular (r+2) x (r+1) times vect
        new = []
        for i in range(r + 2):
            s = 0
            for j in range(r + 1):
                if 0 <= i - j < len(col) and j < len(vect):
                    s += col[i - j] * vect[j]
            new.append(s % p)
        vect = new
    # vect is high->low coefficients of det(tI - A)
    return list(reversed(vect))
