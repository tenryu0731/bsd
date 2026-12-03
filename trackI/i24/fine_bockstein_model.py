"""I-24 stage 1: Lambda-adic height presentation model for the fine Selmer group.

Model (localised at T=0, p inverted; R = F_p[[T]] as a stand-in DVR):
  M   = X_Sel   = R^r / T*H(T) R^r          (H(T) symmetric, H(0) = p-adic height matrix)
  c   = l(T) in R^r, l(0) = log vector       (image of the local-at-p generator)
  X_0 = M / R c                             (fine Selmer, Poitou-Tate: 0 -> C -> M -> X_0 -> 0)
Predictions recorded in log/I.md I200 before running:
  P1  AS-28 (M semisimple, r blocks of length 1)   <=> det H(0) != 0
  P2  AS-58 (X_0 semisimple, r-1 blocks)           <=> rad H(0) ∩ ker l(0) = 0
  P3  A61: AS-28 <=> AS-58 and AS-59 (k = len M - len X_0 == 1)
  P4  r = 2: not AS-58 <=> q == 0 and det H(0) == 0,  q = l^T adj(H) l = h(P0,P0), P0 = J l
  P5  Rubin relation: T^k l = T H w  =>  H(0) w(0) = [k==1] l(0), w(0) != 0  (u = w(0) universal-norm bottom)
  P6  r = 2, AS-58: q == 0 <=> u in ker l(0)   (case B), and in case B AS-58 <=> AS-59
  P7  general r: Reg_0 := l^T adj(H) l != 0 => AS-58 ; for r = 2 AS-58 <=> Reg_0 != 0 or det != 0
"""
import random, itertools, sys
N = 14  # truncation T^N

def padd(a, b, p): return [(x + y) % p for x, y in zip(a, b)]
def pmul(a, b, p):
    c = [0] * N
    for i, x in enumerate(a):
        if x:
            for j in range(N - i):
                c[i + j] = (c[i + j] + x * b[j]) % p
    return c
def pval(a):
    for i, x in enumerate(a):
        if x: return i
    return N
def pinv_unit(a, p):  # inverse of a power series with a[0] != 0
    inv0 = pow(a[0], p - 2, p)
    b = [0] * N; b[0] = inv0
    for n in range(1, N):
        s = sum(a[i] * b[n - i] for i in range(1, n + 1)) % p
        b[n] = (-s * inv0) % p
    return b
def shift_down(a, v): return a[v:] + [0] * v  # divide by T^v (assumes valuation >= v)

def smith_vals(A, p):
    """valuations of elementary divisors of matrix A (list of rows of series) over F_p[[T]]/T^N"""
    A = [[list(x) for x in row] for row in A]
    m, n = len(A), len(A[0])
    vals = []
    for t in range(min(m, n)):
        best = None
        for i in range(t, m):
            for j in range(t, n):
                v = pval(A[i][j])
                if best is None or v < best[0]: best = (v, i, j)
        if best[0] >= N: vals += [N] * (min(m, n) - t); break
        v, i, j = best
        A[t], A[i] = A[i], A[t]
        for row in A: row[t], row[j] = row[j], row[t]
        piv = A[t][t]; u = pinv_unit(shift_down(piv, v), p)
        for i2 in range(m):
            if i2 != t and pval(A[i2][t]) < N:
                f = pmul(shift_down(A[i2][t], v), u, p); f = [(-x) % p for x in f]
                A[i2] = [padd(A[i2][k], pmul(f, A[t][k], p), p) for k in range(n)]
        for j2 in range(n):
            if j2 != t and pval(A[t][j2]) < N:
                f = pmul(shift_down(A[t][j2], v), u, p); f = [(-x) % p for x in f]
                for i2 in range(m): A[i2][j2] = padd(A[i2][j2], pmul(f, A[i2][t], p), p)
        vals.append(v)
    return vals

# ---- linear algebra over F_p at T = 0 ----
def rank_mod(M, p):
    M = [r[:] for r in M]; rk = 0; rows = len(M); cols = len(M[0]) if M else 0
    for c in range(cols):
        piv = next((i for i in range(rk, rows) if M[i][c] % p), None)
        if piv is None: continue
        M[rk], M[piv] = M[piv], M[rk]; iv = pow(M[rk][c], p - 2, p)
        M[rk] = [x * iv % p for x in M[rk]]
        for i in range(rows):
            if i != rk and M[i][c] % p:
                f = M[i][c]; M[i] = [(x - f * y) % p for x, y in zip(M[i], M[rk])]
        rk += 1
    return rk
def det_mod(M, p):
    n = len(M)
    if n == 1: return M[0][0] % p
    return sum(((-1) ** j) * M[0][j] * det_mod([r[:j] + r[j + 1:] for r in M[1:]], p) for j in range(n)) % p
def adj_mod(M, p):
    n = len(M)
    if n == 1: return [[1]]
    return [[((-1) ** (i + j)) * det_mod([r[:i] + r[i + 1:] for k, r in enumerate(M) if k != j], p) % p for j in range(n)] for i in range(n)]
def kernel_basis(M, p):  # right kernel of matrix M (rows) over F_p
    rows = len(M); cols = len(M[0])
    A = [r[:] for r in M]; pivcols = []; rk = 0
    for c in range(cols):
        piv = next((i for i in range(rk, rows) if A[i][c] % p), None)
        if piv is None: continue
        A[rk], A[piv] = A[piv], A[rk]; iv = pow(A[rk][c], p - 2, p); A[rk] = [x * iv % p for x in A[rk]]
        for i in range(rows):
            if i != rk and A[i][c] % p:
                f = A[i][c]; A[i] = [(x - f * y) % p for x, y in zip(A[i], A[rk])]
        pivcols.append(c); rk += 1
    free = [c for c in range(cols) if c not in pivcols]; basis = []
    for fc in free:
        v = [0] * cols; v[fc] = 1
        for i, pc in enumerate(pivcols): v[pc] = (-A[i][fc]) % p
        basis.append(v)
    return basis

def rand_series(p, deg, zero_const=False):
    a = [random.randrange(p) for _ in range(deg + 1)] + [0] * (N - deg - 1)
    if zero_const: a[0] = 0
    return a

def solve_w(H, l, k, p, r):
    """find w in R^r with H(T) w = T^(k-1) l (mod T^N), by brute linear algebra on coefficients up to T^(N-?)."""
    D = N - 4  # compare coefficients below D
    # unknown w coefficients w_i[d], d < D
    nun = r * D; eqs = []; rhs = []
    for i in range(r):
        for d in range(D):
            row = [0] * nun
            for j in range(r):
                for e in range(d + 1):
                    row[j * D + e] = (row[j * D + e] + H[i][j][d - e]) % p
            eqs.append(row); rhs.append(l[i][d - (k - 1)] if d >= k - 1 else 0)
    # Gaussian elimination
    A = [e + [b] for e, b in zip(eqs, rhs)]; rk = 0; piv = []
    for c in range(nun):
        pr = next((i for i in range(rk, len(A)) if A[i][c] % p), None)
        if pr is None: continue
        A[rk], A[pr] = A[pr], A[rk]; iv = pow(A[rk][c], p - 2, p); A[rk] = [x * iv % p for x in A[rk]]
        for i in range(len(A)):
            if i != rk and A[i][c] % p:
                f = A[i][c]; A[i] = [(x - f * y) % p for x, y in zip(A[i], A[rk])]
        piv.append(c); rk += 1
    if any(all(x % p == 0 for x in row[:-1]) and row[-1] % p for row in A): return None
    w = [0] * nun
    for i, c in enumerate(piv): w[c] = A[i][-1]
    return [w[j * D] for j in range(r)]  # w(0)

def trial(p, r, mode):
    H = [[None] * r for _ in range(r)]
    for i in range(r):
        for j in range(i, r):
            H[i][j] = H[j][i] = rand_series(p, 3)
    H0 = [[H[i][j][0] for j in range(r)] for i in range(r)]
    if mode == 'degenerate' and r >= 2:  # force rank H(0) = r-1 or less
        v = [random.randrange(p) for _ in range(r)]; v[random.randrange(r)] = 1
        # make H(0) v = 0 by adjusting: choose H0 = B^T D B with kernel
        B = [[random.randrange(p) for _ in range(r)] for _ in range(r - 1)]
        Dg = [random.randrange(p) for _ in range(r - 1)]
        H0n = [[sum(B[k][i] * Dg[k] * B[k][j] for k in range(r - 1)) % p for j in range(r)] for i in range(r)]
        for i in range(r):
            for j in range(r): H[i][j] = [H0n[i][j]] + H[i][j][1:]
        H0 = H0n
    l = [rand_series(p, 3) for _ in range(r)]
    if all(x[0] == 0 for x in l): l[0][0] = 1
    if mode == 'fine_in_rad' and r >= 2:  # force ker l(0) to meet rad H(0) when possible
        kb = kernel_basis(H0, p)
        if kb:
            w = kb[0]
            # choose l(0) orthogonal (dot) to w
            lb = kernel_basis([w], p)
            if lb:
                l0 = lb[0]
                for i in range(r): l[i][0] = l0[i]
    l0 = [x[0] for x in l]
    if all(x == 0 for x in l0): return None
    TH = [[[0] + H[i][j][:-1] for j in range(r)] for i in range(r)]
    vM = smith_vals(TH, p)
    if max(vM) >= N // 2: return None  # det H(T) too degenerate for truncation
    lenM = sum(vM); blocksM = [v for v in vM if v > 0]
    X0rel = [TH[i] + [l[i]] for i in range(r)]
    v0 = smith_vals(X0rel, p)
    len0 = sum(v0); blocks0 = [v for v in v0 if v > 0]
    k = lenM - len0
    AS28 = all(v == 1 for v in blocksM) and len(blocksM) == r
    AS58 = all(v == 1 for v in blocks0) and len(blocks0) == r - 1
    AS59 = (k == 1)
    detH = det_mod(H0, p); adjH = adj_mod(H0, p)
    q = sum(l0[i] * adjH[i][j] * l0[j] for i in range(r) for j in range(r)) % p
    rad = kernel_basis(H0, p)
    # rad ∩ ker l0 = 0 ?
    if rad:
        Lrad = [[sum(l0[i] * v[i] for i in range(r)) % p for v in rad]]
        inter_dim = len(rad) - rank_mod(Lrad, p)
    else:
        inter_dim = 0
    res = dict(k=k, AS28=AS28, AS58=AS58, AS59=AS59, det=detH, q=q, inter=inter_dim, blocksM=blocksM, blocks0=blocks0)
    # P5 Rubin relation
    w0 = solve_w(H, l, k, p, r) if k >= 1 else None
    res['w0'] = w0
    if w0 is not None:
        Hw = [sum(H0[i][j] * w0[j] for j in range(r)) % p for i in range(r)]
        cexp = 1 if k == 1 else 0
        res['P5'] = (Hw == [(cexp * x) % p for x in l0]) and any(w0)
        res['u_in_kerl'] = sum(l0[i] * w0[i] for i in range(r)) % p == 0
    return res

def main():
    random.seed(20261203)
    fails = {f'P{i}': 0 for i in range(1, 8)}; counts = {f'P{i}': 0 for i in range(1, 8)}
    stats = {}
    for p in (2, 3, 5):
        for r in (1, 2, 3):
            for mode in ('generic', 'degenerate', 'fine_in_rad'):
                for _ in range(120 if r < 3 else 60):
                    R = trial(p, r, mode)
                    if R is None: continue
                    key = (p, r); s = stats.setdefault(key, dict(n=0, AS28=0, AS58=0, AS59=0, caseB=0, AS58not28=0, AS59not28=0))
                    s['n'] += 1; s['AS28'] += R['AS28']; s['AS58'] += R['AS58']; s['AS59'] += R['AS59']
                    s['AS58not28'] += R['AS58'] and not R['AS28']; s['AS59not28'] += R['AS59'] and not R['AS28']
                    def chk(name, ok):
                        counts[name] += 1
                        if not ok:
                            fails[name] += 1
                            if fails[name] <= 3: print('FAIL', name, p, r, mode, R)
                    chk('P1', R['AS28'] == (R['det'] != 0))
                    chk('P2', R['AS58'] == (R['inter'] == 0))
                    chk('P3', R['AS28'] == (R['AS58'] and R['AS59']))
                    if r == 2: chk('P4', (not R['AS58']) == (R['q'] == 0 and R['det'] == 0))
                    if 'P5' in R: chk('P5', R['P5'])
                    if r == 2 and R['AS58'] and 'u_in_kerl' in R:
                        chk('P6', (R['q'] == 0) == R['u_in_kerl'] and ((not R['u_in_kerl']) or (R['AS58'] == R['AS59'])))
                        s['caseB'] += R['u_in_kerl']
                    if R['q'] != 0: chk('P7', R['AS58'])
                    if r == 2 and not (R['q'] != 0 or R['det'] != 0): pass
    for k in sorted(counts): print(f'{k}: {counts[k]} checks, {fails[k]} failures')
    for key, s in sorted(stats.items()): print('p=%d r=%d' % key, s)
main()
