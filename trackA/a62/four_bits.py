"""A-62: implication table of the four p-adic bits AS-32, AS-33, AS-58, AS-59.

Model (localised at X = gamma - 1, p inverted; residue field F stands in for Q_p):
  M   = X_Sel, a finite-length module over the DVR: (V = F^n, N nilpotent = action of X).
  b   = residue of the Lambda-adic self-duality on M: symmetric, nondegenerate, b(Nx,y) = b(x,Ny).
  c   = generator of C = image of H^1_{/f,Iw}(Q_p,T) in M (Poitou-Tate), so M_0 = X_0 = M/<c>.
  S   = Sel(Q,V) = (M/XM)^dual = ker N (via b);   h = b|_{ker N}  (first Bockstein = p-adic height);
  lam = loc_p on S:  lam(a) = b(a, c)              (c notin Im N  <=>  lam != 0,  A-61 (e)).
Bits:
  AS-28 (Sch^Sel)  N = 0                                   AS-58 (Sch_0)  Im N  in  F[N] c
  AS-59            N c = 0                                 AS-13 (on W)   h|_W nondegenerate
  AS-32 (on W)     rank [l | X] = dim W  (Leopoldt_G),  AS-33 (on W)  (1, kappa l) notin rowspace [l | X]
  with  l = lam|_W  and  X = h|_W + kappa l l^T  for a random kappa (G-coordinates, X-17 / A-36).
World O1_p (AS-14): W = S.   World t >= 1: W a proper subspace of S with lam|_W != 0.
Supersingular: kappa_alpha in GF(p^2) \\ GF(p), X and l rational (A-40).
Predictions: log/A.md A650.
"""
import itertools, random, sys
random.seed(62)

# ---------- generic linear algebra over GF(p) ----------
def rank_mod(rows, p):
    rows = [list(r) for r in rows if any(x % p for x in r)]; rk = 0
    if not rows: return 0
    ncols = len(rows[0])
    for col in range(ncols):
        piv = next((i for i in range(rk, len(rows)) if rows[i][col] % p), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][col], p - 2, p)
        rows[rk] = [(v * inv) % p for v in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][col] % p:
                f = rows[i][col]; rows[i] = [(a - f * b) % p for a, b in zip(rows[i], rows[rk])]
        rk += 1
        if rk == len(rows): break
    return rk

def nullspace(A, p, n):
    """basis of {x in F^n : A x = 0}"""
    rows = [list(r) for r in A]; piv_cols = []; rk = 0
    for col in range(n):
        piv = next((i for i in range(rk, len(rows)) if rows[i][col] % p), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][col], p - 2, p)
        rows[rk] = [(v * inv) % p for v in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][col] % p:
                f = rows[i][col]; rows[i] = [(a - f * b) % p for a, b in zip(rows[i], rows[rk])]
        piv_cols.append(col); rk += 1
    free = [j for j in range(n) if j not in piv_cols]; basis = []
    for fj in free:
        x = [0]*n; x[fj] = 1
        for i, pc in enumerate(piv_cols): x[pc] = (-rows[i][fj]) % p
        basis.append(x)
    return basis

def partitions(n, mx=None):
    if mx is None: mx = n
    if n == 0: yield []; return
    for k in range(min(n, mx), 0, -1):
        for rest in partitions(n - k, k): yield [k] + rest

def jordan_N(part):
    n = sum(part); N = [[0]*n for _ in range(n)]; pos = 0
    for b in part:
        for i in range(b - 1): N[pos+i+1][pos+i] = 1
        pos += b
    return N

def matvec(A, v, p): return [sum(A[i][j]*v[j] for j in range(len(v))) % p for i in range(len(A))]
def bil(B, x, y, p): return sum(x[i]*B[i][j]*y[j] for i in range(len(x)) for j in range(len(y))) % p

def form_space(N, p, n):
    """basis of {B symmetric : B N symmetric}  (b(Nx,y) = b(x,Ny))"""
    idx = [(i, j) for i in range(n) for j in range(i, n)]
    def Bof(vec):
        B = [[0]*n for _ in range(n)]
        for (i, j), v in zip(idx, vec): B[i][j] = B[j][i] = v
        return B
    eqs = []
    for a in range(n):
        for b in range(a+1, n):
            row = []
            for k in range(len(idx)):
                e = [0]*len(idx); e[k] = 1; B = Bof(e)
                BN = [[sum(B[i][m]*N[m][j] for m in range(n)) for j in range(n)] for i in range(n)]
                row.append((BN[a][b] - BN[b][a]) % p)
            eqs.append(row)
    sol = nullspace(eqs, p, len(idx)) if eqs else [[1 if k == t else 0 for k in range(len(idx))] for t in range(len(idx))]
    return [Bof(s) for s in sol]

# ---------- the four bits ----------
def bits_on(Wb, B, c, p, kappa):
    """(AS-32, AS-33, AS-13, Hrank, check) on subspace W with basis Wb (list of vectors)."""
    r = len(Wb)
    H = [[bil(B, Wb[i], Wb[j], p) for j in range(r)] for i in range(r)]
    l = [bil(B, Wb[i], c, p) for i in range(r)]
    rkH = rank_mod(H, p)
    rkLH = rank_mod([[l[i]] + H[i] for i in range(r)], p)
    as32_h = (rkLH == r); as33_h = (rkLH == rkH); as13 = (rkH == r)
    # G-coordinates: X = H + kappa l l^T, rows (l_i, X_i), unit-root vector u = (1, kappa l)
    X = [[(H[i][j] + kappa*l[i]*l[j]) % p for j in range(r)] for i in range(r)]
    L = [[l[i]] + X[i] for i in range(r)]; u = [1] + [(kappa*x) % p for x in l]
    rkL = rank_mod(L, p)
    as32_g = (rkL == r); as33_g = (rank_mod(L + [u], p) == rkL + 1)
    ok = (as32_g == as32_h) and (as33_g == as33_h) and (as13 == (as32_h and as33_h))
    return as32_h, as33_h, as13, rkH, ok, H, l

def module_bits(N, c, p, n):
    Nc = matvec(N, c, p)
    as59 = not any(Nc)
    orbit = []; v = list(c)
    for _ in range(n):
        orbit.append(v); v = matvec(N, v, p)
    imN = [[N[i][j] for i in range(n)] for j in range(n)]  # columns of N
    d_orb = rank_mod(orbit, p)
    as58 = (rank_mod(orbit + imN, p) == d_orb)
    as28 = not any(any(row) for row in N)
    return as58, as59, as28

def instances(p, nmax, cap):
    for n in range(1, nmax+1):
        for part in partitions(n):
            N = jordan_N(part); fs = form_space(N, p, n); d = len(fs)
            K = nullspace(N, p, n)
            imN = [[N[i][j] for i in range(n)] for j in range(n)]
            total = p**d * p**n
            if total <= cap:
                coeffs = itertools.product(range(p), repeat=d); cs = None
            else:
                coeffs = (tuple(random.randrange(p) for _ in range(d)) for _ in range(cap // p**n + 1)); cs = None
            for co in coeffs:
                B = [[sum(co[k]*fs[k][i][j] for k in range(d)) % p for j in range(n)] for i in range(n)]
                if rank_mod(B, p) < n: continue
                for c in itertools.product(range(p), repeat=n):
                    c = list(c)
                    if rank_mod(imN + [c], p) == rank_mod(imN, p): continue  # lam = 0 excluded (r >= 1)
                    yield part, N, B, K, c

def subspaces(K, p):
    s = len(K); seen = set()
    for k in range(1, s):
        for coefs in itertools.product(range(p), repeat=k*s):
            M = [coefs[i*s:(i+1)*s] for i in range(k)]
            if rank_mod(M, p) < k: continue
            Wb = [[sum(M[i][a]*K[a][j] for a in range(s)) % p for j in range(len(K[0]))] for i in range(k)]
            # canonical key: RREF of M
            key = rref_key(M, p)
            if key in seen: continue
            seen.add(key); yield Wb

def rref_key(M, p):
    rows = [list(r) for r in M]; rk = 0; n = len(rows[0])
    for col in range(n):
        piv = next((i for i in range(rk, len(rows)) if rows[i][col] % p), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][col], p-2, p); rows[rk] = [(v*inv) % p for v in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][col] % p:
                f = rows[i][col]; rows[i] = [(a - f*b) % p for a, b in zip(rows[i], rows[rk])]
        rk += 1
    return tuple(tuple(r) for r in rows)

def run_ordinary(p, nmax, cap, wcap):
    out = []; viol = {k: 0 for k in ["T0", "T1", "T2", "T3", "T4", "T5", "T6"]}
    combos = {}; combos_t = {}; n_inst = 0; n_w = 0; minimal = None; t_examples = {}
    for part, N, B, K, c in instances(p, nmax, cap):
        n = len(N); n_inst += 1
        kappa = random.randrange(p)
        as58, as59, as28 = module_bits(N, c, p, n)
        a32, a33, a13, rkH, ok, H, l = bits_on(K, B, c, p, kappa)
        s = len(K)
        # T0: G-coordinate forms == H forms, and AS-13 <=> AS-32 and AS-33 (X-17 det_ne_zero_iff)
        if not ok: viol["T0"] += 1
        # T6: rad h = ker N cap Im N and AS-28 <=> h nondegenerate
        imN = [[N[i][j] for i in range(n)] for j in range(n)]
        dim_int = len(K) + rank_mod(imN, p) - rank_mod(K + imN, p)
        if (s - rkH) != dim_int or (as28 != a13): viol["T6"] += 1
        if as58 != a32: viol["T1"] += 1                       # AS-58 <=> AS-32   (O1_p world)
        if as59 and not a33: viol["T2"] += 1                  # AS-59 => AS-33
        if a32 and (as59 != a33): viol["T3"] += 1             # AS-32 => (AS-59 <=> AS-33)
        if a33 and not as59 and not (max(part) >= 3 and s >= 2): viol["T4"] += 1
        if (a32 and a33) != (as58 and as59) or (as58 and as59) != as28: viol["T5"] += 1
        key = (a32, a33, as58, as59); combos[key] = combos.get(key, 0) + 1
        if a33 and not as59 and (minimal is None or n < len(minimal[1])):
            minimal = (part, N, B, c, H, l)
        # world t >= 1 : proper subspaces W of S with lam|_W != 0
        if 2 <= s <= 3 and random.random() < wcap:   # subspace enumeration is p^(k*s); keep dim S <= 3
            for Wb in subspaces(K, p):
                lw = [bil(B, w, c, p) for w in Wb]
                if not any(lw): continue
                n_w += 1
                w32, w33, w13, _, okw, _, _ = bits_on(Wb, B, c, p, kappa)
                if not okw: viol["T0"] += 1
                k2 = (w32, w33, as58, as59); combos_t[k2] = combos_t.get(k2, 0) + 1
                if k2 not in t_examples: t_examples[k2] = (part, len(Wb), s)
    return n_inst, n_w, viol, combos, combos_t, minimal, t_examples

# ---------- supersingular: kappa in GF(9) \ GF(3) ----------
class F9:
    # a + b i, i^2 = -1  (mod 3)
    def __init__(s, a, b=0): s.a, s.b = a % 3, b % 3
    def __add__(s, o): return F9(s.a+o.a, s.b+o.b)
    def __sub__(s, o): return F9(s.a-o.a, s.b-o.b)
    def __mul__(s, o): return F9(s.a*o.a - s.b*o.b, s.a*o.b + s.b*o.a)
    def iszero(s): return s.a == 0 and s.b == 0
    def inv(s):
        nrm = (s.a*s.a + s.b*s.b) % 3; ni = pow(nrm, 1, 3)  # nrm in {1,2}, self-inverse mod 3
        return F9(s.a*ni, -s.b*ni)

def rank_f9(rows):
    rows = [list(r) for r in rows]; rk = 0
    if not rows: return 0
    for col in range(len(rows[0])):
        piv = next((i for i in range(rk, len(rows)) if not rows[i][col].iszero()), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = rows[rk][col].inv(); rows[rk] = [v*inv for v in rows[rk]]
        for i in range(len(rows)):
            if i != rk and not rows[i][col].iszero():
                f = rows[i][col]; rows[i] = [a - f*b for a, b in zip(rows[i], rows[rk])]
        rk += 1
    return rk

def run_supersingular(rmax):
    viol = {"S1": 0, "S2": 0, "S3": 0}; cnt = 0
    kappas = [F9(a, b) for a in range(3) for b in (1, 2)]
    for r in range(1, rmax+1):
        idx = [(i, j) for i in range(r) for j in range(i, r)]
        for xs in itertools.product(range(3), repeat=len(idx)):
            X = [[0]*r for _ in range(r)]
            for (i, j), v in zip(idx, xs): X[i][j] = X[j][i] = v
            for l in itertools.product(range(3), repeat=r):
                if not any(l): continue
                rkLX = rank_mod([[l[i]] + X[i] for i in range(r)], 3)
                radX_kerl = r - rank_mod([list(row) for row in X] + [list(l)], 3)  # dim(ker X cap ker l)
                for kp in kappas:
                    cnt += 1
                    L = [[F9(l[i])] + [F9(X[i][j]) for j in range(r)] for i in range(r)]   # rational rows (l_i, X_i)
                    u = [F9(1)] + [kp*F9(x) for x in l]
                    rkL = rank_f9(L)
                    if rank_f9(L + [u]) != rkL + 1: viol["S1"] += 1        # AS-33_alpha automatic
                    Ha = [[F9(X[i][j]) - kp*F9(l[i])*F9(l[j]) for j in range(r)] for i in range(r)]
                    if (rank_f9(Ha) == r) != (rkLX == r): viol["S2"] += 1  # det h_alpha != 0 <=> AS-32
                    # S3: rad(h_alpha) cap ker l  ==  rad X cap ker l   (AS-58 reading is kappa-free)
                    Hl = [row[:] for row in Ha] + [[F9(x) for x in l]]
                    if r - rank_f9(Hl) != radX_kerl: viol["S3"] += 1
    return cnt, viol

if __name__ == "__main__":
    sys.stdout.reconfigure(line_buffering=True)
    # wcap = probability of enumerating the subspaces W of S for an instance (t >= 1 world)
    for (p, nmax, cap, wcap) in [(3, 4, 400000, 0.05), (5, 3, 400000, 0.02), (3, 5, 300000, 0.01)]:
        n_inst, n_w, viol, combos, combos_t, minimal, tex = run_ordinary(p, nmax, cap, wcap)
        print(f"== ordinary GF({p}) n<={nmax}: instances {n_inst} (lam != 0), t>=1 subspaces {n_w}")
        print("   violations:", viol)
        print("   O1_p world combos (AS-32, AS-33, AS-58, AS-59): count")
        for k in sorted(combos, reverse=True): print("     ", tuple(int(x) for x in k), combos[k])
        print("   t>=1 world combos (AS-32_W, AS-33_W, AS-58, AS-59): count  [example: partition, dim W, dim S]")
        for k in sorted(combos_t, reverse=True): print("     ", tuple(int(x) for x in k), combos_t[k], tex[k])
        print("   missing t>=1 combos:", [k for k in itertools.product([1, 0], repeat=4) if tuple(bool(x) for x in k) not in combos_t])
        if minimal:
            part, N, B, c, H, l = minimal
            print("   minimal AS-33 & not AS-59 (needs not AS-32): partition", part, "B", B, "c", c, "H", H, "l", l)
    cnt, viol = run_supersingular(3)
    print(f"== supersingular GF(3) X, l rational, kappa in GF(9)\\GF(3), r<=3: {cnt} cases, violations {viol}")
