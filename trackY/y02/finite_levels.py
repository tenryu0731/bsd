"""Y-02: finite levels X/omega_n X of Lambda-modules vs Jordan type at T=0.

Lambda = Z_p[[T]], omega_n = (1+T)^{p^n} - 1.  For a monic f in Z[T] coprime-ish,
M_f(n) := Lambda/(f, omega_n) = Z_p[T]/(omega_n) / f.  We represent Z_p[T]/(omega_n)
as Z_p^{p^n} (basis 1..T^{p^n-1}) and the submodule f*(Z_p[T]/omega_n) by the matrix
of multiplication by f.  Computations are exact over Z/p^PREC with PREC large enough
(all elementary divisors checked < p^PREC).

Tests:
 (A) Q_p-rank of the T=0 part of M(n) equals the number of Jordan blocks at T=0;
     the finite part has order p^{sum (e_i - 1) n} (plus contributions of other factors).
 (B) Prediction Y2-P3: ideals (T(T-p^k), omega_n) and (T^2, omega_n) coincide iff n <= k.
 (C) Maschke at finite level: on M(n) (x) Q_p, gamma has finite order p^n, hence semisimple;
     check the gamma-1 action on the T-part of the Q_p-quotient is zero (no block survives).
"""
import itertools, sys

p = int(sys.argv[1]) if len(sys.argv) > 1 else 3
NMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 3
PREC = 60
MOD = p ** PREC

def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r

def ppow(a, e):
    r = [1]
    for _ in range(e):
        r = pmul(r, a)
    return r

def omega(n):
    w = ppow([1, 1], p ** n)
    w[0] -= 1
    return w  # monic of degree p^n

def reduce_mod(a, m):  # m monic
    a = a[:]
    d = len(m) - 1
    for i in range(len(a) - 1, d - 1, -1):
        c = a[i]
        if c:
            for j in range(d + 1):
                a[i - d + j] -= c * m[j]
    return (a + [0] * d)[:d]

def mult_matrix(f, n):
    w = omega(n)
    d = len(w) - 1
    cols = []
    for i in range(d):
        basis = [0] * i + [1]
        cols.append([x % MOD for x in reduce_mod(pmul(f, basis), w)])
    return cols, d  # list of column vectors (generators of the submodule)

def vp(x):
    if x % MOD == 0:
        return PREC
    v = 0
    while x % p == 0:
        x //= p; v += 1
    return v

def hermite_span(vectors, d):
    """Row-echelon basis over Z/p^PREC (local ring) of the span; returns list of (pivot, vec)."""
    rows = [v[:] for v in vectors if any(x % MOD for x in v)]
    basis = []
    col = 0
    # process by choosing at each step the entry of minimal valuation in remaining columns
    while rows:
        best = None
        for ri, r in enumerate(rows):
            for c in range(d):
                if r[c] % MOD:
                    v = vp(r[c])
                    if best is None or v < best[0]:
                        best = (v, ri, c)
        if best is None:
            break
        v, ri, c = best
        piv = rows.pop(ri)
        # normalize so that piv[c] = p^v
        u = (piv[c] // p ** v) % MOD
        uinv = pow(u, -1, MOD)
        piv = [(x * uinv) % MOD for x in piv]
        newrows = []
        for r in rows:
            if r[c] % MOD:
                q = (r[c] // p ** v)  # exact since v minimal
                r = [(x - q * y) % MOD for x, y in zip(r, piv)]
            if any(x % MOD for x in r):
                newrows.append(r)
        rows = newrows
        basis.append((c, v, piv))
    return basis

def elementary_divisors(vectors, d):
    b = hermite_span(vectors, d)
    vals = sorted(v for (_, v, _) in b)
    free = d - len(b)
    return free, vals  # coker = Z_p^free + sum Z/p^v

def contains(span_vecs, w, d):
    """Is w in the Z_p-span of span_vecs (mod p^PREC, with PREC margin)?"""
    a = elementary_divisors(span_vecs, d)
    b = elementary_divisors(span_vecs + [w], d)
    return a == b

def same_ideal(f, g, n):
    A, d = mult_matrix(f, n)
    B, _ = mult_matrix(g, n)
    return all(contains(A, w, d) for w in B) and all(contains(B, w, d) for w in A)

def T_pow(e):
    return [0] * e + [1]

def module_data(factors, n):
    """Direct sum of Lambda/(f) for f in factors; returns (Q_p-rank, finite-part exponents)."""
    free, vals = 0, []
    for f in factors:
        A, d = mult_matrix(f, n)
        fr, vs = elementary_divisors(A, d)
        free += fr
        vals += [v for v in vs if v > 0]
    return free, sorted(vals)

out = []
out.append(f"p={p} NMAX={NMAX} PREC={PREC}")
# (A) Jordan types at T=0: partitions with total multiplicity <= 4
types = [(1,), (2,), (1, 1), (3,), (2, 1), (1, 1, 1), (4,), (3, 1), (2, 2), (2, 1, 1), (1, 1, 1, 1)]
okA = 0; badA = 0
for ty in types:
    for n in range(0, NMAX + 1):
        fr, vals = module_data([T_pow(e) for e in ty], n)
        pred_free = len(ty)
        pred_ord = sum((e - 1) * n for e in ty)
        if fr == pred_free and sum(vals) == pred_ord and max(vals + [0]) < PREC - 5:
            okA += 1
        else:
            badA += 1
            out.append(f"(A) MISMATCH type={ty} n={n} free={fr} vals={vals} pred=({pred_free},{pred_ord})")
out.append(f"(A) Q_p-rank = #blocks, finite order = p^(sum(e-1)n): ok={okA} bad={badA}")
# show the finite-part structure for a few types (Gamma_n-structure is finer than the order)
for ty in [(2,), (1, 1), (3,), (2, 2), (3, 1)]:
    row = []
    for n in range(0, NMAX + 1):
        fr, vals = module_data([T_pow(e) for e in ty], n)
        row.append(f"n={n}:free={fr},tors={vals}")
    out.append(f"   type {ty}: " + "; ".join(row))
# (B) perturbation T(T - p^k) vs T^2
resB = []
for k in range(0, NMAX + 2):
    f = pmul([0, 1], [-(p ** k), 1])
    for n in range(0, NMAX + 1):
        same = same_ideal(f, T_pow(2), n)
        pred = (n <= k)
        resB.append((k, n, same, pred))
badB = [r for r in resB if r[2] != r[3]]
out.append(f"(B) (T(T-p^k),omega_n) == (T^2,omega_n) iff n<=k : checked {len(resB)} pairs, mismatches {len(badB)}")
for r in badB:
    out.append(f"   mismatch k={r[0]} n={r[1]} same={r[2]} pred={r[3]}")
# orders: semisimple Lambda/T + Lambda/(T-p) vs Lambda/T^2 (sum of finite parts only)
for n in range(0, NMAX + 1):
    a = module_data([T_pow(1), [-p, 1]], n)
    b = module_data([T_pow(2)], n)
    out.append(f"   n={n}: Lambda/T+Lambda/(T-p): {a}   Lambda/T^2: {b}")
# (C) Maschke: on (Lambda/(T^e, omega_n)) (x) Q_p, T acts as 0 (dimension 1, gamma = 1)
# check: T * 1 lies in p-power-torsion + ... i.e. T maps the free quotient to torsion.
okC = 0
for e in range(1, 5):
    for n in range(0, NMAX + 1):
        f = T_pow(e)
        A, d = mult_matrix(f, n)
        fr, vals = elementary_divisors(A, d)
        # Q_p quotient has dim fr=1 spanned by image of 1; T*1 must vanish in it: p^N * T in ideal for some N
        Tv = (T_pow(1) + [0] * d)[:d]
        big = [(x * p ** 40) % MOD for x in Tv]
        if fr == 1 and contains(A, big, d):
            okC += 1
        else:
            out.append(f"(C) fail e={e} n={n}")
out.append(f"(C) finite level Q_p: gamma acts trivially on the T-part (block length invisible): ok={okC}")
print("\n".join(out))
