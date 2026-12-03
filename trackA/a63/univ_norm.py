"""A-63: the universal-norm line in the height model (H, ell).

Model (F-52 N1, I-24): E(Q)(x)Q_p = K^r, ell = log_omega (linear form),
height for splitting kappa: H_kappa = H - kappa*ell*ell^T (H symmetric).
Rubin's formula: universal norm u satisfies H_kappa u in K*ell (all kappa).

Claims checked
 (a) u* := adj(H_kappa) ell does not depend on kappa
 (b) ell(u*) = Reg_0 := ell^T adj(H) ell   (kappa-independent)
 (c) h_kappa(u*,u*) = det(H_kappa) * Reg_0  for every kappa
 (d) AS-32 [(det H, Reg_0) != (0,0)] => {u : H_kappa u in K ell} = K u*  (a line, u* != 0)
     for every kappa (checked over all kappa in the field)
 (e) AS-32 and Reg_0 != 0: H_kappa = (H on ker ell) (+) <u*> orthogonally, and
     det H_kappa = 0 <=> h_kappa(u*,u*) = 0
 (f) AS-32 and Reg_0 = 0: u* in ker ell and det H_kappa = det H != 0 for all kappa
Part 1: symbolic (sympy) for generic r = 2,3,4.  Part 2: exhaustive over GF(3), GF(5).
"""
import itertools, sys
import sympy as sp

def symbolic(r):
    hs = {}
    H = sp.zeros(r, r)
    for i in range(r):
        for j in range(i, r):
            s = sp.Symbol(f"h{i}{j}")
            H[i, j] = H[j, i] = s
    l = sp.Matrix([sp.Symbol(f"l{i}") for i in range(r)])
    k = sp.Symbol("k")
    Hk = H - k * l * l.T
    u0 = H.adjugate() * l
    uk = Hk.adjugate() * l
    a = all(sp.expand(x) == 0 for x in (uk - u0))
    reg0 = sp.expand((l.T * u0)[0])
    b = sp.expand((l.T * uk)[0] - reg0) == 0
    c = sp.expand((uk.T * Hk * uk)[0] - Hk.det() * reg0) == 0
    dd = sp.expand(Hk.det() - (H.det() - k * reg0)) == 0
    hu = sp.expand(Hk * uk - (H.det() - k * reg0) * l)  # H_k u* = det(H_k) ell
    e = all(x == 0 for x in hu)
    return a, b, c, dd, e

# ---------- finite fields ----------
def det(M, p):
    n = len(M)
    if n == 1:
        return M[0][0] % p
    s = 0
    for j in range(n):
        minor = [row[:j] + row[j+1:] for row in M[1:]]
        s += (-1) ** j * M[0][j] * det(minor, p)
    return s % p

def adj(M, p):
    n = len(M)
    if n == 1:
        return [[1]]
    A = [[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            minor = [row[:j] + row[j+1:] for k_, row in enumerate(M) if k_ != i]
            A[j][i] = ((-1) ** (i + j) * det(minor, p)) % p
    return A

def mv(M, v, p):
    return [sum(M[i][j] * v[j] for j in range(len(v))) % p for i in range(len(M))]

def dot(a, b, p):
    return sum(x * y for x, y in zip(a, b)) % p

def rank(M, p):
    M = [row[:] for row in M]
    rk = 0
    rows, cols = len(M), len(M[0]) if M else 0
    for c in range(cols):
        piv = next((i for i in range(rk, rows) if M[i][c] % p), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = pow(M[rk][c], p - 2, p)
        M[rk] = [x * inv % p for x in M[rk]]
        for i in range(rows):
            if i != rk and M[i][c] % p:
                f = M[i][c]
                M[i] = [(x - f * y) % p for x, y in zip(M[i], M[rk])]
        rk += 1
    return rk

def exhaustive(p, r):
    idx = [(i, j) for i in range(r) for j in range(i, r)]
    vecs = [v for v in itertools.product(range(p), repeat=r) if any(v)]
    stats = dict(cases=0, as32=0, reg0nz=0, reg0z_as32=0, bad=0)
    for vals in itertools.product(range(p), repeat=len(idx)):
        H = [[0]*r for _ in range(r)]
        for (i, j), x in zip(idx, vals):
            H[i][j] = H[j][i] = x
        dH = det(H, p)
        for l in vecs:
            stats["cases"] += 1
            u0 = mv(adj(H, p), list(l), p)
            reg0 = dot(l, u0, p)
            as32 = (dH, reg0) != (0, 0)
            stats["as32"] += as32
            for k in range(p):
                Hk = [[(H[i][j] - k * l[i] * l[j]) % p for j in range(r)] for i in range(r)]
                dk = det(Hk, p)
                uk = mv(adj(Hk, p), list(l), p)
                ok = uk == u0                                   # (a)
                ok &= dot(l, uk, p) == reg0                     # (b)
                ok &= dot(uk, mv(Hk, uk, p), p) == dk * reg0 % p  # (c)
                ok &= dk == (dH - k * reg0) % p
                if as32:
                    # (d) solution space of H_k u in K ell = kernel of [H_k | ell] projected
                    # {u : H_k u = t ell}: dim = (r+1) - rank([H_k | -ell]) ; must be 1 and contain u*
                    aug = [Hk[i] + [(-l[i]) % p] for i in range(r)]
                    dim = (r + 1) - rank(aug, p)
                    # the map (u,t)->u is injective on solutions iff ell not in... t determined by u
                    ok &= dim == 1 and any(u0)
                    ok &= mv(Hk, u0, p) == [dk * x % p for x in l]   # H_k u* = det(H_k) ell
                    if reg0:
                        # (e) orthogonal splitting: rank H_k = rank(H_k|ker ell) + [h_k(u*,u*) != 0]
                        hu = dot(u0, mv(Hk, u0, p), p)
                        ok &= (dk == 0) == (hu == 0)
                    else:
                        ok &= dot(l, u0, p) == 0 and dk == dH and dH != 0   # (f)
                if not ok:
                    stats["bad"] += 1
                    if stats["bad"] < 5:
                        print("BAD", p, r, H, l, k)
            stats["reg0nz"] += (as32 and reg0 != 0)
            stats["reg0z_as32"] += (as32 and reg0 == 0)
    return stats

if __name__ == "__main__":
    for r in (2, 3, 4):
        print("symbolic r=%d (a,b,c,det-linear,H_k u*=det ell):" % r, symbolic(r))
    total_bad = 0
    for p, r in ((3, 2), (5, 2), (7, 2), (3, 3), (5, 3)):
        s = exhaustive(p, r)
        total_bad += s["bad"]
        print(f"GF({p}) r={r}:", s)
    print("TOTAL BAD:", total_bad)
