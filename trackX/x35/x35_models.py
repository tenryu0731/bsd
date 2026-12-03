"""X-35 models (exact rational arithmetic).

M1  Lie algebra g = w x| gl2, w = V (x) Q^r (V = std of gl2, w abelian, w acts trivially on V).
    Chevalley-Eilenberg cohomology H^n(g, V) and H^n(g, Q); cup with the cyclotomic class
    tr in H^1(g, Q) (log chi = log det).  Prediction: H^n(g,V) has dim r for n in {1,2,4,5}
    and 0 otherwise; H^1(g,Q) = 1; cup tr : H^1(g,V) -> H^2(g,V) is an isomorphism
    (universal for all E of rank r, so it cannot see p-adic heights).
M2  Induced witnesses without a central lift (lemma K'): Q = (Z/5)^2, gamma acts on Q by
    phi = multiplication by 2 (outer, phi^k != id for k != 0 mod 4).  X = Q[Q] (x) M with
    gamma = P_phi (x) gamma_M, M = Q[T]/T^2 versus (Q[T]/T)^2.  For every rational
    isotypic idempotent e_L the characteristic polynomial of gamma on e_L X agrees, while
    the Jordan type of gamma - 1 on the trivial part differs ((2) versus (1,1)).
"""
from fractions import Fraction
from itertools import combinations, product
import sympy as sp

# ---------- exact linear algebra over Q ----------
def rank(rows):
    M = [list(map(Fraction, r)) for r in rows if any(r)]
    rk, ncol = 0, (len(M[0]) if M else 0)
    for c in range(ncol):
        piv = next((i for i in range(rk, len(M)) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        pv = M[rk][c]
        M[rk] = [x / pv for x in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[rk])]
        rk += 1
    return rk

def nullspace(rows, ncol):
    if not rows:
        return [[1 if j == i else 0 for j in range(ncol)] for i in range(ncol)]
    A = sp.Matrix(rows)
    return [list(v) for v in A.nullspace()]

# ---------- the Lie algebra ----------
def lie_algebra(r):
    # basis: gl2: E11,E12,E21,E22 (0..3); w: v_{k,i} = e_k (x) f_i  (4 + 2i + k)
    n = 4 + 2 * r
    gl = [sp.Matrix([[1, 0], [0, 0]]), sp.Matrix([[0, 1], [0, 0]]),
          sp.Matrix([[0, 0], [1, 0]]), sp.Matrix([[0, 0], [0, 1]])]
    def gl_coords(m):
        return [m[0, 0], m[0, 1], m[1, 0], m[1, 1]]
    br = {}
    for a in range(n):
        for b in range(n):
            out = [0] * n
            if a < 4 and b < 4:
                for j, c in enumerate(gl_coords(gl[a] * gl[b] - gl[b] * gl[a])):
                    out[j] = c
            elif a < 4 <= b:
                i, k = divmod(b - 4, 2)
                vec = gl[a] * sp.Matrix([1 if k == 0 else 0, 1 if k == 1 else 0])
                out[4 + 2 * i] = vec[0]; out[4 + 2 * i + 1] = vec[1]
            elif b < 4 <= a:
                i, k = divmod(a - 4, 2)
                vec = gl[b] * sp.Matrix([1 if k == 0 else 0, 1 if k == 1 else 0])
                out[4 + 2 * i] = -vec[0]; out[4 + 2 * i + 1] = -vec[1]
            br[a, b] = out
    # action on coefficient module
    def act_V(a):
        return gl[a] if a < 4 else sp.zeros(2, 2)
    def act_Q(a):
        return sp.zeros(1, 1)
    tr = [1, 0, 0, 1] + [0] * (2 * r)
    return n, br, act_V, act_Q, tr

def ce_differential(n, br, act, dimM, deg):
    """matrix of d: C^deg -> C^{deg+1}, C^k = Hom(wedge^k g, M); columns indexed by (subset, m)."""
    src = list(combinations(range(n), deg))
    tgt = list(combinations(range(n), deg + 1))
    sidx = {s: i for i, s in enumerate(src)}
    def basis_expand(vec_list):
        return vec_list
    rows = []
    for t in tgt:
        for mo in range(dimM):
            row = [Fraction(0)] * (len(src) * dimM)
            # (df)(x0..xk) = sum_i (-1)^i x_i f(..^i..) + sum_{i<j} (-1)^{i+j} f([xi,xj], ..^i..^j..)
            for i, xi in enumerate(t):
                rest = t[:i] + t[i + 1:]
                A = act(xi)
                for mi in range(dimM):
                    c = A[mo, mi]
                    if c:
                        row[sidx[rest] * dimM + mi] += (-1) ** i * c
            for i, j in combinations(range(len(t)), 2):
                b = br[t[i], t[j]]
                rest = [x for k, x in enumerate(t) if k not in (i, j)]
                for z, c in enumerate(b):
                    if not c or z in rest:
                        continue
                    lst = [z] + rest
                    perm_sign = 1
                    srt = sorted(lst)
                    # sign of sorting permutation
                    arr = lst[:]
                    for a_ in range(len(arr)):
                        for b_ in range(len(arr) - 1 - a_):
                            if arr[b_] > arr[b_ + 1]:
                                arr[b_], arr[b_ + 1] = arr[b_ + 1], arr[b_]
                                perm_sign = -perm_sign
                    row[sidx[tuple(srt)] * dimM + mo] += (-1) ** (i + j) * c * perm_sign
            rows.append(row)
    return rows  # rows: target coordinates, cols: source coordinates

def cup_tr(n, tr, dimM, deg):
    """matrix of f -> tr cup f : C^deg -> C^{deg+1} (alternating)."""
    src = list(combinations(range(n), deg))
    tgt = list(combinations(range(n), deg + 1))
    sidx = {s: i for i, s in enumerate(src)}
    rows = []
    for t in tgt:
        for mo in range(dimM):
            row = [Fraction(0)] * (len(src) * dimM)
            for i, xi in enumerate(t):
                if tr[xi]:
                    rest = t[:i] + t[i + 1:]
                    row[sidx[rest] * dimM + mo] += (-1) ** i * tr[xi]
            rows.append(row)
    return rows

def transpose(rows, ncol):
    return [[rows[i][j] for i in range(len(rows))] for j in range(ncol)]

def matvec(rows, v):
    return [sum(a * b for a, b in zip(r, v)) for r in rows]

def cohomology(n, br, act, dimM, maxdeg):
    from math import comb
    dims, ranks = {}, {}
    D = {k: ce_differential(n, br, act, dimM, k) for k in range(0, maxdeg + 1)}
    for k in range(0, maxdeg + 1):
        ranks[k] = rank(D[k]) if D[k] else 0
    for k in range(0, maxdeg + 1):
        ck = comb(n, k) * dimM
        dims[k] = ck - ranks[k] - (ranks[k - 1] if k >= 1 else 0)
    return dims, D

def check_square(D):
    bad = 0
    for k in range(len(D) - 1):
        A, B = D[k + 1], D[k]
        if not A or not B:
            continue
        ncol = len(B[0])
        for j in range(ncol):
            col = [B[i][j] for i in range(len(B))]
            if any(matvec(A, col)):
                bad += 1
    return bad

def induced_rank(D, C, k):
    """rank of cup-tr : H^k -> H^{k+1}: dim(C Z^k + B^{k+1}) - dim B^{k+1}."""
    ncol = len(D[k][0])
    Z = nullspace(D[k], ncol)
    imgs = [matvec(C, z) for z in Z]
    if k >= 1:
        Bk1 = transpose(D[k], ncol)  # columns of d_k are coboundaries in C^{k+1}
    else:
        Bk1 = transpose(D[k], ncol)
    rB = rank(Bk1)
    return rank(Bk1 + imgs) - rB

out = []
fails = 0
for r in (1, 2):
    n, br, actV, actQ, tr = lie_algebra(r)
    # Jacobi sanity (d^2 = 0)
    maxdeg = n if r == 1 else 6
    dV, DV = cohomology(n, br, actV, 2, maxdeg)
    dQ, DQ = cohomology(n, br, actQ, 1, 2)
    sq = check_square([DV[k] for k in range(0, 3)])
    pred = {k: (r if k in (1, 2, 4, 5) else 0) for k in range(0, maxdeg + 1)}
    # top degrees for r=2 beyond 6 are not computed (cost); prediction checked up to 6
    okV = all(dV[k] == pred[k] for k in dV if k < maxdeg)
    okQ = dQ[1] == 1 and dQ[0] == 1
    C1 = cup_tr(n, tr, 2, 1)
    C2 = cup_tr(n, tr, 2, 2)
    rk12 = induced_rank(DV, C1, 1)
    rk23 = induced_rank(DV, C2, 2)
    out.append(f"M1 r={r}: dim g={n}; H^k(g,V) for k<{maxdeg}: {[dV[k] for k in range(maxdeg)]} "
               f"(pred {[pred[k] for k in range(maxdeg)]}) ok={okV}; H^0,H^1(g,Q)=({dQ[0]},{dQ[1]}) ok={okQ}; "
               f"d^2 failures={sq}; rank(cup tr: H^1->H^2)={rk12} (pred {r}); rank(H^2->H^3)={rk23} (pred 0)")
    fails += (not okV) + (not okQ) + (sq != 0) + (rk12 != r) + (rk23 != 0)

# ---------- M2: induced witnesses with an outer automorphism ----------
p = 5
Qel = list(product(range(p), repeat=2))
idx = {q: i for i, q in enumerate(Qel)}
N = len(Qel)
Pphi = sp.zeros(N, N)
for q in Qel:
    Pphi[idx[((2 * q[0]) % p, (2 * q[1]) % p)], idx[q]] = 1
# rational isotypic idempotents of Q[(Z/5)^2]: trivial, and one per line L in the dual
zeta = sp.exp(2 * sp.pi * sp.I / p)
def e_trivial():
    return sp.ones(N, N) / N
def e_line(a):
    # e_L = sum over nonzero multiples c*a of the primitive idempotent of character c*a  (rational)
    M = sp.zeros(N, N)
    for c in range(1, p):
        ch = ((c * a[0]) % p, (c * a[1]) % p)
        for q in Qel:
            for s in Qel:
                # projector onto character ch in the regular rep: (1/N) sum_g ch(g)^{-1} g
                d = ((q[0] - s[0]) % p, (q[1] - s[1]) % p)
                M[idx[q], idx[s]] += sp.Rational(1, N) * zeta ** (-(ch[0] * d[0] + ch[1] * d[1]))
    return M.applyfunc(lambda x: sp.nsimplify(sp.simplify(x)))
lines = [(0, 1)] + [(1, b) for b in range(p)]
idems = [("trivial", e_trivial())] + [(f"line{a}", e_line(a)) for a in lines]
tot = sum((e for _, e in idems), sp.zeros(N, N))
okid = tot == sp.eye(N)
GM = {"Q[T]/T^2": sp.Matrix([[1, 1], [0, 1]]), "(Q[T]/T)^2": sp.eye(2)}
x = sp.symbols('x')
res = {}
for name, g in GM.items():
    gam = sp.kronecker_product(Pphi, g)
    res[name] = {}
    for lab, e in idems:
        E2 = sp.kronecker_product(e, sp.eye(2))
        # basis of e X
        cols = E2.columnspace()
        B = sp.Matrix.hstack(*cols)
        # gamma restricted: solve B * Y = gam * B
        Y = (B.T * B).inv() * B.T * gam * B
        cp = sp.factor(Y.charpoly(x).as_expr())
        jt = None
        if lab == "trivial":
            Nm = Y - sp.eye(Y.shape[0])
            jt = (Y.shape[0], Nm.rank())
        res[name][lab] = (cp, jt)
cp_equal = all(sp.expand(res["Q[T]/T^2"][lab][0] - res["(Q[T]/T)^2"][lab][0]) == 0 for lab, _ in idems)
jt1 = res["Q[T]/T^2"]["trivial"][1]; jt2 = res["(Q[T]/T)^2"]["trivial"][1]
no_central = all((Pphi ** k) != sp.eye(N) for k in (1, 2, 3))
out.append(f"M2: idempotents sum to 1: {okid}; phi^k != id for k=1,2,3 (no element of the coset acts centrally): {no_central}")
for lab, _ in idems:
    out.append(f"   {lab}: charpoly T^2-type {res['Q[T]/T^2'][lab][0]} | split {res['(Q[T]/T)^2'][lab][0]}")
out.append(f"M2: all isotypic charpolys equal: {cp_equal}; trivial part (dim, rank(gamma-1)): T^2-type {jt1}, split {jt2} (pred (2,1) vs (2,0))")
fails += (not okid) + (not no_central) + (not cp_equal) + (jt1 != (2, 1)) + (jt2 != (2, 0))
out.append(f"TOTAL failures: {fails}")
print("\n".join(out))
