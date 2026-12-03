"""I-39 check (log I350). Predictions recorded in log/I.md I350 before running.

Part 1 (lemma (i), finite version): over a field F with |F|>=3, every elementary
transvection is a commutator [diag_i(a), e_ij(b/(a-1))], and every g in GL_n(F)
is (product of elementary transvections) * diag(1,..,1,det g).  Hence any group
homomorphism GL_n(F) -> commutative group factors through det.
Checked exactly over Q (sympy Rational) and over F_3.

Part 2 (lemma closure+top degree): model of S = Sel (x) Q_p with s = r = 3,
O1_p (Lambda-bar = Z_p^3 = H^1_f(T)), p = 5, precision p^N.  Lambda = Z-span of
the columns of B (p-adic unit determinant).  Move Lambda by g in SL_3(Z_p).
Invariants that should NOT change (predicted): exact volume det(B^T H B),
Z_p-elementary divisors of the Gram, Kurihara-type Pluecker vector
delta_n = det(L_n B) for all 3-subsets n of auxiliary functionals, its minimum
valuation (Fitting type).  Invariant that SHOULD change (T12 type, needs the
individual points): multiset of H(P,P) over small primitive Z-combinations P.
Also r < s (s = 4, r = 3): Pluecker vector is invariant exactly under g that
preserve the subspace and have det 1 on it.
"""
import itertools, random
import sympy as sp

random.seed(39)

# ---------- Part 1 ----------
def E(n, i, j, b, F=None):
    M = sp.eye(n); M[i, j] = b; return M
def D(n, i, a):
    M = sp.eye(n); M[i, i] = a; return M
def comm(x, y, inv=lambda M: M.inv()):
    return x * y * inv(x) * inv(y)

n = 4
ok = True
for i in range(n):
    for j in range(n):
        if i == j: continue
        for a in [sp.Rational(2), sp.Rational(-3, 7)]:
            for b in [sp.Rational(1), sp.Rational(5, 3)]:
                lhs = E(n, i, j, b)
                rhs = comm(D(n, i, a), E(n, i, j, b / (a - 1)))
                ok &= (lhs == rhs)
print("P1a transvection = commutator over Q (all i!=j):", ok)

# over F_3 with a = 2 (a-1 = 1)
def modp(M, q): return M.applyfunc(lambda x: x % q)
def invmod(M, q): return M.inv_mod(q)
ok3 = True
q = 3
for i in range(3):
    for j in range(3):
        if i == j: continue
        for b in [1, 2]:
            lhs = modp(E(3, i, j, b), q)
            x = D(3, i, 2); y = E(3, i, j, b)  # b/(a-1) = b
            rhs = modp(x * y * invmod(x, q) * invmod(y, q), q)
            ok3 &= (lhs == rhs)
print("P1b transvection = commutator over F_3:", ok3)

def decompose(g):
    """Return list of elementary matrices Es and diagonal d with g = E1*...*Ek*diag(1,..,1,det)."""
    n = g.shape[0]; M = g.copy(); ops = []
    # column-free Gaussian elimination using only row additions: reduce to diag(1,..,1,det)
    for c in range(n - 1):
        if M[c, c] == 0:
            r = next(r for r in range(c + 1, n) if M[r, c] != 0)
            ops.append(E(n, c, r, 1)); M = E(n, c, r, 1) * M
        # make pivot 1 using a nonzero entry below or the last row
        if M[c, c] != 1:
            r = next((r for r in range(c + 1, n) if M[r, c] != 0), None)
            if r is None:
                ops.append(E(n, n - 1, c, 1)); M = E(n, n - 1, c, 1) * M; r = n - 1
            t = (1 - M[c, c]) / M[r, c]
            ops.append(E(n, c, r, t)); M = E(n, c, r, t) * M
        for r in range(n):
            if r != c and M[r, c] != 0:
                t = -M[r, c]; ops.append(E(n, r, c, t)); M = E(n, r, c, t) * M
    # now M is upper part done except last column; clear last column
    for r in range(n - 1):
        if M[r, n - 1] != 0:
            t = -M[r, n - 1] / M[n - 1, n - 1]; ops.append(E(n, r, n - 1, t)); M = E(n, r, n - 1, t) * M
    return ops, M

okdec = True
for trial in range(20):
    while True:
        g = sp.Matrix(4, 4, lambda i, j: sp.Rational(random.randint(-6, 6), random.randint(1, 4)))
        if g.det() != 0: break
    ops, Dm = decompose(g)
    prod = sp.eye(4)
    for o in ops: prod = prod * o.inv()
    rec = prod * Dm
    okdec &= (rec == g) and Dm == sp.diag(1, 1, 1, g.det())
print("P1c g = (transvections) * diag(1,1,1,det g) for 20 random g in GL_4(Q):", okdec)

# ---------- Part 2 ----------
p, N = 5, 12
P = p ** N
def rmat(r, c): return sp.Matrix(r, c, lambda i, j: random.randrange(P))
def v(x):
    x %= P
    if x == 0: return N
    k = 0
    while x % p == 0: x //= p; k += 1
    return k
def unit_mat(n, detone=False):
    while True:
        M = rmat(n, n)
        d = M.det() % P
        if d % p:
            if detone:
                M[:, 0] = (M[:, 0] * pow(int(d), -1, P)).applyfunc(lambda x: x % P)
                assert M.det() % P == 1
            return M
def elem_div(G):
    n = G.shape[0]; ds = [0]
    for k in range(1, n + 1):
        ds.append(min(v(G.extract(list(I), list(J)).det()) for I in itertools.combinations(range(n), k) for J in itertools.combinations(range(n), k)))
    return [ds[k] - ds[k - 1] for k in range(1, n + 1)]

s = r = 3
A = rmat(s, s); H = (A + A.T).applyfunc(lambda x: x % P)
H = H * p  # a height with some p-divisibility (Sch-like non-degenerate generic)
Lrows = rmat(6, s)  # auxiliary local functionals loc_l (Galois side)
B = unit_mat(s)
def invariants(B):
    G = (B.T * H * B).applyfunc(lambda x: x % P)
    vol = G.det() % P
    ed = elem_div(G)
    pl = tuple(int((Lrows.extract(list(nn), list(range(s))) * B).det() % P) for nn in itertools.combinations(range(6), r))
    fit = min(v(x) for x in pl)
    pts = sorted(int((sp.Matrix(cc).T * G * sp.Matrix(cc))[0] % P) for cc in itertools.product([-1, 0, 1], repeat=r) if any(cc))
    return dict(vol=vol, ed=ed, pl=pl, fit=fit, pts=tuple(pts))
I0 = invariants(B)
same = {k: 0 for k in I0}
TR = 10
for t in range(TR):
    g = unit_mat(s, detone=True)
    I1 = invariants((g * B).applyfunc(lambda x: x % P))
    for k in I0: same[k] += (I0[k] == I1[k])
print("P2 (s=r=3, g in SL_3(Z_p), %d trials) unchanged counts:" % TR, same)
print("   predicted: vol, ed, pl, fit unchanged %d/%d; pts (T12 type) changed in all" % (TR, TR))

# r < s: s = 4, r = 3, Lambda spans a 3-dim subspace U
s2 = 4
L2 = rmat(7, s2)
B2 = sp.Matrix.vstack(unit_mat(3), sp.zeros(1, 3))  # U = first three coordinates
def pl2(Bm):
    return tuple(int((L2.extract(list(nn), list(range(s2))) * Bm).det() % P) for nn in itertools.combinations(range(7), 3))
base = pl2(B2)
res = {"preserve U, det_U=1": 0, "preserve U, det_U=2": 0, "move U, det=1": 0}
for t in range(TR):
    h = unit_mat(3, detone=True)
    g = sp.eye(4); g[:3, :3] = h; g[3, :3] = rmat(1, 3); g[:3, 3] = sp.zeros(3, 1); g[3, 3] = 1
    # g preserves U? U = span(e1,e2,e3); g e_j = h e_j + (row) e4 -> moves U unless row = 0
    gU = sp.eye(4); gU[:3, :3] = h
    res["preserve U, det_U=1"] += (pl2((gU * B2).applyfunc(lambda x: x % P)) == base)
    gU2 = gU.copy(); gU2[:, 0] = gU2[:, 0] * 2
    res["preserve U, det_U=2"] += (pl2((gU2 * B2).applyfunc(lambda x: x % P)) == base)
    res["move U, det=1"] += (pl2((g * B2).applyfunc(lambda x: x % P)) == base)
print("P3 (s=4, r=3) Pluecker vector unchanged counts over %d:" % TR, res)
print("   predicted: %d, 0, 0 (fixed exactly by {g: gU=U, det g|U = 1})" % TR)
