# I-38: model-level checks of the invariance groups G_L and fixed spaces (exact rational arithmetic).
# S = Q^s stands in for Sel⊗Q_p (identities are polynomial, valid over any field of char 0).
import random, itertools
import sympy as sp
random.seed(38)
s = 4
def rmat(n, m, lo=-5, hi=5): return sp.Matrix(n, m, lambda i, j: random.randint(lo, hi))
def rsl(n):
    while True:
        g = rmat(n, n)
        d = g.det()
        if d != 0:
            # scale first column so det = 1
            g[:, 0] = g[:, 0] / d
            return g
x, y = sp.symbols('x y')
B = rmat(s, s); H = B + B.T                  # symmetric (cyclotomic height)
C = rmat(s, s); W = C - C.T                  # alternating (weight-direction height, A-21)
lam = rmat(1, s)                             # lambda = log∘loc_p (functional)
assert H.det() != 0 and W.det() != 0
def L1(A): return sp.factor((A.T*H*A).det())
def L2(A): return sp.expand((A.T*(x*H+y*W)*A).det())
# Agboola–Castella Conj 1.1 type: log(y_p)^2 * det h(x_i,x_j) on ker(loc) * t^-2
K = sp.Matrix.hstack(*lam.nullspace())       # basis of ker lambda (s x (s-1))
def AC(A):
    # write the lattice basis A in the adapted basis (K | y0), y0 with lam(y0)=1
    y0 = sp.zeros(s, 1)
    j = [i for i in range(s) if lam[0, i] != 0][0]; y0[j] = sp.Rational(1, lam[0, j])
    M = sp.Matrix.hstack(K, y0)
    coords = M.inv()*A                       # columns: coordinates of lattice vectors
    # Z-basis change: value = (det of h on K-part)*(lam(y))^2 / det(coords)^-2 normalisation
    # = [det(K^T H K) * lam(y0)^2] * det(coords)^2  (factorisation through the top exterior power)
    return sp.nsimplify((K.T*H*K).det() * (lam*y0)[0]**2 * coords.det()**2)
A = rmat(s, s)
while A.det() == 0: A = rmat(s, s)
res = []
for trial in range(20):
    g = rsl(s)
    res.append((L1(g*A) == L1(A), sp.expand(L2(g*A) - L2(A)) == 0, AC(g*A) == AC(A)))
print("SL invariance on the lattice (L1, L2, AC) over 20 random g:", all(all(r) for r in res))
g2 = sp.eye(s); g2[0, 0] = 2
print("det g = 2: L1 ratio", sp.simplify(L1(g2*A)/L1(A)), " AC ratio", sp.simplify(AC(g2*A)/AC(A)))
# Lie algebras of stabilisers: X with X^T F + F X = 0 for bilinear forms F, F X? for functionals lam X = 0
def stab(forms, funcs=(), ops=()):
    syms = sp.symbols('a0:%d' % (s*s)); X = sp.Matrix(s, s, syms)
    eqs = []
    for F in forms: eqs += list(X.T*F + F*X)
    for l in funcs: eqs += list(l*X)
    for O in ops: eqs += list(X*O - O*X)
    sol = sp.linsolve(eqs, syms)
    (gen,) = sol
    free = sorted(set().union(*[e.free_symbols for e in gen]), key=str)
    basis = []
    for f in free:
        v = [e.subs({ff: (1 if ff == f else 0) for ff in free}) for e in gen]
        basis.append(sp.Matrix(s, s, v))
    return basis
def fixed_vectors(basis):
    if not basis: return s
    return s - sp.Matrix.vstack(*basis).rank()
def report(name, basis):
    print(f"{name}: dim Lie(Stab) = {len(basis)}, dim fixed vectors = {fixed_vectors(basis)}")
report("Stab(H) = O(H)", stab([H]))
bHW = stab([H, W]); report("Stab(H,W)", bHW)
T = H.inv()*W
ev = T.eigenvects()
print("  eigenvalues of T=H^-1 W:", [sp.nsimplify(e[0]) for e in ev])
# every eigenline of T is invariant under Stab(H,W) (check over the splitting field numerically)
Tn = sp.matrix2numpy(T.evalf(30), dtype=complex)
import numpy as np
w, V = np.linalg.eig(Tn)
ok = True
for X in bHW:
    Xn = sp.matrix2numpy(X.evalf(30), dtype=complex)
    for k in range(s):
        v = V[:, k]; Xv = Xn @ v
        ok &= np.linalg.matrix_rank(np.column_stack([v, Xv]), tol=1e-8) == 1
print("  eigenlines of T invariant under Lie(Stab(H,W)):", ok)
bHl = stab([H], funcs=[lam]); report("Stab(H, lambda)", bHl)
u = H.inv()*lam.T
print("  u = H^-1 lambda^T fixed by Lie(Stab(H,lambda)):", all((X*u).is_zero_matrix for X in bHl))
report("Stab(lambda)", stab([], funcs=[lam]))
report("Stab(H,W,lambda)", stab([H, W], funcs=[lam]))
# function-field model: Frobenius-type operator F with eigenvalue 1 of multiplicity 2 (Jordan block)
P = rmat(s, s)
while P.det() == 0: P = rmat(s, s)
J = sp.Matrix([[1, 1, 0, 0], [0, 1, 0, 0], [0, 0, 3, 0], [0, 0, 0, -2]])
F = P*J*P.inv()
bF = stab([], ops=[F]); report("Centraliser(F) (Jordan block at 1)", bF)
G1 = ((F - sp.eye(s))**2).nullspace(); E1 = (F - sp.eye(s)).nullspace()
def inv_sub(basis, Vs):
    M = sp.Matrix.hstack(*Vs); r = M.rank()
    return all(sp.Matrix.hstack(M, X*M).rank() == r for X in basis)
print("  generalised eigenspace ker(F-1)^2 invariant:", inv_sub(bF, G1), " ker(F-1) invariant:", inv_sub(bF, E1))
J2 = sp.diag(1, 1, 3, -2); F2 = P*J2*P.inv(); bF2 = stab([], ops=[F2])
report("Centraliser(F) (semisimple at 1)", bF2)
v = (F2 - sp.eye(s)).nullspace()[0]
print("  a single line inside ker(F-1) invariant (semisimple case):", inv_sub(bF2, [v]))
