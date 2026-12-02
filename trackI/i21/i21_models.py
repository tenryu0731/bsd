"""I-21 stage 2: exact linear-algebra models for the alternating-form campaign.
All arithmetic is exact over Q (sympy), used as a stand-in for Q_p (field-only statements).
T1  lemma "pencil": words in H + c_i l l^T are symmetric.
T2  sharpness: 3 generic symmetric forms give a nonzero alternating word.
T3  lemma V: t == dim(R/(R cap P)) + dim(Pbar cap Pbar^perp) mod 2.
T4  rank-parity-violating worlds satisfying Howard Thm 4.2 / Cor 4.3 / Conj 4.4 (Selmer side).
T5  Milnor-Wall check: unipotent isometries of a quadratic space have even-size Jordan
    blocks with even multiplicity; a 1-dim F=1 piece (odd delta) is allowed.
T6  C(C) litmus: K3 with rho=19, T = U + <2>, Hodge alternating form has 1-dim radical.
"""
import random, itertools
import sympy as sp
random.seed(2112)

def rmat(n, m, lo=-3, hi=3):
    return sp.Matrix(n, m, lambda i, j: random.randint(lo, hi))

def rsym(n):
    while True:
        A = rmat(n, n); H = A + A.T
        if H.det() != 0: return H

def ralt(n, rank):
    # alternating form of given (even) rank
    while True:
        Q = rmat(n, n)
        if Q.det() != 0: break
    J = sp.zeros(n)
    for k in range(rank // 2):
        J[2*k, 2*k+1] = 1; J[2*k+1, 2*k] = -1
    return Q.T * J * Q

def dim(M):
    return 0 if M.shape[1] == 0 else M.rank()

def colspace(M):
    cs = M.columnspace()
    return sp.Matrix.hstack(*cs) if cs else sp.zeros(M.shape[0], 0)

def nullsp(M, n):
    ns = M.nullspace()
    return sp.Matrix.hstack(*ns) if ns else sp.zeros(n, 0)

def intersect(A, B, n):
    if A.shape[1] == 0 or B.shape[1] == 0: return sp.zeros(n, 0)
    K = nullsp(sp.Matrix.hstack(A, -B), A.shape[1] + B.shape[1])
    if K.shape[1] == 0: return sp.zeros(n, 0)
    return colspace(A * K[:A.shape[1], :])

out = []
# ---------- T1 ----------
viol = 0; tests = 0
for trial in range(20):
    n = random.randint(2, 5)
    H = rsym(n); l = rmat(n, 1)
    cs = [sp.Rational(random.randint(-5, 5), random.randint(1, 4)) for _ in range(4)]
    Hs = [H + c * l * l.T for c in cs]
    Hs = [X for X in Hs if X.det() != 0]
    for k in (3, 5):
        for word in itertools.product(range(len(Hs)), repeat=k):
            W = Hs[word[0]]
            for a, b in zip(word[1::2], word[2::2]):
                W = W * Hs[a].inv() * Hs[b]
            tests += 1
            if W != W.T: viol += 1
        if tests > 3000: break
out.append(f"T1 pencil words symmetric: tests={tests} violations={viol}")
# ---------- T2 ----------
nz = 0
for trial in range(30):
    n = random.randint(2, 4)
    H1, H2, H3 = rsym(n), rsym(n), rsym(n)
    A = H1 * H2.inv() * H3 - H3 * H2.inv() * H1
    if A != sp.zeros(n): nz += 1
out.append(f"T2 generic triples with nonzero alternating word: {nz}/30")
# ---------- T3 ----------
viol = 0; cnt = 0; hist = {}
for trial in range(400):
    n = random.randint(1, 7)
    rk = 2 * random.randint(0, n // 2)
    B = ralt(n, rk)
    R = nullsp(B, n)
    r = random.randint(0, n)
    # sometimes force P to contain part of R
    if R.shape[1] > 0 and random.random() < 0.5:
        k = random.randint(1, min(R.shape[1], max(r, 1)))
        P = sp.Matrix.hstack(R[:, :k], rmat(n, max(r - k, 0))) if r - k > 0 else R[:, :k]
    else:
        P = rmat(n, r) if r > 0 else sp.zeros(n, 0)
    P = colspace(P) if P.shape[1] else P
    r = dim(P); t = n - r
    RcapP = intersect(R, P, n)
    a = dim(R) - dim(RcapP)
    # Pbar cap Pbar^perp computed in S: {x in P + R : B(x, P) = 0} modulo R
    PR = colspace(sp.Matrix.hstack(P, R)) if (P.shape[1] + R.shape[1]) else sp.zeros(n, 0)
    if PR.shape[1]:
        M = (PR.T * B * P).T if P.shape[1] else sp.zeros(0, PR.shape[1])
        K = nullsp(M, PR.shape[1]) if M.shape[0] else sp.eye(PR.shape[1])
        X = colspace(PR * K) if K.shape[1] else sp.zeros(n, 0)
        b = dim(X) - dim(R)   # R is contained in X
    else:
        b = 0
    cnt += 1
    if (t - a - b) % 2: viol += 1
    hist[(t % 2, a, b)] = hist.get((t % 2, a, b), 0) + 1
out.append(f"T3 lemma V: trials={cnt} violations={viol}; (t mod 2, a, b) histogram (first 12): "
           + str(sorted(hist.items())[:12]))
# ---------- T4 ----------
def world(B, P, label):
    n = B.shape[0]; R = nullsp(B, n)
    r = dim(P); t = n - r
    BP = P.T * B * P
    radP = P.shape[1] - (BP.rank() if P.shape[1] else 0)
    return f"{label}: s+={n} e2=dim S2/S3={n-dim(R)} (even) e_inf=dim S3={dim(R)} r={r} t={t} rad(B|P)={radP}"
# eps = -1, s- = 0: S = S2 (h1 == 0), S3 = universal-norm line u0; Conj 4.4: dim S2 = 3, dim S3 = 1
B = sp.Matrix([[0, 1, 0], [-1, 0, 0], [0, 0, 0]])  # rad = e3 = u0
out.append(world(B, sp.Matrix([[0, 0], [1, 0], [0, 1]]), "T4a eps=-1, P contains u0"))
out.append(world(B, sp.Matrix([[1, 0], [0, 1], [0, 0]]), "T4b eps=-1, P transverse"))
out.append(world(sp.Matrix([[0, 1], [-1, 0]]), sp.Matrix([[1], [1]]), "T4c eps=+1, s+=2, r=1"))
out.append("T4 note: all worlds satisfy Thm 4.2 (kernel = S3), Cor 4.3(d) (e2 even), Conj 4.4, "
           "Selmer parity (s+ = ord mod 2); rank parity fails (t odd); AltSch fails.")
# ---------- T5 ----------
def jordan_blocks_eig1(F):
    n = F.shape[0]; N = F - sp.eye(n)
    ranks = [n] + [(N**k).rank() for k in range(1, n + 2)]
    # number of blocks of size >= k is ranks[k-1]-ranks[k]
    ge = [ranks[k-1] - ranks[k] for k in range(1, n + 2)]
    return {k: ge[k-1] - ge[k] for k in range(1, n + 1) if ge[k-1] - ge[k]}
viol = 0; seen = {}
for trial in range(600):
    n = random.randint(2, 8)
    Q = sp.Matrix(n, n, lambda i, j: 1 if i + j == n - 1 else 0)   # split form (antidiagonal)
    X = sp.zeros(n)
    dens = random.choice([0.15, 0.3, 0.6, 1.0])
    for i in range(n):
        for j in range(i + 1, n):
            ii, jj = n - 1 - j, n - 1 - i        # partner entry: X[i,j] = -X[ii,jj]
            if (ii, jj) < (i, j): continue
            if (ii, jj) == (i, j): continue        # forced zero on the anti-diagonal
            if random.random() < dens:
                v = random.randint(-2, 2); X[i, j] = v; X[ii, jj] = -v
    assert X.T * Q + Q * X == sp.zeros(n)
    F = sp.eye(n); P_ = sp.eye(n)
    for k in range(1, n):
        P_ = P_ * X / k; F = F + P_
    assert F.T * Q * F == Q
    jb = jordan_blocks_eig1(F)
    key = tuple(sorted(jb.items())); seen[key] = seen.get(key, 0) + 1
    if any(k % 2 == 0 and m % 2 == 1 for k, m in jb.items()): viol += 1
out.append(f"T5 Milnor-Wall (even blocks even multiplicity): nilpotent samples={sum(seen.values())} "
           f"violations={viol} types={sorted(seen)}")
out.append("T5 note: block type {1:1} (dim 1, F=1, delta=1 odd) is an isometry of <q>; "
           "form <x,(F-F^-1)y> vanishes on it -> no parity constraint (I3 example).")
# ---------- T6 ----------
mp = sp.Matrix([[0, 1, 0], [1, 0, 0], [0, 0, 2]])
x = sp.pi + sp.I   # generic period: rad is irrational => rho = 19 (x = 1+i*sqrt2 gives rho = 20)
w = sp.Matrix([x, -1 / x, 1])
ww = sp.simplify((w.T * mp * w)[0]); wwb = sp.simplify((w.T * mp * w.conjugate())[0])
L = mp * w                      # u . w = u^T mp w
Bm = sp.Matrix(3, 3, lambda i, j: sp.im(sp.expand(L[i] * sp.conjugate(L[j]))))
Bm = sp.simplify(Bm)
rad = Bm.nullspace()
out.append(f"T6 K3 rho=19: w.w={ww}, w.wbar={sp.nsimplify(wwb)}>0, B alternating={sp.simplify(Bm+Bm.T)==sp.zeros(3)}, "
           f"rank B={Bm.rank()}, dim rad={len(rad)}, rad vector={[sp.nsimplify(v) for v in rad[0]] if rad else None}")
print("\n".join(out))
