# A-75: what the two-variable leading form det(xH+yW) (and the Kato-side bordered form) sees of T = H^-1 W.
# H symmetric (cyclotomic p-adic height on Sel), W alternating (weight-direction height), l = log_p functional.
# T is H-skew (T^t H = -H T), i.e. T in so(Sel,H).  Exact arithmetic over Q (sympy); N3 uses mpmath (60 digits).
import random, itertools, sympy as sp, mpmath as mp
random.seed(75); mp.mp.dps = 60
x, y = sp.symbols('x y')

def rsym(s, b=5):
    while True:
        H = sp.zeros(s)
        for i in range(s):
            for j in range(i, s):
                H[i, j] = H[j, i] = random.randint(-b, b)
        if H.det() != 0: return H
def ralt(s, b=5):
    W = sp.zeros(s)
    for i in range(s):
        for j in range(i+1, s):
            v = random.randint(-b, b); W[i, j] = v; W[j, i] = -v
    return W
def krylov_dim(T, v):
    K = [v]
    for _ in range(T.shape[0]): K.append(T*K[-1])
    return sp.Matrix.hstack(*K).rank()
def jordan_type(T):
    s = T.shape[0]; rk = [s] + [(T**k).rank() for k in range(1, s+1)]
    # number of blocks of size >= k is rk[k-1]-rk[k]
    ge = [rk[k-1]-rk[k] for k in range(1, s+1)]
    parts = []
    for k in range(1, s+1):
        n_exact = ge[k-1] - (ge[k] if k < s else 0)
        parts += [k]*n_exact
    return tuple(sorted(parts, reverse=True))

# ---- N1: f = det H * prod (x + y lambda_i); odd y powers vanish; c_j = detH (-1)^j e_j(lambda^2)
ok = tot = 0
for s in range(2, 8):
    for _ in range(4):
        H = rsym(s); W = ralt(s); T = H.inv()*W
        f = sp.Poly(sp.expand((x*H + y*W).det(method='berkowitz')), x, y)
        odd0 = all(c == 0 for (a, b), c in f.terms() if b % 2)
        lam = sp.symbols('L')
        cp = sp.Poly((lam*sp.eye(s) - T).det(), lam)   # char poly of T, only even/odd parity powers
        # det(xI+yT) = sum_k e_k(T) x^{s-k} y^k ; e_k(T) = (-1)^k * coeff of lam^{s-k} in charpoly
        rhs = H.det()*sum(((-1)**k)*cp.coeff_monomial(lam**(s-k))*x**(s-k)*y**k for k in range(s+1))
        good = odd0 and sp.expand(f.as_expr() - rhs) == 0
        tot += 1; ok += good
print('N1 identity f = detH*det(x+yT), odd y-powers 0:', ok, '/', tot)

# ---- N2: Jordan type invisibility. Hyperbolic H = [[0,I],[I,0]] (s=2m) or with an extra 1 (s=2m+1).
def hyperbolic(s):
    m = s//2; H = sp.zeros(s)
    for i in range(m): H[i, m+i] = H[m+i, i] = 1
    if s % 2: H[s-1, s-1] = 1
    return H
def so_element(s, A, B, C, c=None, d=None):
    # T in so(H) for H hyperbolic: T = [[A,B,c],[C,-A^t,d],[-d^t,-c^t,0]] with B,C skew  (block form w.r.t. (m,m,1))
    m = s//2; T = sp.zeros(s)
    T[:m, :m] = A; T[:m, m:2*m] = B; T[m:2*m, :m] = C; T[m:2*m, m:2*m] = -A.T
    if s % 2:
        T[:m, s-1] = c; T[m:2*m, s-1] = d; T[s-1, :m] = -d.T; T[s-1, m:2*m] = -c.T
    return T
def rskew(m, b=3):
    return ralt(m, b)
def rstrict_upper(m, b=3, density=1.0):
    A = sp.zeros(m)
    for i in range(m):
        for j in range(i+1, m):
            if random.random() < density: A[i, j] = random.randint(-b, b)
    return A
rows = {}; bad = 0
for s in range(3, 9):
    H = hyperbolic(s); m = s//2
    for trial in range(120):
        dens = random.choice([0.2, 0.5, 1.0])
        A = rstrict_upper(m, density=dens)
        B = rskew(m) if random.random() < 0.5 else sp.zeros(m)
        C = sp.zeros(m)
        c = sp.Matrix([random.randint(-2, 2) if random.random() < dens else 0 for _ in range(m)]) if s % 2 else None
        d = sp.zeros(m, 1) if s % 2 else None
        # nilpotent: block upper triangular w.r.t. flag (first m, last coordinate, last m) with nilpotent diagonal blocks
        T = so_element(s, A, B, C, c, d)
        assert sp.expand(T.T*H + H*T) == sp.zeros(s)
        W = H*T; assert W.T == -W
        if (T**s) != sp.zeros(s): bad += 1; continue
        f = sp.expand((x*H + y*W).det(method='berkowitz'))
        assert f == sp.expand(x**s*H.det())
        l = sp.Matrix([random.randint(-9, 9) for _ in range(s)])
        dU = krylov_dim(T, H.inv()*l)
        jt = jordan_type(T)
        if dU == 0: print('  note: dim U = 0 draw (u* = 0 since l = 0):', s, list(l))
        rows.setdefault((s, jt), set()).add(dU)
print('N2 nilpotent T in so(H), all with the SAME leading form x^s detH (non-nilpotent draws skipped:', bad, ')')
allowed = lambda p: all(p.count(k) % 2 == 0 for k in set(p) if k % 2 == 0)
viol = 0
for (s, jt), ds in sorted(rows.items()):
    ok_part = allowed(jt); viol += (not ok_part)
    print('  s=%d Jordan %-18s dim U in %s  max block %d  even-parts-even-mult %s' % (s, jt, sorted(ds), max(jt), ok_part))
print('  Jordan types violating the so(n) rule:', viol)
# non-nilpotent: s=4, eigenvalues +-2 twice: semisimple vs Jordan blocks of size 2
H = hyperbolic(4); Z2 = sp.zeros(2)
for name, A in (('semisimple', sp.Matrix([[2, 0], [0, 2]])), ('block2', sp.Matrix([[2, 1], [0, 2]]))):
    T = so_element(4, A, Z2, Z2); W = H*T
    f = sp.factor((x*H + y*W).det())
    l = sp.Matrix([3, -1, 4, 1]); print('N2b', name, 'f =', f, ' Jordan', T.jordan_form()[1].tolist(), ' dim U =', krylov_dim(T, H.inv()*l))

# ---- N3: residues at the zero directions of f (branch lemma, Kato version) span the Krylov space U
def mpmat(M): return mp.matrix([[mp.mpf(int(M[i, j])) for j in range(M.shape[1])] for i in range(M.shape[0])])
def mp_rank(M, tol=mp.mpf(10)**-30):
    S = mp.svd_c(M, compute_uv=False)
    return sum(1 for v in S if abs(v) > tol*max(1, max(abs(t) for t in S)))
ok = tot = 0; ok2 = 0; ne = 0
for s in range(2, 9):
    for _ in range(5):
        H = rsym(s); W = ralt(s); l = sp.Matrix([random.randint(-9, 9) for _ in range(s)])
        T = H.inv()*W; dU = krylov_dim(T, H.inv()*l)
        Hm, Wm, lm = mpmat(H), mpmat(W), mp.matrix([int(v) for v in l])
        ev = mp.eig(mp.inverse(Hm)*Wm, left=False, right=False)
        vecs = []
        for lam in ev:
            M = -lam*Hm + Wm
            # adj(M) l for nearly singular M: use adj = det * inverse on a slightly perturbed point, rescaled
            eps = mp.mpf(10)**-25
            Mp = -(lam+eps)*Hm + Wm
            u = mp.inverse(Mp)*lm; nrm = mp.norm(u); u = u/nrm
            # check eigenvector: T u = lam u
            Tu = mp.inverse(Hm)*Wm*u
            ok2 += mp.norm(Tu - lam*u) < mp.mpf(10)**-15
            vecs.append(u); ne += 1
        R = mp.matrix(s, len(vecs))
        for j, v in enumerate(vecs):
            for i in range(s): R[i, j] = v[i]
        tot += 1; ok += (mp_rank(R, mp.mpf(10)**-12) == dU)
print('N3 residues of (xH+yW)^-1 l at zeros of f are eigenvectors:', ok2, '/', ne, '; span = Krylov U:', ok, '/', tot)

# ---- N4: g/f moments and Hankel rank vs dim U
def moments(H, W, l, K):
    Hi = H.inv(); T = Hi*W; return [(l.T*(T**k)*Hi*l)[0] for k in range(K)]
ok = tot = 0
for s in range(2, 7):
    for _ in range(4):
        H = rsym(s); W = ralt(s); l = sp.Matrix([random.randint(-9, 9) for _ in range(s)])
        f = (x*H + y*W).det(); g = (l.T*(x*H + y*W).adjugate()*l)[0]
        # g/f = sum_k (-y)^k x^{-k-1} m_k  -> compare series in t=y/x at x=1
        t = sp.symbols('t'); ser = sp.series(sp.simplify(g.subs({x: 1, y: t})/f.subs({x: 1, y: t})), t, 0, 2*s+1).removeO()
        m = moments(H, W, l, 2*s+1)
        good = all(sp.simplify(ser.coeff(t, k) - (-1)**k*m[k]) == 0 for k in range(2*s+1))
        good &= all(m[k] == 0 for k in range(1, 2*s+1, 2))
        # Hankel in the even moments: Gram matrix of Krylov basis under H is [(-1)^i m_{i+j}]
        Hk = sp.Matrix(s, s, lambda i, j: (-1)**i*m[i+j])
        dU = krylov_dim(H.inv()*W, H.inv()*l)
        tot += 1; ok += good and (Hk.rank() <= dU)
print('N4 g/f series = moments, odd moments 0, rank Gram <= dim U :', ok, '/', tot)
H = sp.Matrix([[0, 1], [1, 0]]); W = sp.Matrix([[0, 1], [-1, 0]]); l = sp.Matrix([1, 0])
g = sp.expand((l.T*(x*H + y*W).adjugate()*l)[0]); u = sp.expand((x*H + y*W).adjugate()*l)
print('N4b hyperbolic s=2: f =', sp.factor((x*H+y*W).det()), ' g =', g, ' u(x,y) =', list(u), ' dim U =', krylov_dim(H.inv()*W, H.inv()*l),
      ' Gram rank =', sp.Matrix(2, 2, lambda i, j: (-1)**i*moments(H, W, l, 4)[i+j]).rank())
