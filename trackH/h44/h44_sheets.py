# H-44: second-order relation at a weight-(2,2) SK point, finite model of a slice.
# Sheets k: x(tau) = lam_k(tau) * u_k(tau) (x) u_k(tau)  (symmetric rank-1, Veronese; H44-6)
#           t(tau)  = Q(x(tau)) = <H, x> + <W, x>        (first-order relation t in I_tot; H44-7)
# Checks (predictions recorded in log/H.md H440 before running):
#  (1) alternating W vanishes on the Veronese cone: <W, u(x)u> = 0.
#  (2) v(t) = c_k (contact order = v(lam)) iff H(u0,u0) != 0; isotropic u0 gives v(t) > c_k.
#  (3) any frame (random lines, not eigenlines of H^{-1}W, not H-isotropic) satisfies the
#      relation t - <H,x> = 0 identically: the second-order relation does not constrain the frame.
#  (4) the scalars per sheet (c_k, m_k = v(t), leading coeff of t/lam = H(u0,u0)) are invariant under
#      g in GL(Sel) acting on (frame, H, W, Lambda) simultaneously, so they cannot locate Lambda.
import random, itertools
from fractions import Fraction as F
random.seed(44)
N = 8  # truncation order in tau
def mul(a, b):
    c = [F(0)]*N
    for i in range(N):
        if a[i] == 0: continue
        for j in range(N - i):
            c[i+j] += a[i]*b[j]
    return c
def val(a):
    for i, x in enumerate(a):
        if x != 0: return i
    return N
def rmat(s, sym=None):
    M = [[F(random.randint(-5, 5)) for _ in range(s)] for _ in range(s)]
    if sym == 'sym':
        M = [[M[i][j] + M[j][i] for j in range(s)] for i in range(s)]
    if sym == 'alt':
        M = [[M[i][j] - M[j][i] for j in range(s)] for i in range(s)]
    return M
def form(M, u, v):
    return sum(M[i][j]*u[i]*v[j] for i in range(len(u)) for j in range(len(v)))
def series_form(M, U, V):
    s = len(U); out = [F(0)]*N
    for i in range(s):
        for j in range(s):
            if M[i][j] == 0: continue
            p = mul(U[i], V[j])
            out = [out[k] + M[i][j]*p[k] for k in range(N)]
    return out
bad = 0; n = 0; n_iso = 0; n_aniso = 0
for s in (2, 3, 4):
    for trial in range(60):
        H = rmat(s, 'sym'); W = rmat(s, 'alt')
        nsheets = random.randint(1, 4)
        for k in range(nsheets):
            n += 1
            c = random.randint(1, 3)
            iso = (trial % 3 == 0) and s >= 2
            # leading vector u0: random, or H-isotropic if possible (search small integer vectors)
            if iso:
                cand = [v for v in itertools.product(range(-3, 4), repeat=s) if any(v) and form(H, v, v) == 0]
                if not cand: iso = False
                else: u0 = [F(x) for x in random.choice(cand)]
            if not iso:
                while True:
                    u0 = [F(random.randint(-3, 3)) for _ in range(s)]
                    if any(u0) and form(H, u0, u0) != 0: break
            U = [[u0[i]] + [F(random.randint(-2, 2)) for _ in range(N-1)] for i in range(s)]
            lam = [F(0)]*c + [F(random.choice([1, 2, 3, -1]))] + [F(random.randint(-2, 2)) for _ in range(N-c-1)]
            X = [[mul(lam, mul(U[i], U[j])) for j in range(s)] for i in range(s)]
            # (1) W vanishes on Veronese
            wx = [sum(W[i][j]*X[i][j][kk] for i in range(s) for j in range(s)) for kk in range(N)]
            if any(wx): bad += 1; print("W nonzero", s, k)
            # relation: t := <H,x> + <W,x>
            t = [sum((H[i][j] + W[i][j])*X[i][j][kk] for i in range(s) for j in range(s)) for kk in range(N)]
            ck = min(val(X[i][j]) for i in range(s) for j in range(s))
            mk = val(t)
            if ck != c: bad += 1; print("contact mismatch", ck, c)
            if iso:
                n_iso += 1
                if not mk > ck: bad += 1; print("iso but m=c", s)
            else:
                n_aniso += 1
                if mk != ck: bad += 1; print("aniso but m!=c", s)
                lead = t[mk] / lam[c]
                if lead != form(H, u0, u0): bad += 1; print("lead mismatch")
            # (3) frame line generic: check u0 is not an eigenvector of H^{-1}W (i.e. W u0 not parallel to H u0)
            # (only recorded, not required)
            # (4) invariance under g: replace u -> g u, H -> g^{-T} H g^{-1}, W likewise
            g = rmat(s)
            det = None
            # use simple invertible g: identity + strictly upper random
            g = [[F(1) if i == j else (F(random.randint(-2, 2)) if j > i else F(0)) for j in range(s)] for i in range(s)]
            # inverse of unipotent upper triangular by back-substitution
            gi = [[F(0)]*s for _ in range(s)]
            for col in range(s):
                e = [F(1) if r == col else F(0) for r in range(s)]
                x = [F(0)]*s
                for r in reversed(range(s)):
                    x[r] = e[r] - sum(g[r][q]*x[q] for q in range(r+1, s))
                for r in range(s): gi[r][col] = x[r]
            Hg = [[sum(gi[a][i]*H[a][b]*gi[b][j] for a in range(s) for b in range(s)) for j in range(s)] for i in range(s)]
            u0g = [sum(g[i][j]*u0[j] for j in range(s)) for i in range(s)]
            if form(Hg, u0g, u0g) != form(H, u0, u0): bad += 1; print("not invariant")
print("sheets:", n, "anisotropic:", n_aniso, "isotropic:", n_iso, "mismatches:", bad)
# symmetric vs alternating count of the cotangent bound
for s in range(1, 6):
    print("s =", s, " BB bound 1+s^2 =", 1 + s*s, " Veronese/symmetric bound 1+s(s+1)/2 =", 1 + s*(s+1)//2)
