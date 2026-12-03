# X-42: exact form of GP3 (the net aW + bQ1 + cQ2 of alternating forms on V, dim V = s = 2m+1,
# spans V by its generic kernel lines) versus the ticket's decomposition (i):
#   "W radical 1 (A-21) ∧ AS-64 for Q1,Q2 (radical 1) ∧ no common isotropic subspace of dim ceil(s/2)".
# Exact arithmetic mod P.  Predictions recorded in log/X.md X490 before running.
import random
P = 1000003
def rref(M, n):
    M = [r[:] for r in M]; rk = 0; pivs = []
    for c in range(n):
        piv = next((i for i in range(rk, len(M)) if M[i][c] % P), None)
        if piv is None: continue
        M[rk], M[piv] = M[piv], M[rk]; inv = pow(M[rk][c], P-2, P)
        M[rk] = [x*inv % P for x in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][c]:
                f = M[i][c]; M[i] = [(a - f*b) % P for a, b in zip(M[i], M[rk])]
        pivs.append(c); rk += 1
    return M, rk, pivs
def rank(M): return rref(M, len(M[0]))[1] if M else 0
def kernel(M, n):
    R, rk, pivs = rref(M, n); free = [c for c in range(n) if c not in pivs]; out = []
    for f in free:
        v = [0]*n; v[f] = 1
        for i, c in enumerate(pivs): v[c] = (-R[i][f]) % P
        out.append(v)
    return out
def randalt(s, rk):
    X = [[random.randrange(P) for _ in range(s)] for _ in range(rk)]
    J = [[0]*rk for _ in range(rk)]
    for i in range(0, rk, 2): J[i][i+1] = 1; J[i+1][i] = P-1
    return [[sum(X[a][i]*J[a][b]*X[b][j] for a in range(rk) for b in range(rk)) % P for j in range(s)] for i in range(s)]
def comb(c, forms, s): return [[sum(ci*F[i][j] for ci, F in zip(c, forms)) % P for j in range(s)] for i in range(s)]
def span_U(forms, s):
    vecs = []
    for _ in range(4*s+8):
        k = kernel(comb([random.randrange(P) for _ in forms], forms, s), s)
        if len(k) == 1: vecs.append(k[0])
    return vecs, (rank(vecs) if vecs else 0)
def bordered_check(forms, s, vecs):
    # if U != V: take lambda ⊥ U, H = ker lambda; check net|_H singular on random members (det of 2m x 2m = 0)
    lam = kernel(vecs, s)
    if not lam: return "U=V"
    l = lam[0]; Hb = kernel([l], s)            # basis of H (s-1 vectors)
    sing = 0
    for _ in range(10):
        M = comb([random.randrange(P) for _ in forms], forms, s)
        G = [[sum(Hb[a][i]*M[i][j]*Hb[b][j] for i in range(s) for j in range(s)) % P for b in range(len(Hb))] for a in range(len(Hb))]
        sing += (rank(G) < len(Hb))
    return f"net|H singular {sing}/10"
def compression(s):
    # forms with W(e0,.), Q1(e0,.), Q2(e0,.) all proportional to one functional f with f(e0)=0
    f = [0] + [random.randrange(P) for _ in range(s-1)]; out = []
    for _ in range(3):
        M = randalt(s, s-1); a = random.randrange(1, P)
        for j in range(s): M[0][j] = a*f[j] % P; M[j][0] = (-a*f[j]) % P
        out.append(M)
    return out
def common_isotropic(s):
    m = (s-1)//2; out = []
    for _ in range(3):
        M = randalt(s, s-1)
        for i in range(m+1):
            for j in range(m+1): M[i][j] = 0
        out.append(M)
    return out
if __name__ == '__main__':
    random.seed(42)
    rad = lambda F, s: s - rank(F)
    for s in (3, 5, 7, 9):
        m = (s-1)//2; print(f"=== s={s} (m={m}, ceil(s/2)={m+1})")
        cases = {}
        cases["generic"] = [randalt(s, s-1) for _ in range(3)]
        cases["C1 compression(1,s-1)"] = compression(s)
        cases["C2 W rank 2"] = [randalt(s, 2), randalt(s, s-1), randalt(s, s-1)]
        cases["C3 Q1,Q2 rank 2"] = [randalt(s, s-1), randalt(s, 2), randalt(s, 2)]
        if s >= 5:
            Q1 = randalt(s, s-1); R = randalt(s, s-3); W = [[(R[i][j]-Q1[i][j]) % P for j in range(s)] for i in range(s)]
            cases["P5 W+Q1 corank 3"] = [W, Q1, randalt(s, s-1)]
        cases["P6 common isotropic dim m+1"] = common_isotropic(s)
        for name, F in cases.items():
            vecs, dU = span_U(F, s)
            rads = [rad(X, s) for X in F]
            extra = ""
            if name.startswith("P5"): extra = f" rad(W+Q1)={rad(comb([1,1,0],F,s),s)}"
            if name.startswith("P6"):
                inL = all(all(v[i] == 0 for i in range(m+1, s)) for v in vecs); extra = f" U⊂L:{inL}"
            print(f"  {name:30s} rad(W,Q1,Q2)={rads} dimU={dU} {bordered_check(F, s, vecs)}{extra}")
