# F-70 linear-algebra checks over F_P (independent of the campaign scripts).
import random, itertools
random.seed(70)
def rank(M, P):
    M = [r[:] for r in M]; rk = 0; cols = len(M[0]) if M else 0
    for c in range(cols):
        piv = next((i for i in range(rk, len(M)) if M[i][c] % P), None)
        if piv is None: continue
        M[rk], M[piv] = M[piv], M[rk]; inv = pow(M[rk][c], -1, P)
        M[rk] = [x*inv % P for x in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][c] % P:
                f = M[i][c]; M[i] = [(a - f*b) % P for a, b in zip(M[i], M[rk])]
        rk += 1
    return rk
def nullspace(M, n, P):
    M = [r[:] for r in M]; piv = []; rk = 0
    for c in range(n):
        pr = next((i for i in range(rk, len(M)) if M[i][c] % P), None)
        if pr is None: continue
        M[rk], M[pr] = M[pr], M[rk]; inv = pow(M[rk][c], -1, P); M[rk] = [x*inv % P for x in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][c] % P:
                f = M[i][c]; M[i] = [(a - f*b) % P for a, b in zip(M[i], M[rk])]
        piv.append(c); rk += 1
    free = [c for c in range(n) if c not in piv]; out = []
    for f in free:
        v = [0]*n; v[f] = 1
        for i, c in enumerate(piv): v[c] = -M[i][f] % P
        out.append(v)
    return out
def matmul(A, B, P): return [[sum(a*b for a, b in zip(r, col)) % P for col in zip(*B)] for r in A]
def kron(A, B, P): return [[A[i][j]*B[k][l] % P for j in range(len(A[0])) for l in range(len(B[0]))] for i in range(len(A)) for k in range(len(B))]
def eye(n): return [[int(i == j) for j in range(n)] for i in range(n)]
def sub(A, B, P): return [[(a-b) % P for a, b in zip(r, s)] for r, s in zip(A, B)]

print("== B-72: tame local complex with Fox term c*N over R=F_p[x]/(x^{p^m}) ==")
ok = 0; tot = 0
for p, m in [(3,1),(3,2),(5,1),(7,1)]:
    n = p**m
    X = [[int(i == j+1) for j in range(n)] for i in range(n)]          # mult by x
    G = [[(int(i == j) + X[i][j]) % p for j in range(n)] for i in range(n)]  # g = 1+x
    Nn = eye(n); 
    for _ in range(n-1): Nn = matmul(Nn, X, p)                          # N = x^{n-1}
    Fs = {0: [[2,1],[0,3]] if p > 3 else [[2,0],[0,2]], 1: [[1,1],[0,1]], '1b': [[1,0],[0,2]], 2: [[1,0],[0,1]]}
    for dlab, F in Fs.items():
        d = 2 - rank(sub(F, eye(2), p), p)
        for c in range(p):
            phi = kron(F, eye(n), p); tau = kron(eye(2), G, p); I = eye(2*n)
            NN = kron(eye(2), Nn, p)
            d1 = sub(phi, I, p) + sub(tau, I, p)                                       # (2*2n) x 2n
            A2 = sub(I, tau, p)                                                       # 1 - tau^q = 1 - tau
            B2 = sub(sub(phi, I, p), [[c*x % p for x in r] for r in NN], p)           # phi - 1 - cN
            d2 = [ra + rb for ra, rb in zip(A2, B2)]                                  # 2n x (2*2n)
            assert all(x == 0 for r in matmul(d2, d1, p) for x in r)
            r1, r2 = rank(d1, p), rank(d2, p)
            h = (2*n - r1, 4*n - r1 - r2, 2*n - r2)
            tot += 1; ok += (h == (d, 2*d, d))
            if h != (d, 2*d, d): print("MISMATCH", p, m, dlab, c, h)
print(f"(d,2d,d) holds {ok}/{tot}")

P = 10007
def randalt(s, rk=None):
    if rk is None:
        A = [[0]*s for _ in range(s)]
        for i in range(s):
            for j in range(i+1, s): v = random.randrange(P); A[i][j] = v; A[j][i] = -v % P
        return A
    # rank rk alternating: sum of rk/2 random u^v
    A = [[0]*s for _ in range(s)]
    for _ in range(rk//2):
        u = [random.randrange(P) for _ in range(s)]; w = [random.randrange(P) for _ in range(s)]
        for i in range(s):
            for j in range(s): A[i][j] = (A[i][j] + u[i]*w[j] - u[j]*w[i]) % P
    return A
def pf(A):
    n = len(A)
    if n == 0: return 1
    tot = 0
    for j in range(1, n):
        if A[0][j] % P == 0: continue
        idx = [k for k in range(n) if k not in (0, j)]
        tot += (-1)**(j+1) * A[0][j] * pf([[A[a][b] for b in idx] for a in idx])
    return tot % P
def comb(c, F, s): return [[sum(ci*Fk[i][j] for ci, Fk in zip(c, F)) % P for j in range(s)] for i in range(s)]
def subpf(A):
    s = len(A); return [((-1)**i) * pf([[A[a][b] for b in range(s) if b != i] for a in range(s) if a != i]) % P for i in range(s)]
print("== X-42: bordered Pfaffian equivalence, U = span of generic kernel lines ==")
def test(F, s, label):
    pts = [[random.randrange(P) for _ in range(3)] for _ in range(4*s*s)]
    kers = []; vs = []
    for c in pts:
        A = comb(c, F, s); k = nullspace(A, s, P)
        v = subpf(A)
        if len(k) == 1:
            kers.append(k[0]); vs.append(v)
            # v proportional to kernel?
            assert rank([k[0], v], P) <= 1 and any(v)
    dU = rank(kers, P); dPf = rank(vs, P)   # rank of evaluation matrix = dim of span of the s Pfaffian polynomials' values
    # all-kernels span (including special members: the three given forms and random degenerate ones)
    allk = kers[:]
    for Fk in F: allk += nullspace(Fk, s, P)
    print(f"{label:22s} s={s}: dim U={dU}, rank(Pfaffian values)={dPf}, span incl. kernels of W,Q1,Q2={rank(allk, P)}")
    return dU == dPf
res = []
for s in (5, 7):
    m = (s-1)//2
    res.append(test([randalt(s) for _ in range(3)], s, "generic"))
    # compressed C1: forms whose rows at e_0 are proportional
    F = [randalt(s) for _ in range(3)]
    base = [random.randrange(P) for _ in range(s)]; base[0] = 0
    for k, Fk in enumerate(F):
        lam = k + 1
        for j in range(s): Fk[0][j] = lam*base[j] % P; Fk[j][0] = -lam*base[j] % P
    res.append(test(F, s, "C1 compressed"))
    res.append(test([randalt(s), randalt(s, 2), randalt(s, 2)], s, "C3 Q rank 2"))
print("dim U == rank of Pfaffian span:", sum(res), "/", len(res))

print("== I-38: Lie algebra dims of stabilisers, s=4, exact over F_P ==")
s = 4
H = [[0]*s for _ in range(s)]
for i in range(s):
    for j in range(i, s): v = random.randrange(P); H[i][j] = H[j][i] = v
W = randalt(s); lam = [random.randrange(P) for _ in range(s)]
def lie_eqs(forms, funcs):
    rows = []
    for B in forms:   # X^T B + B X = 0
        for i in range(s):
            for j in range(s):
                row = [0]*(s*s)
                for k in range(s):
                    row[k*s+i] = (row[k*s+i] + B[k][j]) % P   # (X^T B)_{ij} = sum_k X_{ki} B_{kj}
                    row[k*s+j] = (row[k*s+j] + B[i][k]) % P   # (B X)_{ij} = sum_k B_{ik} X_{kj}
                rows.append(row)
    for l in funcs:   # l X = 0
        for j in range(s):
            row = [0]*(s*s)
            for k in range(s): row[k*s+j] = l[k] % P
            rows.append(row)
    return rows
for name, fo, fu in [("O(H)", [H], []), ("Stab(H,W)", [H, W], []), ("Stab(H,lam)", [H], [lam]), ("Stab(lam)", [], [lam]), ("Stab(H,W,lam)", [H, W], [lam])]:
    eqs = lie_eqs(fo, fu); dim = s*s - rank(eqs, P) if eqs else s*s
    basis = nullspace(eqs, s*s, P) if eqs else []
    # common fixed vectors of the Lie algebra: X v = 0 for all X in basis
    rows = []
    for b in basis:
        Xm = [b[i*s:(i+1)*s] for i in range(s)]; rows += Xm
    fix = s - rank(rows, P) if rows else s
    print(f"{name:14s} Lie dim {dim}, fixed vectors dim {fix}")
