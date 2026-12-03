# X-41: does AS-64 in each of two anticyclotomic directions (radical of Q_i = a line) force the
# 3-term alternating net aW + bQ1 + cQ2 (F-65 L5) to span Sel?  Exact arithmetic mod a prime P.
# Prediction (recorded before running): A (Q1=Q2, W=0): dim U = 1; B (Q1,Q2 independent, W=0):
# dim U = ceil(s/2); C (generic W too): dim U = s.  So AS-64(K1) ∧ AS-64(K2) does not force U = Sel.
import random
P = 1000003
def rank(M):
    M = [r[:] for r in M]; rk = 0; n = len(M[0]) if M else 0
    for c in range(n):
        piv = next((i for i in range(rk, len(M)) if M[i][c] % P), None)
        if piv is None: continue
        M[rk], M[piv] = M[piv], M[rk]; inv = pow(M[rk][c], P-2, P)
        M[rk] = [x*inv % P for x in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][c]:
                f = M[i][c]; M[i] = [(a - f*b) % P for a, b in zip(M[i], M[rk])]
        rk += 1
    return rk
def kernel(M, n):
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
    free = [c for c in range(n) if c not in pivs]; out = []
    for f in free:
        v = [0]*n; v[f] = 1
        for i, c in enumerate(pivs): v[c] = (-M[i][f]) % P
        out.append(v)
    return out
def randalt(s, rk):
    # alternating of rank rk (even): B = X^T J X with X of size rk x s
    X = [[random.randrange(P) for _ in range(s)] for _ in range(rk)]
    J = [[0]*rk for _ in range(rk)]
    for i in range(0, rk, 2): J[i][i+1] = 1; J[i+1][i] = P-1
    return [[sum(X[a][i]*J[a][b]*X[b][j] for a in range(rk) for b in range(rk)) % P for j in range(s)] for i in range(s)]
def dimU(forms, s, trials=None):
    vecs = []; g = s
    for _ in range(trials or 4*s+8):
        c = [random.randrange(P) for _ in forms]
        M = [[sum(ci*F[i][j] for ci, F in zip(c, forms)) % P for j in range(s)] for i in range(s)]
        k = kernel(M, s); g = min(g, len(k))
        if len(k) == 1: vecs.append(k[0])
    return g, (rank(vecs) if vecs else 0)
random.seed(41)
for s in (3, 5, 7, 9):
    rk = s - 1
    Q = randalt(s, rk); Q2 = randalt(s, rk); W = randalt(s, rk); Z = [[0]*s for _ in range(s)]
    rad = lambda F: s - rank(F)
    A = dimU([Z, Q, Q], s); B = dimU([Z, Q, Q2], s); C = dimU([W, Q, Q2], s)
    print(f"s={s} rad(Q1)={rad(Q)} rad(Q2)={rad(Q2)}  A(Q1=Q2,W=0): g={A[0]} dimU={A[1]}  "
          f"B(indep,W=0): g={B[0]} dimU={B[1]} (ceil(s/2)={(s+1)//2})  C(generic W): g={C[0]} dimU={C[1]}")
