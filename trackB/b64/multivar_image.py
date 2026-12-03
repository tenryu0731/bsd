"""B-64: 補題 族の像の多変数版の反証試験（純 Python・有理数の厳密計算）。

R = k[x,y]（原点で局所化した次数つきの模型、k = Q）。極小複体 C = [F1 --phi--> F2]
（次数 1,2、phi の成分は x,y の 1 次形式）。H^0(C⊗k)=0 は自動的に成り立つ。
  g   = n1 - rank phi（H^1 = ker phi の生成的な階数）
  s   = 0 次の像の次元 = dim(ker A_x ∩ ker A_y)（定数の核ベクトル）
  D1  = 族の元の 1 次の先頭形（∂_x, ∂_y）まで含めた像の次元
  soc = coker phi の次数 <= DMAX の socle の有無（P ∈ Ass(H^2) の判定）
事前予測（ログ B750 に記録）：(N1) s<g ⇔ soc≠0 が 100%。(N2) 一般の n1=n2+1 は s<g が >=95%。
(N3) 因子型（coker が余次元 1 の台だけ）は s=g。(N4) Koszul 型は g=1 で D1=2。
"""
from fractions import Fraction as Fr
import random, itertools

def rank(M):
    M = [row[:] for row in M]
    r = 0; ncol = len(M[0]) if M else 0
    for c in range(ncol):
        piv = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if piv is None: continue
        M[r], M[piv] = M[piv], M[r]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c] / M[r][c]
                M[i] = [a - f*b for a, b in zip(M[i], M[r])]
        r += 1
    return r

def nullspace(M, ncol):
    if not M: return [[Fr(int(i == j)) for j in range(ncol)] for i in range(ncol)]
    A = [row[:] for row in M]; piv = []; r = 0
    for c in range(ncol):
        p = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if p is None: continue
        A[r], A[p] = A[p], A[r]
        A[r] = [a / A[r][c] for a in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c] != 0:
                f = A[i][c]; A[i] = [a - f*b for a, b in zip(A[i], A[r])]
        piv.append(c); r += 1
    free = [c for c in range(ncol) if c not in piv]
    basis = []
    for f in free:
        v = [Fr(0)]*ncol; v[f] = Fr(1)
        for i, c in enumerate(piv): v[c] = -A[i][f]
        basis.append(v)
    return basis

def monos(d): return [(i, d-i) for i in range(d+1)]  # x^i y^(d-i)

def phi_matrix(Ax, Ay, n1, n2, d):
    """phi: F1⊗S_{d-1} -> F2⊗S_d の行列（行 = (j, mono_d)、列 = (i, mono_{d-1})）"""
    rows = [(j, m) for j in range(n2) for m in monos(d)]
    cols = [(i, m) for i in range(n1) for m in monos(d-1)] if d >= 1 else []
    ridx = {r: k for k, r in enumerate(rows)}
    M = [[Fr(0)]*len(cols) for _ in rows]
    for c, (i, (a, b)) in enumerate(cols):
        for j in range(n2):
            if Ax[j][i]: M[ridx[(j, (a+1, b))]][c] += Ax[j][i]
            if Ay[j][i]: M[ridx[(j, (a, b+1))]][c] += Ay[j][i]
    return M, rows

def has_socle(Ax, Ay, n1, n2, DMAX=6):
    for d in range(0, DMAX+1):
        Md, rows_d = phi_matrix(Ax, Ay, n1, n2, d)
        Mn, rows_n = phi_matrix(Ax, Ay, n1, n2, d+1)
        rd = rank([list(r) for r in zip(*Md)]) if d >= 1 else 0
        dimMd = len(rows_d) - rd
        if dimMd == 0: continue
        # 写像 u -> (x u, y u) in M_{d+1}^2 の核 (mod im) が非零か
        ridx_n = {r: k for k, r in enumerate(rows_n)}
        # 大きな行列 [x-mult ; y-mult] と im を並べて、F2⊗S_d / im_d から M_{d+1}^2 への写像の核の次元
        imcols_n = [list(c) for c in zip(*Mn)] if Mn and Mn[0] else []
        def mult(var):
            cols = []
            for (j, (a, b)) in rows_d:
                v = [Fr(0)]*len(rows_n)
                v[ridx_n[(j, (a+1, b) if var == 'x' else (a, b+1))]] = Fr(1)
                cols.append(v)
            return cols
        X, Y = mult('x'), mult('y')
        # 核 = {u in F2⊗S_d : xu ∈ im_{d+1}, yu ∈ im_{d+1}}；dim を im_d と比べる
        N = len(rows_n); nim = len(imcols_n)
        # 未知数 (u, c1, c2)：x u - Im c1 = 0, y u - Im c2 = 0
        nu = len(rows_d)
        eqs = []
        for k in range(N):
            eqs.append([X[t][k] for t in range(nu)] + [-imcols_n[c][k] for c in range(nim)] + [Fr(0)]*nim)
        for k in range(N):
            eqs.append([Y[t][k] for t in range(nu)] + [Fr(0)]*nim + [-imcols_n[c][k] for c in range(nim)])
        ns = nullspace(eqs, nu + 2*nim)
        U = [v[:nu] for v in ns]
        dimU = rank(U) if U else 0
        if dimU > rd: return True
    return False

def invariants(Ax, Ay, n1, n2):
    pt = [[Ax[j][i]*3 + Ay[j][i]*7 for i in range(n1)] for j in range(n2)]
    g = n1 - rank(pt)
    K0 = nullspace([row[:] for row in Ax] + [row[:] for row in Ay], n1)
    s = len(K0)
    # 1 次：(a, b) with Ax a = 0, Ay b = 0, Ay a + Ax b = 0
    Z = [Fr(0)]*n1
    eqs = [list(Ax[j]) + Z for j in range(n2)] + [Z + list(Ay[j]) for j in range(n2)] + \
          [list(Ay[j]) + list(Ax[j]) for j in range(n2)]
    K1 = nullspace(eqs, 2*n1)
    span = [v[:n1] for v in K1] + [v[n1:] for v in K1] + K0
    D1 = rank(span) if span else 0
    return g, s, D1

def rnd(n1, n2, dens, rng):
    f = lambda: Fr(rng.choice([-2, -1, 1, 2])) if rng.random() < dens else Fr(0)
    return [[f() for _ in range(n1)] for _ in range(n2)], [[f() for _ in range(n1)] for _ in range(n2)]

if __name__ == '__main__':
    rng = random.Random(64)
    stats = {}
    agree = total = 0
    for trial in range(400):
        n2 = rng.choice([1, 2, 3]); n1 = n2 + rng.choice([0, 1, 1, 2])
        dens = rng.choice([0.3, 0.5, 1.0])
        Ax, Ay = rnd(n1, n2, dens, rng)
        g, s, D1 = invariants(Ax, Ay, n1, n2)
        soc = has_socle(Ax, Ay, n1, n2, DMAX=5)
        total += 1; agree += ((s < g) == soc)
        key = ('n1=n2+1', 'dens1') if (n1 == n2+1 and dens == 1.0) else None
        if key:
            stats.setdefault(key, [0, 0]); stats[key][1] += 1; stats[key][0] += (s < g)
        stats.setdefault(('g', g, 's<g', s < g, 'D1>g', D1 > g), 0)
        stats[('g', g, 's<g', s < g, 'D1>g', D1 > g)] += 1
    print('N1 (s<g) == socle:', agree, '/', total)
    for k, v in sorted(stats.items(), key=str): print(k, v)
    # Koszul 型と交代型
    X1, Y1 = [[Fr(1), Fr(0)]], [[Fr(0), Fr(1)]]
    print('Koszul [R^2 -(x,y)-> R]: g,s,D1 =', invariants(X1, Y1, 2, 1), 'socle', has_socle(X1, Y1, 2, 1))
    # 交代 phi = [[0,x,y],[-x,0,0],[-y,0,0]]
    Ax = [[0, 1, 0], [-1, 0, 0], [0, 0, 0]]; Ay = [[0, 0, 1], [0, 0, 0], [-1, 0, 0]]
    Ax = [[Fr(a) for a in r] for r in Ax]; Ay = [[Fr(a) for a in r] for r in Ay]
    print('skew n=3: g,s,D1 =', invariants(Ax, Ay, 3, 3), 'socle', has_socle(Ax, Ay, 3, 3))
    # 因子型：phi = diag(x, x+y) ⊕ 0 列（F1 = R^3, F2 = R^2）：coker = R/x ⊕ R/(x+y)、擬零なし
    Ax = [[Fr(1), 0, 0], [0, Fr(1), 0]]; Ay = [[0, 0, 0], [0, Fr(1), 0]]
    Ax = [[Fr(a) for a in r] for r in Ax]; Ay = [[Fr(a) for a in r] for r in Ay]
    print('divisor diag(x,x+y)+0: g,s,D1 =', invariants(Ax, Ay, 3, 2), 'socle', has_socle(Ax, Ay, 3, 2))
