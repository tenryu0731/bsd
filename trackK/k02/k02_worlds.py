# K-02 補題 盲点 の世界の検算（sympy、T の級数を次数 K で打ち切る）
# 世界 A：X_A = Λ/(T·g)（Ш = 0、整の高さ = g(0)）
# 世界 B：X_B = coker N、N = [[T, T b^t],[c, M]]（Ш = (Z/p)^2、整の高さ = g(0)/p^2）
# どちらも射影次元 1（正方の提示）で char = (T·g)。ι(T) = (1+T)^{-1} - 1。
import sympy as sp, random
T = sp.symbols('T'); K = 8
def tr(e): return sp.series(sp.expand(e), T, 0, K).removeO()
def iota(e): return tr(e.subs(T, 1/(1+T) - 1))
def smith_tors(Mint):
    from sympy.matrices.normalforms import smith_normal_form
    S = smith_normal_form(sp.Matrix(Mint), domain=sp.ZZ)
    d = [abs(S[i, i]) for i in range(min(S.shape))]
    return sorted([x for x in d if x not in (0, 1)]), sum(1 for x in d if x == 0)
ok = True
# 1. ι-歪エルミートな明示の族
for p in [3, 5, 7]:
    a = tr(T*(1+T)**sp.Rational(-1, 2))
    M = sp.Matrix([[a, -p], [p, a]])
    g = tr(M.det())
    c1 = sp.simplify(tr(g - (T**2/(1+T) + p**2))) == 0
    c2 = sp.simplify(tr(iota(g) - g)) == 0                       # FE: g(ιT) = g(T)
    Mi = M.T.applyfunc(iota)
    c3 = all(sp.simplify(tr(Mi[i, j] + M[i, j])) == 0 for i in range(2) for j in range(2))
    tors, rk = smith_tors([[0, 0, 0], [0, 0, -p], [0, p, 0]])     # N(0) = diag(T,M)(0)
    print('explicit p=%d det ok %s FE %s skew-herm %s  X_B: rank %d tors %s ; X_A=Λ/(T g): rank 1 tors []' % (p, c1, c2, c3, rk, tors))
    ok &= c1 and c2 and c3 and tors == [p, p] and rk == 1
# 2. 一般の FE 対称な g（τ = T ι(T) の級数）で v(g(0)) >= 2 の全てに世界 B
random.seed(2)
tau = tr(T*iota(T)); a2 = tr(T**2/(1+T))                          # a^2 = -tau
for trial in range(30):
    p = random.choice([3, 5, 7]); v0 = random.choice([2, 3, 4, 5])
    G0 = p**v0 * random.choice([u for u in range(1, p*p) if u % p])
    Hc = [random.randint(-20, 20) for _ in range(3)]
    H = sum(Hc[i]*tau**i for i in range(3))                         # ι 不変
    g = tr(G0 - a2*H)                                               # = G0 + τ H
    u = sp.Rational(G0, p**2)                                       # v(u) = v0 - 2
    a = tr(T*(1+T)**sp.Rational(-1, 2))
    Mp = sp.Matrix([[a, -p], [p*u, tr(-a*H)]])                      # det = -a^2 H + p^2 u = g
    cvec = sp.Matrix([0, p*(1 - u)]); bvec = sp.Matrix([1, 0])
    Mfull = Mp + cvec*bvec.T                                        # M(0) = [[0,-p],[p,0]]
    N = sp.Matrix([[T, T*bvec[0], T*bvec[1]], [cvec[0], Mfull[0, 0], Mfull[0, 1]], [cvec[1], Mfull[1, 0], Mfull[1, 1]]])
    detN = tr(N.det())
    c1 = sp.simplify(tr(detN - T*g)) == 0
    c2 = sp.simplify(tr(iota(g) - g)) == 0
    N0 = [[int(N[i, j].subs(T, 0)) for j in range(3)] for i in range(3)]
    tors, rk = smith_tors(N0)
    # 整の高さ：det N = T·(g(0) + O(T))、Ш の位数 p^2、よって高さの付値 v0 - 2
    good = c1 and c2 and tors == [p, p] and rk == 1
    ok &= good
    if not good or trial < 3:
        print('general p=%d v(g0)=%d det ok %s FE %s  X_B: rank %d tors %s  height v=%d' % (p, v0, c1, c2, rk, tors, v0 - 2))
print('ALL OK' if ok else 'FAIL')
