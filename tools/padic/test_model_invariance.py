# L-15 の回帰試験（python3 -I test_model_invariance.py、cypari2 が要る。数秒）。
# (1) 37a1・58a1 の正則化子が、padic_safe 経由なら平行移動・尺度・s,t 変換で不変。
# (2) 簡約最小モデルの PARI の第 1 成分 f が、独立な形式群の σ 関数（indep_sigma.gp）の値と一致（b2 ≠ 0 の 58a1・43a1 を含む）。
# (3) 生の PARI が平行移動でずれること（不具合が PARI の版上げで直ったら、ここが FAIL して知らせる）。
# L-16 で追加（2026-12-02）：
# (4) 一般の (u, r, s, t)：独立な σ（与えたモデル）が正しい則 f′ = f + r g・g′ = u² g に従い、eta_component_given がそれを返す。
#     生の PARI は f_PARI = (f_min + r_v g)/u_v・g_PARI = u_v g（v = ellglobalred の変換）に従う（直れば FAIL）。
# (5) 超特異の p（37a1・p = 3、53a1・p = 5、43a1・p = 7）：簡約最小モデルの D 値の高さ (F, G) が独立な σ と一致、
#     PARI の正則化子が定義 [R, η] = det F・[R, ω] = det(F − G) − det F を満たし、padic_safe の正則化子がモデル変換
#     （u = −1 を v の引き継ぎつきで含む）で不変。
# (6) PARI の Frobenius（超特異）が、形式群の Katz の方法（katz_frob.gp、PARI の Kedlaya を使わない）と一致（低精度）。
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cypari2
from padic_safe import regulator, eta_component_given
pari = cypari2.Pari(); pari.allocatemem(10**9, silent=True)
HERE = os.path.dirname(os.path.abspath(__file__))
pari('read("%s")' % os.path.join(HERE, 'indep_sigma.gp'))
pari('read("%s")' % os.path.join(HERE, 'katz_frob.gp'))
fails = 0
def check(name, ok):
    global fails
    print(('ok   ' if ok else 'FAIL ') + name); fails += (not ok)
CASES = [('37a1', [0, 0, 1, -1, 0], [0, 0]), ('58a1', [1, -1, 0, -1, 1], [0, 1]), ('43a1', [0, 1, 1, 0, 0], [0, 0])]
MODELS = [[1, 1, 0, 0], [1, -5, 1, 2], [2, 0, 0, 0], [pari('1/3'), 1, 0, 0], [-1, 3, 0, 1]]
n = 12
for name, a, P in CASES:
    E = pari.ellinit(a)
    for p in (5, 7):
        P_ = p
        if int(pari.ellap(E, p)) % p == 0: continue
        R0 = regulator(pari, E, p, n, [P])
        for u in MODELS:
            Eu = pari.ellchangecurve(E, u); Pu = pari.ellchangepoint(P, u)
            d = regulator(pari, Eu, p, n, [Pu]) - R0
            check(f'{name} p={p} model {u}: padic_safe の正則化子が不変', d == 0 or int(pari.valuation(d, p)) >= n - 2)
        # (2) 独立な σ 関数
        m = int(pari.ellcard(E, p)) * int(pari.ellglobalred(E)[2])
        Q = pari.ellmul(E, P, m)
        tr = pari('indep')(E, p, 10, Q, 50); hp = pari.ellpadicheight(E, p, 10, Q)
        d = hp[0] - tr[0]
        check(f'{name} p={p}: 最小モデルの f が独立な σ の値と一致', d == 0 or int(pari.valuation(d, p)) >= 10)
        # 与えたモデルの η 成分（u = 1 の平行移動）も独立な値と一致
        u = [1, 2, 0, 0]; Eu = pari.ellchangecurve(E, u); Qu = pari.ellchangepoint(Q, u)
        fg = eta_component_given(pari, Eu, p, 10, Qu); tru = pari('indep')(Eu, p, 10, Qu, 50)
        d = fg[0] - tru[0]
        check(f'{name} p={p}: 平行移動したモデルの η 成分（f_min − r·g）が独立な値と一致', d == 0 or int(pari.valuation(d, p)) >= 10)
        # (3) 生の PARI の不具合がまだあること
        raw = pari.ellpadicregulator(pari.ellchangecurve(E, [1, 1, 0, 0]), p, n, [pari.ellchangepoint(P, [1, 1, 0, 0])]) - R0
        check(f'{name} p={p}: 生の PARI は平行移動でずれる（PARI {pari.version()} の既知の不具合）', raw != 0 and int(pari.valuation(raw, p)) < n - 2)

# (4) 一般の (u, r, s, t)
from padic_safe import d_valued_height_matrix
pari('''l16law(a, P, p, ch, n) = {
  my(E = ellinit(a), F = ellchangecurve(E, ch), u = ch[1], r = ch[2], bad = 1, L, m, Q, Qc, h, hc, V, v);
  L = factor(abs(numerator(u)*denominator(u)))[,1]; for(i = 1, #L, if(L[i] != p, bad *= ellcard(E, L[i])));
  m = ellcard(E,p)*ellglobalred(E)[3]*bad; Q = ellmul(E, P, m); Qc = ellchangepoint(Q, ch);
  h = ellpadicheight(E, p, n, Q); hc = ellpadicheight(F, p, n, Qc); V = indep(F, p, n, Qc, 80);
  v = ellglobalred(F)[2];
  [valuation(V[1] - (h[1] + r*h[2]), p), valuation(V[2] - u^2*h[2], p),
   valuation(hc[1] - (h[1] + v[2]*h[2])/v[1], p), valuation(hc[2] - v[1]*h[2], p), Qc]; }''')
for name, a, P in CASES:
    for p in (5, 7):
        for ch in ([2, 1, 0, 0], [-1, 2, 1, 1], ['1/3', -2, 1, 5]):
            chs = '[%s]' % ','.join(str(c) for c in ch)
            R = pari('l16law(%s, %s, %d, %s, 10)' % (a, P, p, chs))
            check(f'{name} p={p} ch={ch}: 独立な σ が正しい則 f+rg, u²g に従う', min(int(R[0]), int(R[1])) >= 9)
            Eu = pari.ellchangecurve(pari.ellinit(a), pari(chs))
            fg = eta_component_given(pari, Eu, p, 10, R[4]); tr = pari('indep')(Eu, p, 10, R[4], 80)
            check(f'{name} p={p} ch={ch}: eta_component_given が独立な σ の値と一致', min(int(pari.valuation(fg[0] - tr[0], p)), int(pari.valuation(fg[1] - tr[1], p))) >= 9)
            check(f'{name} p={p} ch={ch}: 生の PARI は (f+r_v g)/u_v, u_v g に従う（PARI {pari.version()} の既知の不具合）', min(int(R[2]), int(R[3])) >= 9)

# (5) 超特異の p
pari('''l16ss(a, S, p, n) = {
  my(E = ellinit(a), r = #S, m = ellcard(E,p)*ellglobalred(E)[3]*p, F = matrix(r,r), G = matrix(r,r), D, Hs, PM, R, M, Re, Rw);
  D = vector(r, i, indep(E, p, n, ellmul(E, S[i], m), 80)/m^2);
  for(i = 1, r, F[i,i] = D[i][1]; G[i,i] = D[i][2];
    for(j = i+1, r, Hs = indep(E, p, n, ellmul(E, elladd(E, S[i], S[j]), m), 80)/m^2;
      F[i,j] = F[j,i] = (Hs[1] - D[i][1] - D[j][1])/2; G[i,j] = G[j,i] = (Hs[2] - D[i][2] - D[j][2])/2));
  PM = ellpadicheightmatrix(E, p, n, S); R = ellpadicregulator(E, p, n, S); M = ellpadicfrobenius(E, p, n);
  Re = R[1] + R[2]*M[1,1]; Rw = -R[2]*M[2,1];
  [valuation(PM[1] - F, p), valuation(PM[2] - G, p), valuation(Re - matdet(F), p), valuation(Rw - (matdet(F - G) - matdet(F)), p)]; }''')
pari('''l16ssmodel(a, S, p, n, ch, cache) = {
  my(E = ellinit(a), R0 = ellpadicregulator(ellinit(a), p, n, S), F);
  if(cache, ellglobalred(E)); F = ellchangecurve(E, ch);
  [F, apply(P -> ellchangepoint(P, ch), S), R0]; }''')
SS = [('37a1', [0, 0, 1, -1, 0], [[0, 0]], 3), ('53a1', [1, -1, 1, 0, 0], [[0, 0]], 5), ('43a1', [0, 1, 1, 0, 0], [[0, 0]], 7)]
for name, a, S, p in SS:
    R = pari('l16ss(%s, %s, %d, 10)' % (a, S, p))
    check(f'{name} p={p}（超特異）: 最小モデルの D 値の高さ (F, G) が独立な σ と一致', min(int(R[0]), int(R[1])) >= 9)
    check(f'{name} p={p}（超特異）: PARI の正則化子が定義 [R,η]=det F, [R,ω]=det(F−G)−det F を満たす', min(int(R[2]), int(R[3])) >= 9)
    for ch, cache in (([1, 1, 0, 0], 0), ([2, -1, 1, 0], 0), (['1/2', 3, 0, 1], 0), ([-1, 2, 1, 1], 1), ([-1, 0, 0, 0], 1)):
        chs = '[%s]' % ','.join(str(c) for c in ch)
        T = pari('l16ssmodel(%s, %s, %d, 10, %s, %d)' % (a, S, p, chs, cache))
        Rs = regulator(pari, T[0], p, 10, T[1])
        check(f'{name} p={p}（超特異）ch={ch} cache={cache}: padic_safe の正則化子が不変', min(int(pari.valuation(Rs[0] - T[2][0], p)), int(pari.valuation(Rs[1] - T[2][1], p))) >= 9)
        if ch == [-1, 0, 0, 0]:
            raw = pari.ellpadicregulator(T[0], p, 10, T[1])
            check(f'{name} p={p}: 生の PARI は v を引き継いだ u = −1 のモデルで符号が変わる（PARI {pari.version()} の既知の不具合）', int(pari.valuation(raw[0] + T[2][0], p)) >= 9 and int(pari.valuation(raw[0] - T[2][0], p)) < 9)

# (6) Frobenius の独立な照合（Katz の方法、37a1・p = 3、精度は 3^3 程度）
K = pari('my(e = ellinit([0,0,1,-1,0]), R = katzsolve(e, 3, 9, 34, [1,2,4,5], 0), D = R[1] - ellpadicfrobenius(e, 3, 10)); [vecmin(apply(x -> valuation(x, 3), concat(Vec(D)))), vecmin(R[2])]')
check('37a1 p=3: PARI の Frobenius が Katz の方法の値と 3^3 まで一致（残差の行も 3^8）', int(K[0]) >= 3 and int(K[1]) >= 8)

print('FAILS', fails); sys.exit(1 if fails else 0)
