# L-15: B-33 の再計算（簡約最小モデル経由の regmin。それ以外は trackB/b33/family_padic_b33.py と同じ）
# B-33: p-adic regulators in a rank-2 family (Wuthrich JLMS 2004 Thm 3 / Cor 5 型の試験)
# 族 E_tau : y^2 + xy + y = x^3 + tau x^2 - (1+tau) x,  定数の切断 P1=(0,0), P2=(1,0)。
# tau 奇数なら P1,P2 は全ての素数 l で非特異な還元（F_y(P1)=1, F_y(P2)=2, F_x(P2)=-(2+tau)）。
# よって l != p の局所高さは tau について p 進解析的（Ayad＋終結式、Wuthrich 定理 2 の仮定の局所版）。
# 予測（B-33 段階 2 の着手時に立てた。ファイルへの記載は計算の後。log/B.md B441 参照）：
#  Q1 一般のファイバーで P1,P2 は独立、例外は有限個 95%
#  Q2 通常の p の剰余円板で Reg_p(tau) の零点 tau* ∈ Z_p が（例外ファイバー以外にも）ある 70%
#  Q3 その近くの有理ファイバーで v_p(Reg_p) は桁ごとに増え、実の det は小さくならない 90%
#  Q4 超特異の p では Reg_p ∈ D_p（2 成分）で、例外を避けた円板に共通零点は無い 70%（余次元 2）
import cypari2
pari = cypari2.Pari(); pari.allocatemem(8 * 10**8)
P = [[0, 0], [1, 0]]
def E_(tau): return pari.ellinit([1, tau, 1, -1 - tau, 0])
def regmin(tau, p, n):
    E = E_(tau); ch = pari.ellglobalred(E)[1]
    assert abs(int(ch[0])) == 1
    return pari.ellpadicregulator(pari.ellchangecurve(E, ch), p, n, [pari.ellchangepoint(Q, ch) for Q in P])
def v(x, p): return 999 if x == 0 else int(pari.valuation(x, p))
N = 50
def val(p, tau, mode):
    r = regmin(tau, p, N)
    if mode == 'ord': return v(r, p)
    return min(v(r[0], p), v(r[1], p))
def search(p, T0, mod, depth, mode):
    """|F| が円板で一定なら零点なし（Tate 代数の関数）。一定でなければ v 最大の子へ降りる。"""
    discs = [(T0, 0)]
    for lev in range(depth):
        new = []
        for c, m in discs:
            kids = [c + mod * p**m * d for d in range(p)]
            vs = [val(p, k, mode) for k in kids]
            if len(set(vs)) > 1:
                mx = max(vs); new += [(k, m + 1) for k, w in zip(kids, vs) if w == mx]
        discs = new
        if not discs:
            print(f'  p={p} T0={T0} {mode}: |Reg| は円板で一定（零点なし）、段 {lev}'); return None
        c0 = discs[0][0]
        rd = float(pari.matdet(pari.ellheightmatrix(E_(c0), P)))
        print(f'  p={p} T0={T0} {mode} 段{lev}: 円板 {len(discs)} 個, 中心 {c0}, v_p(Reg)={val(p, c0, mode)}, 実の det={rd:.3f}')
    return discs

print('[1] 例外ファイバー（実の高さ行列が退化、|tau|<=60）')
ex = []
for tau in range(-60, 61):
    E = E_(tau)
    if int(E[11]) == 0: continue
    if abs(float(pari.matdet(pari.ellheightmatrix(E, P)))) < 1e-20: ex.append(tau)
print('  ', ex)
print('[2] 通常 p=5、tau≡1 (mod 50) から：例外 tau=1 へ 5 進収束（自明な零点）')
search(5, 1001, 50, 6, 'ord')
print('[3] 通常 p=7、tau≡1005 (mod 14)（7 で 4、例外は 7 で 4 にならない）：自明でない零点')
d = search(7, 1005, 14, 12, 'ord')
if d:
    t = d[0][0]; M = 7**12
    print('  tau* の近似', t, ' 小さい有理数での再構成（bestappr mod 7^12）:', pari.bestappr(pari(f'Mod({t % M},{M})'), 10**5))
print('[4] 超特異 p=5（tau≡5, 9 mod 25 は例外 0, -1 を避ける）と p=11（tau≡15 mod 22）：共通零点の有無')
for (p, T0, mod) in [(5, 1005, 50), (5, 1009, 50), (11, 15, 22)]:
    search(p, T0, mod, 4, 'min')
