# L-15（2026-12-02）：PARI 2.19.1 の p 進高さを安全に呼ぶ関数。
# 背景：ellpadicheight・ellpadics2・ellpadicregulator は簡約最小モデルでは正しい（独立な σ 関数の計算で一致、
# test_model_invariance.py）が、平行移動 x = x' + r（第 1 成分が −2r·g ずれる）と尺度 u ≠ ±1 では誤る。
# 以後のスクリプトは必ずここを通す：曲線を ellglobalred の変換で簡約最小モデルに移し、点も移してから計算する。
# 正準な（単位根の分裂の）p 進高さ・正則化子はモデルに依らないので、返り値はそのまま与えたモデルの値として使える。
# 与えたモデルの基底 (ω, η = xω) での D 値の第 1 成分が要るときは eta_component_given を使う（u = ±1 のときだけ）。
import cypari2

def to_min(pari, E, pts=()):
    """(Em, ptsm, ch)：簡約最小モデル Em と移した点。ch = [u, r, s, t]（x_given = u^2 x_min + r）。"""
    ch = pari.ellglobalred(E)[1]
    Em = pari.ellchangecurve(E, ch)
    return Em, [pari.ellchangepoint(P, ch) for P in pts], ch

def regulator(pari, E, p, n, pts):
    """正準な p 進正則化子（通常の p は ℚ_p の値、超特異は PARI の D_p 値の規約のまま）。"""
    Em, ptsm, _ = to_min(pari, E, pts)
    return pari.ellpadicregulator(Em, p, n, ptsm)

def canonical_height(pari, E, p, n, P, Q=None):
    """正準な p 進高さ h0 − s2·h1（通常の p）。Q を与えると双線形形式。"""
    Em, pm, _ = to_min(pari, E, [P] + ([Q] if Q is not None else []))
    h = pari.ellpadicheight(Em, p, n, *pm)
    return h[0] - pari.ellpadics2(Em, p, n) * h[1]

def height_matrix(pari, E, p, n, pts):
    """正準な p 進高さの Gram 行列（通常の p）。"""
    Em, pm, _ = to_min(pari, E, pts)
    F, G = pari.ellpadicheightmatrix(Em, p, n, pm)
    return F - pari.ellpadics2(Em, p, n) * G

def eta_component_given(pari, E, p, n, P):
    """与えたモデルの基底 (ω, η) での [f, g]（u = ±1 のときだけ）。f_given = f_min − r·g（A-44 の式、
    独立な σ 関数の計算と一致）。u ≠ ±1 は規約が未検証なので拒む。"""
    Em, pm, ch = to_min(pari, E, [P])
    if abs(int(ch[0])) != 1:
        raise ValueError('u != ±1: 与えたモデルの η 成分は未検証')
    h = pari.ellpadicheight(Em, p, n, pm[0])
    return [h[0] - ch[1] * h[1], h[1]]
