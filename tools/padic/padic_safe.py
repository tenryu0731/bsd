# L-15（2026-12-02）：PARI 2.19.1 の p 進高さを安全に呼ぶ関数。L-16（2026-12-02）：一般の (u, r, s, t) の変換則と超特異の p。
# 背景：ellpadicheight・ellpadics2・ellpadicregulator は簡約最小モデルでは正しい（独立な σ 関数の計算で一致、
# 通常の p は L-15、超特異の p は L-16。test_model_invariance.py）。非最小モデルでは誤る（L-16 で則を同定）：
#   正しい則（ch = [u, r, s, t]、x = u² x′ + r）：f′ = f + r·g、g′ = u²·g、s2′ = (s2 + r)/u²（D 値の高さは h′ = u·h）。
#   PARI の生の値：E に保持された v = ellglobalred(E)[2]（与えたモデル → 簡約最小）で
#     f_PARI = (f_min + r_v·g_min)/u_v、g_PARI = u_v·g_min（s2 は正しい）。新しく ellinit したモデルでは u_v > 0 なので
#     f_PARI = |u| f − (r/|u|) g、g_PARI = g/|u|。ellpadic* か ellglobalred を呼んだ E を ellchangecurve で u < 0 に移すと
#     v を引き継いで u_v < 0 になり、符号まで反転する。
# 以後のスクリプトは必ずここを通す：曲線を ellglobalred の変換で簡約最小モデルに移し、点も移してから計算する
# （移した先の曲線は v = 恒等なので、引き継いだ v の符号に左右されない）。
# 正準な（単位根の分裂の）p 進高さ・正則化子はモデルに依らない。超特異の正則化子の (ω, φω) 座標も、正しい則
# （R′ = u·R、基底も u 倍）ではモデルに依らないので、簡約最小モデルの値をそのまま与えたモデルの値として使える。
import cypari2

def to_min(pari, E, pts=()):
    """(Em, ptsm, ch)：簡約最小モデル Em と移した点。ch = [u, r, s, t]（x_given = u^2 x_min + r）。"""
    ch = pari.ellglobalred(E)[1]
    Em = pari.ellchangecurve(E, ch)
    return Em, [pari.ellchangepoint(P, ch) for P in pts], ch

def is_supersingular(pari, E, p):
    return int(pari.ellap(E, p)) % int(p) == 0

def regulator(pari, E, p, n, pts):
    """正準な p 進正則化子。通常の p は ℚ_p の値、超特異の p は PARI の D_p 値の規約（基底 (ω, φω) の座標 [a, b]）。
    どちらもモデルに依らない（L-16）。"""
    Em, ptsm, _ = to_min(pari, E, pts)
    return pari.ellpadicregulator(Em, p, n, ptsm)

def _require_ordinary(pari, E, p):
    if is_supersingular(pari, E, p):
        raise ValueError('超特異の p には ℚ_p 値の正準な高さが無い：regulator（D 値）か d_valued_height_matrix を使う')

def canonical_height(pari, E, p, n, P, Q=None):
    """正準な p 進高さ h0 − s2·h1（通常の p）。Q を与えると双線形形式。"""
    _require_ordinary(pari, E, p)
    Em, pm, _ = to_min(pari, E, [P] + ([Q] if Q is not None else []))
    h = pari.ellpadicheight(Em, p, n, *pm)
    return h[0] - pari.ellpadics2(Em, p, n) * h[1]

def height_matrix(pari, E, p, n, pts):
    """正準な p 進高さの Gram 行列（通常の p）。"""
    _require_ordinary(pari, E, p)
    Em, pm, _ = to_min(pari, E, pts)
    F, G = pari.ellpadicheightmatrix(Em, p, n, pm)
    return F - pari.ellpadics2(Em, p, n) * G

def eta_component_given(pari, E, p, n, P):
    """与えたモデルの基底 (ω, η = xω) での D 値の高さ [f, g]（通常・超特異とも）。
    v = ellglobalred(E)[2] = [u, r, s, t]（与えたモデル → 簡約最小）として f = f_min − (r/u²)·g_min、g = g_min/u²
    （L-16 の正しい則。u = ±1 では A-44 の式 f_min − r·g。独立な σ 関数の計算と一致）。"""
    Em, pm, ch = to_min(pari, E, [P])
    h = pari.ellpadicheight(Em, p, n, pm[0])
    u2 = ch[0] ** 2
    return [h[0] - ch[1] / u2 * h[1], h[1] / u2]

def d_valued_height_matrix(pari, E, p, n, pts):
    """与えたモデルの基底 (ω, η) での D 値の高さの Gram 行列の組 [F, G]（h = F ω + G η、超特異の p でも使える）。"""
    Em, pm, ch = to_min(pari, E, pts)
    F, G = pari.ellpadicheightmatrix(Em, p, n, pm)
    u2 = ch[0] ** 2
    return [F - ch[1] / u2 * G, G / u2]
