# tools/padic（L-15・L-16、2026-12-02）
PARI 2.19.1 の `ellpadicheight`・`ellpadics2`・`ellpadicregulator` は簡約最小モデルでは正しい（通常の p は L-15、超特異の p は L-16 で独立に確認）。
非最小モデルでは誤る。正しい則（x = u²x′ + r）は f′ = f + r·g、g′ = u²·g、s2′ = (s2 + r)/u²。PARI の生の値は、E に保持された
v = ellglobalred(E)[2] で f = (f_min + r_v·g)/u_v、g = u_v·g。ellglobalred か ellpadic* を呼んだ E を ellchangecurve で u < 0 に移すと
v を引き継いで符号が反転する（同じモデルでも履歴で値が変わる）。
- `padic_safe.py`：簡約最小モデル（`ellglobalred(E)[2]`）に移してから呼ぶ関数（regulator・canonical_height・height_matrix・eta_component_given・d_valued_height_matrix）。p 進高さは必ずこれを通す。超特異の p では regulator（D 値、基底 (ω, φω) の座標）と d_valued_height_matrix を使う。
- `indep_sigma.gp`：PARI の高さを使わない独立な計算（形式群の σ 関数、与えたモデルの上で。点は u の素因子でも還元の核に入れる）。
- `katz_frob.gp`：PARI の Kedlaya を使わない Frobenius（形式群の Dieudonné 加群、Katz の方法、超特異の p だけ、精度は約 p^{k/2}）。
- `test_model_invariance.py`：回帰試験（`python3 -I tools/padic/test_model_invariance.py`、約 15 秒、119 項目）。PARI の版を変えたら走らせる。生の PARI の不具合が直ると「生の PARI は…」の項が FAIL して知らせる。
