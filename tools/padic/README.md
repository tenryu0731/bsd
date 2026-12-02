# tools/padic（L-15、2026-12-02）
PARI 2.19.1 の `ellpadicheight`・`ellpadics2`・`ellpadicregulator` は簡約最小モデルでは正しいが、
平行移動 x = x′ + r（第 1 成分が −2r·g ずれる）と尺度 u ≠ ±1 のモデルでは正準な p 進高さが変わる。
- `padic_safe.py`：簡約最小モデル（`ellglobalred(E)[2]`）に移してから呼ぶ関数（regulator・canonical_height・height_matrix・eta_component_given）。p 進高さは必ずこれを通す。
- `indep_sigma.gp`：PARI の高さを使わない独立な計算（形式群の σ 関数、u = 1 のモデル）。
- `test_model_invariance.py`：回帰試験（`python3 -I tools/padic/test_model_invariance.py`、数秒）。PARI の版を変えたら走らせる。生の PARI の不具合が直ると「生の PARI はずれる」の項が FAIL する。
