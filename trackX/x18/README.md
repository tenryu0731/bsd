# X-18：族の切断の p 進正則化子の零点の有理性（Schneider の反証試験）

- `x18_zeros.py F1|F2|F3|F4`：各通常の剰余円板で、100 個の小さい整数ファイバーの正準な p 進正則化子（簡約最小モデル）を Mahler 補間し、Z_p の根を求める（out/zeros_*.jsonl）。
- `x18_rational.py [F...]`：根ごとに近似指数 μ(M)、algdep（次数 ≤ 4）、ℚ(τ*) 上の切断の従属、最良近似のファイバーでの直接計算（out/rational_*.jsonl）。
- `x18_scan.py F 40 8`：τ = a/b（|a| ≤ 40、b ≤ 8）の直接計算（out/scan_*.jsonl）。
- `pari_model_dependence.py`：PARI 2.19.1 の ellpadicregulator が平行移動 x → x + r でずれることの再現（37a1）。
- 結果と判定：bsd-research/review/X-18-zeros.md（×、反例なし）。
