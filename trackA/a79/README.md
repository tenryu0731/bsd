# A-79：Ш 有限 ⇐ Φ_W²（数値の反証試験）

- `a79.py <curve> <pmax> <bsdmax> <out.jsonl>`：389a1・5077a1 の 5 ≤ p < pmax（良い通常、p ∤ ∏c）で、PARI の ellpadicregulator の付値、異常な p の点の像の指数 idx_p、正規化した T_p の付値 vT = v(Reg) − r + 2v(#Ẽ) − 2v(idx) を記録。p < bsdmax で ellpadicbsd の Ш の p 部分の付値も。
- `analyze.py`：集計（analyze.out）。
- 結果と補題：project files の bsd-research/review/A-79-sha-phiW2.md。数値は証明ではない（事前予測は log/A.md A821）。
