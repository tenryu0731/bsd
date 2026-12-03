# I-30：原理 5 の反証模型（数値の反証試験）

- i30_torus.py：実 2 次体 K = ℚ(√d)（h = 1）で、P ∈ E(ℚ) と Q′ ∈ E(K)^−（E^d(ℚ) の像）の Arakelov トーラス値の片 I(P,Q′) = ¼φ(a(P+Q′) − a(P−Q′))（φ は Pic^(O_K)⁰⊗ℚ = ℝ/ℚ·log ε の座標）を計算する。
- 予測（計算前）：(T1) 双線形性の差は ℚ·log ε、(T2) E(ℚ)×E(ℚ) で 0、(T3) 小係数の関係なし。結果は i30_torus.out（全て当たり）。
- 必要：cypari2（PARI 2.19.1）。elldata は不要。実行 `python3 i30_torus.py`（数分）。
- 解説：project の bsd-research/review/I-30-local-decomposition.md。
