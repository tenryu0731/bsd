# A-43：Kato の z の像を H-26 の芽に載せる模型

- `kato_line_model.py`：H-26 の芽 (V, N, Q, U)（Ш の方向に Jordan 塊）に、Poitou–Tate の局所の生成元 w と H¹_Iw の底の直線 ℓ = N^{a−1}w を載せ、Rubin 型の式・「κ_∞ ∈ E(ℚ)⊗ℚ_p」・BKS の T^{r−1} 水準の非零を検査する（sympy、厳密計算、約 4 秒）。
- `kato_line_model.out`：出力。予測 P1〜P6 は外れ 0。
- 記録：bsd-research/log/A.md A460〜A462、review/A-43-kato-line.md。結論は ×（z は整数 s と直線 1 本だけを運び、Ш の方向の高さを縛らない）。
