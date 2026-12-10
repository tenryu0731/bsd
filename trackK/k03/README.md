# K-03：2 次ひねりの 2-Selmer の包含と分離の式（PARI/cypari2）

- `k03_twist.py LMAX OUT a,b ...`：E: y² = x(x−a)(x−b)（ellrank で r = R・s = 0 のもの）と素数ひねり E_ℓ（ℓ ≡ 1 mod 8、N の奇素因子で平方剰余）の dim Sel_2 を比べる。
- `k03_composite.py LMAX TRIALS OUT a,b ...`（環境変数 K03_SEED）：d = ℓ₁⋯ℓ_k（k = 2〜4）で dim Sel_2(E_d) = dim Sel_2(E) + 2 dim V_d（V_d は対角つき Rédei 型行列の核）を照合する。
- dim Sel_2 は ellrank の [r,R,s,L] から 2 + R + s と読む（全 2 ねじれ）。
- 結果と解釈はプロジェクトの bsd-research/review/K-03-twist-average.md。
