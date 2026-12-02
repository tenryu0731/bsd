# A-44：超特異の p の族で D_p 値の正則化子の共通零点（数値、Lean なし）

族 F1：y² + xy + y = x³ + τx² − (1+τ)x、切断 (0,0), (1,0)、τ 奇数。pari 2.19.1（cypari2）。

- pencil.py：ellpadicheight から (D, C) = (det X, det(X+L) − det X) を組む（Reg_p ∝ Dω + Cη）。pari の h_η のモデル依存を簡約最小モデル経由で回避。
- pari_ss_model_dependence.py：超特異の ellpadicregulator・ellpadicheight の平行移動依存（389a1, p = 107）。
- cont3.py：h_η を与えたモデルに戻す符号を τ の連続性で決める。
- mahler.py：超特異の 17 円板で D・C の ℤ_p の零点と、D の零点での C。
- croots.py：C の零点での D。extra.py：自明な零点 τ = 0, −1 の近傍と Frobenius 行列の付値。
- nfcheck.py：ℚ(τ) 上の例外ファイバー（F1 では ζ_3）。alg_exc.py：ζ_3 が超特異の円板に入る p での (D, C)。
- 各 .out が出力。数値は証明ではない。独立検算なし（pari の高さに依存）。

結論は bsd-research/review/A-44-ss-family-zeros.md（共有フォルダ）。
