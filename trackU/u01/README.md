# U-01（P12）：Ferri–Johnston 定理 6.5 の p | t の制限

f_t = x³ − t²x − 1 の 3 次体 K_t（t = 2..7）で、Buchmann–Sands の m = 2 の判定（基本単数の Fermat 商の mod p の独立）と、
正規化した p 進正則化子の付値 v_p(R̃_p) を計算する反証試験（スクリプトだけ、Lean なし）。

- `fermat_test.py [PMAX]`：Fermat 商の階数（p | t は陽性対照）。
- `val_test.py [PMAX] [M]`：p 進対数の 2×2 小行列式の付値（精度 p^M）。
- 依存：cypari2（PARI 2.19）。結果は .out。詳細は共有フォルダの review/U-01-ferri-johnston.md と log/U.md。
