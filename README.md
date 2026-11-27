# BSD予想 形式化プロジェクト

Lean 4 + Mathlib（rev `2a7a1fb`, toolchain `v4.37.0-rc1`）。

- `trackA/` 既存研究の延長（弱Mordell–Weil など）
- `trackB/` 非主流・具体計算ルート

ビルド: `lake exe cache get && lake build`

## 主な結果（公理は propext / Classical.choice / Quot.sound のみ）

- `BSDTrackA.bsdRank_E₃`, `bsdRank_E₁`, `bsdRank_E₃₆`: y²=x³−x, y²=x³+x（ランク0）, y²=x³−36x（ランク1）で BSD ランク部分。
- `BSDTrackA.ECN_analytic`: 奇数で平方因子なしの**すべての** n について、y²=x³−n²x の L級数が整関数に延び、Λ(2−s)=χ₄(n)J(2|n)Λ(s) を満たす。
- `BSDTrackA.bsdRank_ECN_iff`: p≡3 (mod 8) のすべての素数 p について、BSDRank(y²=x³−p²x) ⇔ L(1)≠0。
- `BSDTrackA.bsdRank_ECN_iff_of_root_number_neg`: p≡5,7 (mod 8) のすべての素数 p について、根数 −1 から L(1)=0、BSDRank ⇔ (L′(1)≠0 ∧ ランク=1)。
