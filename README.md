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
- `BSDTrackA.ECN_even_analytic`: 奇数で平方因子なしのすべての m について、y²=x³−(2m)²x の L級数が整関数に延び、Λ(s)=(8m/2π)^s Γ(s) L(s)（導手 64m²）が Λ(2−s)=χ₄(m)Λ(s) を満たす。奇数の場合と合わせて、平方因子なしのすべての n で合同数曲線の L 関数の解析接続と関数等式が揃った。
- `BSDTrackA.bsdRank_ECN_two_iff`: p≡5 (mod 8) のすべての素数 p について、BSDRank(y²=x³−(2p)²x) ⇔ L(1)≠0。
- `BSDTrackA.LnE_one_eq_zero_of_mod_four`: m≡3 (mod 4) なら、根数 −1 から L(y²=x³−(2m)²x, 1)=0。
- `BSDTrackA.bsdRank_ECN_two_iff_of_root_number_neg`: p≡3 (mod 4) のすべての素数 p について、根数 −1 から L(1)=0、BSDRank(y²=x³−(2p)²x) ⇔ (L′(1)≠0 ∧ ランク=1)（Track B のランク ≤1 を使用）。
- `BSDTrackA.bsdRank_ECN_three`: **y²=x³−9x（導手 288、ランク0）で BSD ランク部分を無条件で証明**。核 G の正値性から L(1)≠0 を出した（`Family.Ln_one_ne_zero_of_re_pos`, `Family.Kn_re_lower`）。
- `BSDTrackA.bsdRank_E₂`: **y²=x³−4x（導手 64、ランク0）で BSD ランク部分を無条件で証明**（偶数族の核の正値性、`Family.LnE_one_ne_zero_of_re_pos`）。
- `BSDTrackA.bsdRank_ECN_eleven`, `bsdRank_ECN_19`, `bsdRank_ECN_10`, `bsdRank_ECN_26`: **y²=x³−n²x（n=11, 19, 10, 26、ランク0）で BSD ランク部分を無条件で証明**。∫₁^∞G を有限箱の格子和と尾の評価で下から抑え、有理数の証明書を `decide +kernel` で検証した（`Family.integral_lower`, `Family.tail_le`、生成器 `trackA/tools/gen_num.py`）。
- `BSDTrackA.bsdRank_ECN_43`, `_59`, `_67`, `_83`, `_58`, `_74`, `_106`, `_122`: 同じ証明書方式で、y²=x³−n²x（n=43, 59, 67, 83, 58, 74, 106, 122、導手は最大 238144）でも BSD ランク部分を無条件で証明した。箱を R=24〜40 に広げ、γ を最適化した。
