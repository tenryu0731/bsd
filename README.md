# BSD予想 形式化プロジェクト

Lean 4 + Mathlib（rev `5dc1db3`, toolchain `v4.37.0-rc1`）。

- `trackA/` 既存研究の延長（弱Mordell–Weil など）
- `trackB/` 非主流・具体計算ルート
- `experimental/` 仮定付き実験区画（ライブラリ `BsdExp`）。未証明の予想を定理の前提として使ってよい。本線から import しない。規則は `experimental/README.md`。**ここの結果は本線の成果ではない**（下の「主な結果」には載せない）
- `tools/` 公理検査（`AxiomScan.lean`, `check_axioms.sh`, `axiom-targets.txt`, `experimental-targets.txt`, `check_isolation.sh`）

ビルド: `lake exe cache get && lake build`、公理検査: `bash tools/check_axioms.sh`。
GitHub Actions（`.github/workflows/build.yml`）が PR と main への push ごとに両方を実行する。

## 健全性

- 公理：`tools/AxiomScan.lean` が BSDTrackA・BsdB・BsdExp の**全宣言**を走査し、propext / Classical.choice / Quot.sound 以外（`sorryAx`、`native_decide` の `Lean.ofReduceBool`、自前の `axiom`）があれば失敗する。`tools/axiom-targets.txt` の公開定理が存在することも確かめる。
- 最終目標の型：`BSDTrackA.BSDRank W`（`trackA/BSDTrackA/Statement.lean`）。L 級数の**整関数**への接続があり、`s=1` での零点の位数が Mordell–Weil ランク `Module.finrank ℤ W(ℚ)` に等しい。
- 外部の標準命題との照合（`trackA/BSDTrackA/FormalConjecturesCompat.lean`）：formal-conjectures の `WeakBSD`（有理型接続版、クレイ問題 `WeierstrassCurve.Affine.Rat.weakBSD` の型）を逐語的に写し、
  - `BSDTrackA.bsdRank_iff`：`BSDRank W ⇔（W の L 級数の整関数への接続が存在）∧ WeakBSD W`。`BSDRank` は弱めた命題ではなく、WeakBSD に解析版の Hasse–Weil 予想（ℚ 上はモジュラー性から既知、未形式化）を足したもの。
  - `BSDTrackA.weakBSD_of_bsdConjecture`：`BSDConjecture`（全楕円曲線で `BSDRank`）からクレイ問題の型 `∀ E : Affine ℚ, E.IsElliptic → WeakBSD E` が従う。
  - 下の無条件の各曲線について `weakBSD_E₃` などで WeakBSD そのものを導いた。
- 既知の注意点：Mathlib の `LSeries` は `tsum` で、級数が収束しない点では 0 になる。Re s > 3/2 での絶対収束（Hasse の評価から従う）はこのリポジトリでは形式化していない。formal-conjectures の命題も同じ形なので、照合には影響しない。

区分：**無条件**＝未解決の仮定なし。**同値**＝無条件だが BSDRank を解析的な条件（L(1)≠0 など）と同値にしたもの。**帰着**＝未解決予想か BSD と同程度の仮定が残るもの（既存範囲を超えたとは言わない）。

## 主な結果（公理は propext / Classical.choice / Quot.sound のみ）

### 無条件（個別の曲線。いずれも既存範囲内：解析的ランク ≤1、または文献で既知の個別のランク 2 曲線）
- `BSDTrackA.bsdRank_E₃`, `bsdRank_E₁`, `bsdRank_E₃₆`: y²=x³−x, y²=x³+x（ランク0）, y²=x³−36x（ランク1）で BSD ランク部分。
- `BSDTrackA.bsdRank_ECN_three`: y²=x³−9x（導手 288、ランク0）。核 G の正値性から L(1)≠0（`Family.Ln_one_ne_zero_of_re_pos`, `Family.Kn_re_lower`）。
- `BSDTrackA.bsdRank_E₂`: y²=x³−4x（導手 64、ランク0）（偶数族の核の正値性、`Family.LnE_one_ne_zero_of_re_pos`）。
- `BSDTrackA.bsdRank_ECN_eleven`, `bsdRank_ECN_19`, `bsdRank_ECN_10`, `bsdRank_ECN_26`: y²=x³−n²x（n=11, 19, 10, 26、ランク0）。∫₁^∞G を有限箱の格子和と尾の評価で下から抑え、有理数の証明書を `decide +kernel` で検証（`Family.integral_lower`, `Family.tail_le`、生成器 `trackA/tools/gen_num.py`）。
- `BSDTrackA.bsdRank_ECN_43`, `_59`, `_67`, `_83`, `_58`, `_74`, `_106`, `_122`: 同じ証明書方式で n=43, 59, 67, 83, 58, 74, 106, 122（導手は最大 238144）。
- `BSDTrackA.bsdRank_ECN_41`: y²=x³−41²x（導手 53792、ランク2）で ord_{s=1} L = 2 = ランク。`bsdRank_ECN41_iff_L_one` に `Vanish41.Ln41_one_eq_zero`（L(1)=0）を入れたもの。L(1)=0 は「全共役の絶対値が等しい代数的整数」と数値上界 |∫₁^∞ Re G₄₁| ≤ 10⁻¹⁰ から示し、Tunnell の公式・Waldspurger・志村の相互法則は使わない（`WEstar`, `WIntegral`, `WSum`, `WGalois`, `WNum`, `BSD41Vanish`）。**既存範囲は超えていない**：個別の曲線で、値 L(1)=0 とランク 2 は文献で既知。新しいのは形式的証明であることだけ。
- 上の全曲線で formal-conjectures の `WeakBSD`（`BSDTrackA.weakBSD_E₃`, …, `weakBSD_ECN_122`, `weakBSD_ECN_41`）。

### 無条件（族の解析接続と一般定理）
- `BSDTrackA.mordellWeil_rat`, `mordellWeil_numberField`: Mordell–Weil の定理（ℚ 上と任意の数体上）。
- `BSDTrackA.ECN_analytic`: 奇数で平方因子なしの**すべての** n について、y²=x³−n²x の L 級数が整関数に延び、Λ(2−s)=χ₄(n)J(2|n)Λ(s)。
- `BSDTrackA.ECN_even_analytic`: 奇数で平方因子なしのすべての m について、y²=x³−(2m)²x の L 級数が整関数に延び、関数等式 Λ(2−s)=χ₄(m)Λ(s)（導手 64m²）。奇数の場合と合わせて、平方因子なしのすべての n で合同数曲線の解析接続と関数等式が揃った。
- `BSDTrackA.LnE_one_eq_zero_of_mod_four`: m≡3 (mod 4) なら、根数 −1 から L(y²=x³−(2m)²x, 1)=0。

### 同値（無条件の定理だが、BSDRank を解析的な条件に言い換えたもの）
- `BSDTrackA.bsdRank_ECN_iff`: p≡3 (mod 8) の素数 p で、BSDRank(y²=x³−p²x) ⇔ L(1)≠0。
- `BSDTrackA.bsdRank_ECN_iff_of_root_number_neg`: p≡5,7 (mod 8) の素数 p で、L(1)=0 で、BSDRank ⇔ (L′(1)≠0 ∧ ランク=1)。
- `BSDTrackA.bsdRank_ECN_two_iff`: p≡5 (mod 8) の素数 p で、BSDRank(y²=x³−(2p)²x) ⇔ L(1)≠0。
- `BSDTrackA.bsdRank_ECN_two_iff_of_root_number_neg`: p≡3 (mod 4) の素数 p で、BSDRank(y²=x³−(2p)²x) ⇔ (L′(1)≠0 ∧ ランク=1)（Track B のランク ≤1 を使用）。
- `BSDTrackA.bsdRank_ECN41_iff_L_one`: y²=x³−41²x（ランク2）で、BSDRank ⇔ L(1)=0。

### 帰着（条件付き。未解決の仮定が残る）
| 定理 | 主張 | 残る仮定の強さ |
|---|---|---|
| `BSDTrackA.bsdRank_of_positive_realization`, `bsdRank_of_selfAdjoint_realization`（PolarizedGlobal） | 偏極された実現 φ があり、(a) 整関数への接続、(b) 位数＝φ の固有値の重複度、(c) 固有空間の次元＝MW ランク なら BSDRank | (a) 既知（モジュラー性、未形式化）、(b)(c) BSD と同程度 |
| `BSDTrackA.bsdRank_of_global_realization`, `_rat`, `bsd_and_sha_of_global_data`（ConditionalGlobal） | 上と同様の実現と Bockstein 上の非等方的な対から BSDRank。整数ペンシルの仮定を足すと、抽象的な捩れ群 Sha の有限性と位数の整除も出る（Mathlib に Ш の定義はないので、Sha は本物の Ш ではない） | 同上 |
| `BsdB.Capstone.rank_eq_ord_iff_bockstein`, `rank_eq_ord_of_anisotropic` | 線形代数の定理（それ自体は無条件）：固有値の幾何的重複度＝代数的重複度 ⇔ Bockstein が全単射。上の帰着の核 | BSD への適用には実現の存在が要り、それが BSD と同程度 |
| `BSDTrackA.bsdRank_of_selmer_bound`, `bsdRank_of_selmer2_bound` | 位数 r、r 個の独立な点、Selmer 群の上界から BSDRank | 上界と点の存在は個別には計算可能、一般には未解決 |
| `BSDTrackA.bsdRank_of_rank_two_of_order_le_three` | ランク2、位数 ≤3、パリティ、Gross–Zagier–Kolyvagin 型の仮定から BSDRank | GZK は既知（未形式化）、パリティは未解決（一般） |
| `BSDTrackA.bsdRank_ECN_iff_of_tunnell`, `bsdRank_ECN41_of_tunnell` | Tunnell の逆（`TunnellConverse`）から n=41 などで BSDRank | Tunnell の逆は BSD と同程度 |
| `BSDTrackA.bsdRank_ECN_of_order` | 根数・高階導関数の積分の非零・ランクから BSDRank | 積分の非零は個別に検証可能、一般には未解決 |

### 不可能性（実現による方法の限界）
- `BSDTrackA.mwRank_le_one_of_cyclic_realization`, `mwRank_le_of_generated_realization`: 巡回的（k 個で生成）な実現ではランク ≤1（≤k）しか出ない。
