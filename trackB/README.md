# Track B: 非主流・具体計算ルート

## 証明済み（Lean 4 + Mathlib、sorry なし、標準3公理のみ）

| 定理 | 内容 | ファイル |
|---|---|---|
| `E₁_points`, `E₁_card` | y²=x³+x の有理点は O と (0,0) のみ（ちょうど2点） | `BsdB/RankZero.lean` |
| `E₁_freeRank`, `E₁_rank` | y²=x³+x の Mordell–Weil ランクは 0 | 同上 |
| `E₂_points`, `E₂_card`, `E₂_freeRank` | y²=x³−4x の有理点は O,(0,0),(±2,0) の4点、ランク0 | 同上 |
| `two_not_congruent` | 面積2の有理直角三角形は存在しない（2は合同数でない） | 同上 |
| `fermat_right_triangle` | a⁴−b⁴=c² の整数解は b=0 か c=0 のみ（フェルマーの直角三角形定理、Mathlib未収録） | `BsdB/RightTriangle.lean` |
| `E₃_points`, `E₃_card`, `E₃_freeRank` | y²=x³−x の有理点は O,(0,0),(±1,0) の4点、ランク0 | 同上 |
| `one_not_congruent` | 面積1の有理直角三角形は存在しない（1は合同数でない） | 同上 |
| `card_point_variableChange` | 変数変換で点の個数は不変 | `BsdB/LocalFactor.lean` |
| `localPolynomial_of_isUnit_Δ` | 判別式が単数の整モデルを持つ曲線について、Mathlib の L関数の局所多項式 = 1 − aT + qT²（a = q+1−#E(k)）。Mathlib が内部で選ぶ極小モデルに依存しないことも証明 | 同上 |
| `localPolynomial_Ecx_of_three_mod_four` | y²=x³+cx（c単数）で剰余体の位数 q≡3 (mod 4)、標数≠2 なら局所多項式 = 1+qT² | 同上 |
| `E₃_localPolynomial`, `E₁_localPolynomial` | ℚ 上の y²=x³−x, y²=x³+x について、Mathlib の `LFunction` が使う各有限素点での局所多項式が 1+qT²（q≡3 mod 4 の素点） | 同上 |
| `localPolynomial_Ecx_of_irreducible_two`, `E₃_localPolynomial_two` | 2 が素元となる素点（p=2）で y²=x³+cx（c単数）の局所多項式 = 1（加法的還元）。極小モデルの選び方に依らない | `BsdB/LocalFactorTwo.lean` |
| `E₃_localPolynomial_of_prime_three_mod_four`, `E₃_localPolynomial_of_prime_two`, `E₁_localPolynomial_of_prime_three_mod_four` | ℚ の素点 v（下にある素数 p）で、仮定なしに：p≡3 (mod 4) なら局所多項式 = 1+pT²、p=2 なら 1 | `BsdB/ResidueQ.lean` |
| `card_residueField`, `irreducible_placePrime` | ℚ_v の整数環の剰余体は位数 p、p は素元 | 同上 |
| `jacobsthal` | ヤコビスタール恒等式 φ(1)²+φ(b)²=4q（−1 が平方の有限体、b 非平方） | `BsdB/Jacobsthal.lean` |
| `eight_dvd_card` | −1 が平方なら y²=x³−x の点の数は 8 の倍数（ℤ/4×ℤ/2 が埋め込まれる） | `BsdB/EightDvd.lean` |
| `gauss_E₃` | **ガウスの公式**：p≡1 (mod 4) で #E(𝔽_p) = p+1−2(−1)^m a（p=a²+4m², a≡1 mod 4） | `BsdB/Gauss.lean` |
| `E₃_localPolynomial_of_prime_one_mod_four` | y²=x³−x の p≡1 (mod 4) での局所多項式 = 1 − 2(−1)^m a T + pT² | `BsdB/LocalFactorOne.lean` |
| `isMultiplicative_LFunction_E₃`, `LFunction_E₃_prime_pow`, `LFunction_E₃_eq_of` | Mathlib の `E₃.LFunction`（y²=x³−x）は乗法的で、p^k での値は p 上の局所べき級数の k 次係数。局所漸化式を満たす任意の乗法的 c と n≥1 で一致（Track A との接続定理） | `BsdB/LFunctionCoeff.lean` |
| `sum_sq_unique`, `LFunction_E₃_eq_of'` | 素数 p=a²+4m²（a≡1 mod 4）の表示は一意（a と |m| が決まる）。これにより接続定理の p≡1 条件を「ある一つの表示で成り立つ」に弱められる | `BsdB/SumSqUnique.lean` |
| `gauss_E₁`, `E₁_localPolynomial_of_prime_two`, `E₁_localPolynomial_of_prime_one_mod_four`, `LFunction_E₁_eq_of'` | y²=x³+x：p≡1 (mod 4) で #E(𝔽_p)=p+1−(2/p)·2(−1)^m a、全素点の局所因子、L関数の係数の接続定理。汎用版 `isMultiplicative_LFunction`・`LFunction_prime_pow` は任意の W/ℚ で成立 | `BsdB/E1Coeff.lean` |
| `E₃₆_rank`, `mwRank_E₃₆` | **y²=x³−36x のランクは 1**（完全2-降下。像はちょうど8類で、他の56類は符号か mod 9 で解のない2次曲線で排除） | `BsdB/Rank36.lean` |
| `localPolynomial_eq_one_of_val`, `c₄_ne_four_mul_unit` | 付値だけで加法的還元（局所因子1）を判定する汎用補題。2 が素元のとき c₄=4·単数 となる整モデルは存在しない | `BsdB/LocalFactorBad.lean` |
| `gauss_E₃₆`, `E₃₆_localPolynomial_of_prime_*`, `LFunction_E₃₆_eq_of'` | y²=x³−36x の全素点の局所因子（p=2,3 で 1）、点の数（(3/p) は平方剰余の相互法則で決定）、L関数の係数の接続定理 | `BsdB/E36Coeff.lean` |
| `no_conic_mod_rat`, `sqfree_part_N`, `even_val_x_n`, `sign_contra_n` | 合同数曲線 y²=x³−n²x の降下で使う汎用部品（任意の法 m で解のない2次曲線、平方因子分解、符号） | `BsdB/ConicMod.lean`, `BsdB/CNDescent.lean` |
| `E₂₅_rank`, `mwRank_E₂₅` | **y²=x³−25x のランクは 1**（生成器 `tools/gen_rank.py` が出力。56類を符号と mod 8 / mod 16 の2次曲線で排除） | `BsdB/Rank25.lean` |
| `gauss_E₂₅`, `E₂₅_localPolynomial_of_prime_*`, `LFunction_E₂₅_eq_of'` | y²=x³−25x の全素点の局所因子（p=2,5 で 1）、(5/p) を相互法則で決定、L関数係数の接続定理 | `BsdB/E25Coeff.lean` |
| `ECN n`, `gauss_ECN`, `ECN_localPolynomial_of_*`, `LFunction_ECN_eq_of` | **平方因子のない任意の n** で合同数曲線 y²=x³−n²x の全素点の局所因子（p∣2n で 1、p≡3 mod 4 で 1+pT²、p≡1 mod 4 で係数 (n/p)·2(−1)^m a）と L関数係数の接続定理 | `BsdB/CNCoeff.lean` |
| `ECN_rank_zero_of_prime_three_mod_eight`, `mwRank_ECN_of_prime_three_mod_eight` | **p≡3 (mod 8) の全ての素数 p で y²=x³−p²x のランクは 0**（Genocchi の定理のランク版。p を記号のまま2-降下し、60類を符号・mod 16 の2次曲線・mod 8 の2次曲線の連立で排除。係数は p mod 16 ∈ {3,11} にしか依らないので decide で閉じる。場合分けは `tools/gen_fam.py` が生成） | `BsdB/RankPrime.lean` |
| `ECN_rank_le_one_of_prime_five_mod_eight`, `ECN_rank_le_one_of_prime_seven_mod_eight` | **p≡5, 7 (mod 8) の全ての素数 p で y²=x³−p²x のランクは 1 以下**（同じ記号的2-降下。像は8類に収まる。生成器 `tools/gen_fam57.py`） | `BsdB/RankPrime57.lean` |
| `ECN_two_mul_rank_zero_of_prime_five_mod_eight` | **p≡5 (mod 8) の全ての素数 p で y²=x³−(2p)²x のランクは 0**（n=2p の記号的2-降下。像は6元以下の集合に入る部分群なので位数4。生成器 `tools/gen_fam2p.py`） | `BsdB/RankTwoP.lean` |
| `ECN_two_mul_rank_le_one_of_prime_three_mod_eight`, `..._seven_mod_eight` | **p≡3, 7 (mod 8) の全ての素数 p で y²=x³−(2p)²x のランクは 1 以下**（生成器 `tools/gen_fam2p37.py`） | `BsdB/RankTwoP37.lean` |
| `exists_sq_add_two_sq`, `sq_add_two_sq_unique` | p≡3 (mod 8) の素数は p=a²+2b² と書け（Thue の鳩の巣論法）、表し方は符号を除き一意 | `BsdB/Tunnell.lean` |
| `tunnellA_ne_two_mul_tunnellB` | **p≡3 (mod 8) の全ての素数で Tunnell の数 A(p)=#{x²+2y²+8z²=p} と B(p)=#{x²+2y²+32z²=p} について A(p)−2B(p)≡4 (mod 8)、特に A(p)≠2B(p)** | `BsdB/Tunnell.lean` |
| `TunnellCriterion`, `bsdRank_ECN_of_tunnell` | Tunnell の定理の「L(E_n,1)=0 ⇒ A(n)=2B(n)」を**仮定として**（公理ではない）置けば、p≡3 (mod 8) の全素数で BSD ランク部分が成り立つ | `BsdB/TunnellBSD.lean` |
| `av_root_eq_of_slope` | 非アルキメデス絶対値での「ニュートン多角形が単一勾配なら全ての根の大きさは一定」 | `BsdB/NewtonSlope.lean` |
| `av_sub_i_pow_four_of_preΨ'_3/5/7` | **Zhao 法の鍵補題の m=3,5,7 の場合**：y²=x³−x の m 等分多項式（Mathlib の `preΨ'`）の任意の根 x と、2 の上にある任意の非アルキメデス絶対値で \|x−i\|⁴=\|2\|³（v₂(x−i)=3/4） | `BsdB/ZhaoOdd.lean`（`tools/gen_zhao.py` で生成） |
| `av_eq_one_of_periodic`, `av_sub_i_pow_four_of_periodic` | 虚数乗法 [1+i] の x 座標写像 φ(x)=−i(x²−1)/(2x) の周期点（0 以外）は \|x\|=1 かつ \|x−i\|⁴=\|2\|³（\|x\|≠1 なら φ で大きさが単調増加して周期に矛盾） | `BsdB/ZhaoPhi.lean` |
| `iota`, `psi_four`, `av_sub_i_pow_four_of_odd_order` | **Zhao の鍵補題（全ての奇数位数）**：y²=x³−x 上の [i](x,y)=(−x,iy) を点の群の準同型として構成し、[1+i]⁴=−4 から奇数位数点の x 座標が φ の周期点であることを示した。結論：2≠0 の体と \|2\|<1 の任意の超距離絶対値で、奇数位数の任意の点 (x,y) について \|x−i\|⁴=\|2\|³ | `BsdB/ZhaoCM.lean` |
| `odd_order_valuations` | **Birch–Swinnerton-Dyer の Lemma 5（Nomoto の Lemma 3.1）を全ての奇数位数点で**：v₂(℘)=0, v₂(℘∓1)=1/2, v₂(℘²−1)=1, v₂(℘²+1)=3/2, v₂(℘²∓2℘−1)=7/4, v₂(℘′)=3/2（Zhao 型 L 値公式の各項の 2 進評価に使う値の一式） | `BsdB/ZhaoVal.lean` |
| `isAlgebraic_of_odd_order`, `exists_two_adic_av` | ℂ から 2 進評価への橋渡し：標数 0 の体で y²=x³−x の奇数位数点の座標は ℚ 上代数的（φ の周期点は、ℚ̄₂ で 1/2 が無限遠へ逃げることから非零多項式の根）。代数的数の集合 S が生成する体 ℚ(S) は ℚ̄₂ に埋め込めるので、\|2\|=1/2 の超距離絶対値を持つ | `BsdB/ZhaoAlgebraic.lean` |
| `periodic_valuations`, `odd_order_two_adic` | 付値一式を「φ の偶数周期点」だけから導く形に一般化し、単射環準同型で周期性を移す。結論：標数 0 の体（例: ℂ）上の奇数位数点 (x,y) と、i, x を含む代数的数の任意の集合 S について、ℚ(S) に \|2\|=1/2 の超距離絶対値があり、x は BSD Lemma 5 の付値一式を満たす | `BsdB/ZhaoTransfer.lean` |
| `periodic_two_adic`, `xw_two_adic` | **ℂ 上の ℘ 等分値から 2 進付値一式まで接続完了**：Track A の `xw_periodic`（格子 ℤ[i] の奇数等分点で正規化 ℘ 値が φ の周期点）と合わせ、奇数 Δ と Δz∈L, z∉L について xw z は代数的で、ℚ(S) 上の 2 進絶対値で BSD Lemma 5 の付値一式を満たす | `BsdB/ZhaoPeriodic.lean`, `BsdB/ZhaoLattice.lean` |
| `preΨ'_eval_deriv_i`, `preΨ'_deriv_i_of_odd`, `sum_roots_inv_sub_i` | **和の打ち消し公式（自明指標）**：y²=x³−x の除算多項式 ψ̃_n の x=i での値・微分を全 n で閉じた形に決定（EDS 漸化式で強帰納法）。系として奇数 m で Σ_{ψ̃_m(x)=0} 1/(x−i) = i·m·⌊(m+1)/4⌋（m≡±3 mod 8 で 2 進単数） | `BsdB/ZhaoCancel.lean`, `tools/gen_cancel.py` |
| `sum_roots_inv_sq_add_one`, `av_twisted_sum_eq_one`, `twisted_sum_ne_zero` | **指標付き和の非零性（代数的核心）**：m≡3 mod 8 で ψ̃_m の根を M+N+(−N) に分け、各根が |x−i|⁴=|2|³ を満たすなら、Σ_M 1/(x²+1) − Σ_{N+(−N)} 1/(x²+1) は 2 進単数（よって ≠0）。数値的には素数 p≡3 mod 8 で L(E_p,1)/Ω_p = (1/2√p)Σχ(u)/(x(u)²+1)（B33） | `BsdB/ZhaoTwist.lean` |
| `no_pair_mod_rat` | 変数を共有する2本の2次曲線の連立に、法 m の障害で有理点がないことを示す（単独の2次曲線では排除できない類用） | `BsdB/ConicMod.lean` |
| `card_points`, `card_points_zmod`, `card_points_c` | 位数 q≡3 (mod 4) の有限体上で y²=x³+x の点の数は q+1（a_p=0） | `BsdB/PointCount.lean` |

## 健全性チェック
- 命題の一致: 曲線・点群・ランクはすべて Mathlib の `WeierstrassCurve` / `Affine.Point` / `AddCommGroup.freeRank` / `Module.rank` をそのまま使用。独自定義は曲線の係数指定のみ。
- 仮定の利用: 各仮定は証明中で使用（`ringChar F ≠ 2` は楕円性、`#F % 4 = 3` は χ(−1)=−1）。
- 結論の強さ: 点集合を「完全に」決定（包含の片側ではない）。
- 公理: `lake env lean trackB/Axioms.lean` で `propext, Classical.choice, Quot.sound` のみ。`sorry`/`native_decide`/独自 axiom なし。

## まだ示していないこと（正直な範囲）
- BSD 本体には未到達。L(E,1)≠0 側は Mathlib の L関数が形式的ディリクレ級数のみ（解析接続なし）のため述べられない。
- 剰余体に関する仮定は `ResidueQ.lean` で外した（Mathlib の ℤ_[p] ≃ 完備化整数環 と ResidueField ℤ_[p] ≃ ZMod p を使用）。
- これで y²=x³−x の全素点の局所因子が決定済み。ただし p≡1 mod 4 の (a,m) は存在形で、表示 p=a²+4m² の一意性は未証明。
