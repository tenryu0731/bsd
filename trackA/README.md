# Track A — conventional route

Goal: build toward BSD in Lean 4 + Mathlib along the established path
(Mordell–Weil → L-functions → Gross–Zagier/Kolyvagin/Euler systems/Iwasawa theory).

## Proved (no `sorry`, axioms = `propext`, `Classical.choice`, `Quot.sound`)

**Headline: `BSDTrackA.bsdRank_E₃ : BSDRank BsdB.E₃`** — the rank part of BSD for
`y² = x³ - x` (conductor 32). The statement uses Mathlib's `WeierstrassCurve.LSeries` (Euler
product of Mathlib's local factors at all primes) unchanged. The proof: an entire `Lk` agrees with
it for `Re s > 3/2`, `ord_{s=1} Lk = 0`, and `rank E(ℚ) = 0`. Joint work with Track B (rank 0,
local factors, the `LFunction` coefficient interface).

**Rank 1: `BSDTrackA.bsdRank_E₃₆ : BSDRank BsdB.E₃₆`** for `y² = x³ - 36x` (conductor 576), whose
Mordell–Weil rank is 1. The kernel `G₆ = -P + 9Q - 6R + 2S` (four rescaled products of `thA`,
`thD`) has root number `-1`, so `L(1) = 0`; `L'(1) = (2π/24) · 2∫_1^∞ G₆(x) log x dx > 0` by explicit
theta tail bounds (`G₆ x ≥ E - 7E⁵`, `E = e^{-πx/12}`), so `ord_{s=1} L = 1`. Coefficients
`(n/3) · χ₈ n · cfun n`. Track B: rank 1 by complete 2-descent and the `LFunction` interface
(`CM576FE.lean`, `CM576Deriv.lean`, `CM576Pos.lean`, `CM576Coeff.lean`, `BSD576.lean`).

**Also: `BSDTrackA.bsdRank_E₁ : BSDRank BsdB.E₁`** for `y² = x³ + x` (conductor 64). Kernel
`thA (2t) · thD (8t)` with Jacobi's self-dual theta `thD`; coefficients `χ₈ n · cfun n`, obtained
from the level-32 lattice sum by the sign flip `(p, q) ↦ ((-1)^{q/2} p, q)`
(`CM64FE.lean`, `CM64Coeff.lean`, `BSD64.lean`).

| Theorem | Statement |
|---|---|
| `BSDTrackA.mordellWeil_rat` | **Mordell–Weil theorem over ℚ**: for every `W : WeierstrassCurve ℚ` with `[W.IsElliptic]`, `AddGroup.FG W.toAffine.Point`. |
| `BSDTrackA.mordellWeil_numberField` | **Mordell–Weil over any number field `K`**: `AddGroup.FG W.toAffine.Point` for every elliptic `W/K`. |
| `BSDTrackA.NF.mordellWeil`, `NF.finiteIndex_two` | MW and weak MW over a number field when the 2-division polynomial splits (`IsRoots`). |
| `BSDTrackA.NF.finite_sqClass` | Finiteness of `K(S,2)`: square classes of `a ∈ Kˣ` with even valuation outside a finite `S` (class group finiteness + Dirichlet unit theorem). |
| `BSDTrackA.mordellWeil`, `finiteIndex_two` | Elementary `p`-adic version over ℚ for curves with full rational 2-torsion. |
| `BSDTrackA.deltaPt_add`, `ker_descentHom_le` | Complete 2-descent over any field with `2 ≠ 0`, any Weierstrass equation with split 2-division polynomial: `δₑ` is a homomorphism to `Fˣ/(Fˣ)²`, and `ker (δ_{e₁}, δ_{e₂}) ⊆ 2·W(F)` (explicit halving formula). |
| `BSDTrackA.index_two_eq` | For any finitely generated abelian group `G`: `[G : 2G] = 2^rank(G) · #G[2]`. |
| `BSDTrackA.two_pow_rank_add_two`, `card_ker_two`, `ker_descentHom_eq` | Over a number field with full 2-torsion: `#W(K)[2] = 4`, `ker (δ_{e₁}, δ_{e₂}) = 2W(K)`, hence `2^(rank W(K) + 2) = #image(δ_{e₁}, δ_{e₂})` exactly. |
| `BSDTrackA.rank_le_of_range_subset` | Rank upper bound: if the descent image lies in a finite set `A`, then `2^(rank+2) ≤ #A`. |

Ingredients from Mathlib (5dc1db3): Weierstrass curves and group law, base change of points,
naive height, approximate parallelogram law, Northcott property for number fields,
`AddCommGroup.fg_of_descent'`, fractional ideals / `count`, class group finiteness,
Dirichlet's unit theorem, splitting fields, Vieta for cubics.

## Files
- `BSDTrackA/SqClass.lean` — `Fˣ/(Fˣ)²`.
- `BSDTrackA/TwoDescent.lean` — algebraic 2-descent (any field, `2 ≠ 0`).
- `BSDTrackA/RatDescent.lean` — `p`-adic version over ℚ (full 2-torsion).
- `BSDTrackA/NFArith.lean` — `v`-adic valuations on number fields, finiteness of `K(S,2)`.
- `BSDTrackA/NFDescent.lean` — weak MW and MW over number fields (full 2-torsion).
- `BSDTrackA/MordellWeil.lean` — MW for all elliptic curves over ℚ / number fields (splitting field).
- `BSDTrackA/RankFormula.lean` — `[G:2G] = 2^rank·#G[2]`.
- `BSDTrackA/RankDescent.lean` — rank read off from the 2-descent image.
- `BSDTrackA/CM32Theta.lean`, `CM32Product.lean`, `CM32Pos.lean`, `CM32FE.lean` — theta functions on the imaginary axis, Fricke functional equation, positivity, entire `Lk` with `Lk 1 ≠ 0`.
- `BSDTrackA/CM32Dirichlet.lean`, `CM32Gauss.lean`, `CM32Hecke.lean`, `CM32Coeff.lean` — `Lk` as a Dirichlet series, Hecke character sum over primary Gaussian integers (multiplicativity, prime-power recursions).
- `BSDTrackA/BSD32.lean` — `bsdRank_E₃`.
- `BSDTrackA/Statement.lean` — `mwRank`, `BSDRank`, `BSDConjecture` (rank part of BSD, stated with Mathlib's `WeierstrassCurve.LSeries`; **not proved**).
- `BSDTrackA/Examples.lean` — `y² = x³ - x`, LMFDB 15.a1.
- `BSDTrackA/ZhaoSplit.lean` — Zhao 路線 1段目: `Λn_eq_sum_classes`（全 `s` で `Λn` を (ℤ/4n)² の剰余類ごとの整関数 `Zc` の有限和に分解）, `Ln_one_eq_sum_classes`（`L(E_n,1) = (π/4n) Σ_p Ψn(p) Zc_p(1)`）, `hasSum_Zc`（`Re s > 3/2` で `Zc_p` = 部分 Epstein ゼータ `Σ_{y≡p} y₁/|y|^{2s}`）, `Zc_one_eq_Zd_one`（中心で双対値と一致）.
- `BSDTrackA/ZhaoWeierstrass.lean` — Mathlib の Weierstrass ℘ をガウス格子 ℤ[i] に適用: `g₃_eq`（g₃ = 0）, `g₂_ne_zero`（G₄(ℤ[i]) の実部 > 0 を有限箱＋尾の評価で証明）, `weierstrass_point_equation`（(℘/c, ℘′/(2cv)) が y² = x³ − x 上の点、c² = g₂/4, v² = c）.
- `BSDTrackA/ZhaoMulI.lean` — ℤ[i] 上の虚数乗法 [1+i] を解析的に: `wp_mul_wp_hh`（℘(z+h)℘(z)=C, h=(1+i)/2）, `Ch_ne_zero`（一致の定理）, `wp_one_add_I'`（℘((1+i)z) = (℘(z)+C/℘(z))/(2i)）, `xw_periodic`（Δ 奇数の Δ 等分点 z ∉ L で、x=℘/c（c²=−C）は φ(x) = −i(x²−1)/(2x) の周期 8φ(Δ) の周期点、x≠0）。すべて楕円関数＋Liouville（Mathlib の relation_eq_zero と同型の議論）.
- `BSDTrackA/ZhaoZeta.lean`, `ZhaoZetaAdd.lean` — 任意の PeriodPair 上の Weierstrass ζ（Mathlib には未収録）: `deriv_zeta`（ζ′ = −℘）, `zeta_eq_zeta0`（ζ = ζ₀ + 1/z）, `zeta_add_coe`（擬周期性）, `zeta_add_theorem`（(ζ(a+b)−ζ(a)−ζ(b))(℘(a)−℘(b)) = (℘′(a)−℘′(b))/2）.
- `BSDTrackA/ZhaoBessel.lean`, `ZhaoKronecker.lean` — Kronecker 段1: `integral_bessel`（∫x^{-3/2}e^{-A/x-Bx} = √(π/A)e^{-2√(AB)}）, `integral_oddKernel_mul_exp`（∫oddKernel a·e^{-πc²x} = Re cot(π(a+ic))、a∉ℤ）, `Zc_one_eq_integral` と `hasSum_oddEven`（Zc(a,b)(1) = Σ_m Re cot(π(a+i(m+b)))）.
- `BSDTrackA/ZhaoCotZeta.lean`, `ZhaoLZeta.lean` — Kronecker 段2: `zeta_eq_pi_E`（ℤ[i] の ζ(z) = πE(z) + πz、E は cot の和）, `Zc_one_eq_zeta`（Zc(a,b)(1) = (Re ζ(a+bi) − πa)/π）, `Ln_one_eq_sum_zeta`（L(E_n,1) を ζ の 4n 等分値の有限和で表示）.
- `BSDTrackA/ConditionalGlobal.lean` — 任意ランクの条件付き定理（A95）: `bsdRank_of_global_realization`（L の位数 = φ の固有値の代数的重複度、幾何的重複度 = MW 階数、Bockstein 上の非等方ペアリング ⇒ `BSDRank W`。Track B の Capstone 経由）, `bsd_and_sha_of_global_data`（さらに大域整 Pencil ⇒ 抽象的な Ш が有限で #Ш ∣ |c_m|）。仮定を満たす対象の構成は未解決（O2）.
- `BSDTrackA/CyclicNoGo.lean` — 巡回的な実現の否定結果（A98）: `finrank_ker_le_one_of_cyclic`（巡回ベクトルをもつ φ の固有空間は 1 次元以下）, `mwRank_le_one_of_cyclic_realization`（Connes–Meyer 型の単一 Jordan 細胞の実現では仮定 (b) から `mwRank W ≤ 1`。ランク ≥2 には使えない）.
- `BSDTrackA/PolarizedGlobal.lean` — 偏極つき大域実現からの条件付き BSD（A105、Track B の Polarization と接続）: `bsdRank_of_positive_realization`（φ が B の相似変換、中心固有空間で B が正値、ord L = 重複度、固有空間の次元 = MW 階数 ⇒ `BSDRank W`）, `bsdRank_of_selfAdjoint_realization`（自己共役・非退化版）.
- `BSDTrackA/MultiplicityNoGo.lean` — スペクトル重複度の否定結果（A108）: `finrank_ker_le_of_generated`（k 個のベクトルで生成される φ の固有空間は k 次元以下）, `mwRank_le_of_generated_realization`（重複度 ≤ k の実現では mwRank ≤ k。k×k 正準系・de Branges 型の実現は階数 k までしか扱えない）.
- `BSDTrackA/FormNoGo.lean` — 形式の比較の否定結果（X-04 を L-04 で一般化して本線へ）: `finrank_add_half_le_of_jordan_chain`（作用素 N が形式 β に対して β(Nx,y) = ε·β(x,Ny)（自己随伴・反自己随伴）で、長さ r の Jordan 鎖をもつなら、正定値空間 W からの形式を保つ写像は dim W + ⌊r/2⌋ ≤ dim V。可換性は不要）, `no_isometry_of_jordan_chain`（rank = ord かつ r ≥ 2 では不可能）, `finrank_le_ceil_half_of_jordan_block`（単一の Jordan 細胞なら rank ≤ ⌈ord/2⌉）, `finrank_add_half_le_truncated`（ℝ[X]/(X^n) の全ての跡形式で rank ≤ ⌈ord/2⌉、X-04 では紙の上だけだった鋭い形）, `no_isometry_truncated`（X-04 の元の主張）.
- `BSDTrackA/TransportNoGo.lean` — 間接証明の否定結果（X-03 から本線へ移動、証明は不変）: `not_linear_transport`（ord ≥ 2 の単純対象は ord ≤ 1 の有効対象の ℤ 結合で書けない）, `eq_zero_of_residual_criterion`（剰余表現だけの判定法は反例が無いときしか存在しない）.
- `BSDTrackA/RankTwoReduction.lean` — ランク 2 の帰着（A109）: `bsdRank_of_rank_two_of_order_le_three`（GZK と偶奇を仮定に、mwRank = 2 なら ord ≤ 3（= L''(1) ≠ 0）で `BSDRank W`）, `order_eq_two_of_rank_two`。Zywina のランク 2 無限族に適用すると、「BSD を満たすランク 2 曲線が無限個」は族の L''≠0 に帰着する.
- `AxiomCheck.lean` — `#print axioms`.

## Next
1. (done: statement only) `BSDConjecture` in `Statement.lean`.
2. Known cases toward BSD (rank 0 examples via descent bounds, Selmer bounds).
