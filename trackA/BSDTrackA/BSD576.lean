import BSDTrackA.CM576Coeff
import BsdB.E36Coeff
import BsdB.Rank36

/-!
# The rank part of BSD for `y² = x³ - 36x` (conductor 576): analytic rank = algebraic rank = 1

**Theorem** (`BSDTrackA.bsdRank_E₃₆`). `BSDRank BsdB.E₃₆`: the Hasse–Weil L-series of
`E : y² = x³ - 36x` (Mathlib's `WeierstrassCurve.LSeries`) has an entire continuation `L₆` with
`ord_{s=1} L₆ = 1 = rank E(ℚ)`.

Ingredients:
* Track A: `L₆` from the root-number `-1` theta kernel `G₆` (four rescaled products of `thA`,
  `thD`), `L₆ 1 = 0` from the functional equation, `L₆'(1) = (2π/24) · 2∫_{1}^{∞} G₆ log x > 0`
  by explicit theta tail bounds, and `L₆ s = ∑ c576 n / n^s` with
  `c576 n = (n/3) · χ₈ n · cfun n`.
* Track B: `rank E(ℚ) = 1` by a complete 2-descent (point `(-3, 9)` of infinite order) and the
  coefficient interface `LFunction_E₃₆_eq_of'`.
-/

open WeierstrassCurve

namespace BSDTrackA

open CM576

lemma LFunction_E₃₆_eq_c576 : ∀ n, 0 < n → BsdB.E₃₆.LFunction n = c576 n :=
  BsdB.LFunction_E₃₆_eq_of' c576 c576_one (fun _ _ h ↦ c576_mul h) c576_two_pow c576_three_pow
    c576_prime_three c576_prime_one

lemma LSeries_E₃₆_eq_L₆ {s : ℂ} (hs : 3 / 2 < s.re) : BsdB.E₃₆.LSeries s = L₆ s := by
  rw [WeierstrassCurve.LSeries]
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
  rw [LSeries_congr (g := fun n ↦ (c576 n : ℂ)) (fun {n} hn ↦ by
    simp [LFunction_E₃₆_eq_c576 n (Nat.pos_of_ne_zero hn)]) s]
  rw [LSeries, ← (hasSum_c576 hs).tsum_eq]
  congr 1
  funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term, Complex.zero_cpow hs0]
  · rw [LSeries.term_of_ne_zero hn.ne']

/-- **The rank part of the Birch and Swinnerton-Dyer conjecture holds for `y² = x³ - 36x`,
a curve of rank 1.** -/
theorem bsdRank_E₃₆ : BSDRank BsdB.E₃₆ := by
  refine ⟨L₆, differentiable_L₆, fun s hs ↦ (LSeries_E₃₆_eq_L₆ hs).symm, ?_⟩
  rw [analyticOrderAt_L₆_one, BsdB.mwRank_E₃₆]
  rfl

end BSDTrackA
