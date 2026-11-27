import BSDTrackA.CM32Coeff
import BSDTrackA.Statement
import BSDTrackA.RankFormula
import BsdB.SumSqUnique
import BsdB.RightTriangle

/-!
# The rank part of BSD for `y² = x³ - x` (conductor 32)

**Theorem** (`BSDTrackA.bsdRank_E₃`). `BSDRank BsdB.E₃`: the Hasse–Weil L-series of
`E : y² = x³ - x` (Mathlib's `WeierstrassCurve.LSeries`, built from the local Euler factors at
all primes) has an entire continuation whose order of vanishing at `s = 1` equals the
Mordell–Weil rank of `E(ℚ)`, namely `0`.

Ingredients:
* Track A: the entire function `CM32.Lk` (Mellin transform of the theta product
  `thA (2t) · thB (8t)`, functional equation via Poisson summation), `Lk 1 ≠ 0` by positivity,
  and `Lk s = ∑ cfun n / n^s` for `Re s > 3/2`, where `cfun` is the Hecke character sum over
  primary Gaussian integers, with its multiplicativity and prime-power recursions.
* Track B: `E(ℚ) = {O, (0,0), (±1,0)}` (Fermat's right-triangle theorem), and
  `LFunction_E₃_eq_of'` identifying `E.LFunction n` with any `c` satisfying the Hecke
  relations, from the local factors of Mathlib's `LFunction` and Gauss's point count.
-/

open WeierstrassCurve

namespace BSDTrackA

open CM32

lemma LFunction_E₃_eq_cfun : ∀ n, 0 < n → BsdB.E₃.LFunction n = cfun n :=
  BsdB.LFunction_E₃_eq_of' cfun cfun_one (fun _ _ h ↦ cfun_mul h) cfun_two_pow
    cfun_prime_three cfun_prime_one

lemma LSeries_E₃_eq_Lk {s : ℂ} (hs : 3 / 2 < s.re) : BsdB.E₃.LSeries s = Lk s := by
  rw [WeierstrassCurve.LSeries]
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
  rw [LSeries_congr (g := fun n ↦ (cfun n : ℂ)) (fun {n} hn ↦ by
    simp [LFunction_E₃_eq_cfun n (Nat.pos_of_ne_zero hn)]) s]
  rw [LSeries, ← (hasSum_cfun hs).tsum_eq]
  congr 1
  funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term, Complex.zero_cpow hs0]
  · rw [LSeries.term_of_ne_zero hn.ne']

lemma mwRank_E₃ : mwRank BsdB.E₃ = 0 := by
  have : Finite BsdB.E₃.toAffine.Point :=
    Nat.finite_of_card_ne_zero (by rw [BsdB.E₃_card]; norm_num)
  exact finrank_eq_zero_of_finite _

/-- **The rank part of the Birch and Swinnerton-Dyer conjecture holds for `y² = x³ - x`.** -/
theorem bsdRank_E₃ : BSDRank BsdB.E₃ := by
  refine ⟨Lk, differentiable_Lk, fun s hs ↦ (LSeries_E₃_eq_Lk hs).symm, ?_⟩
  rw [analyticOrderAt_Lk_one, mwRank_E₃]
  rfl

end BSDTrackA
