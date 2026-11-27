import BsdB.NewtonSlope
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Zhao's 2-adic lemma for 3-torsion of `y² = x³ - x`

Track B, Zhao route.  The key 2-adic input in Zhao's method (as cited by Qiu–Zhang,
arXiv math/0103242) is `v₂(℘(cω/D) - i) = 3/4` for torsion points of odd order on
`y² = x³ - x`.  The x-coordinates of the nonzero 3-torsion points are exactly the roots of
the division polynomial `ψ₃ = 3x⁴ - 6x² - 1`.  We prove the valuation statement for them in
the strongest form: for *every* field `K` containing a square root `i` of `-1` and *every*
nonarchimedean absolute value with `|2| < 1` (i.e. lying over the prime 2),
`|x - i|⁴ = |2|³`.
-/

namespace BsdB.Zhao

variable {K : Type*} [Field K]

/-- In an ultrametric absolute value, a strictly smaller summand does not change the size. -/
lemma av_add_eq_of_lt (v : AbsoluteValue K ℝ) (hv : ∀ a b, v (a + b) ≤ max (v a) (v b))
    {a b : K} (h : v b < v a) : v (a + b) = v a := by
  apply le_antisymm
  · exact (hv a b).trans (max_le le_rfl h.le)
  · have h1 := hv (a + b) (-b)
    rw [add_neg_cancel_right, AbsoluteValue.map_neg] at h1
    rcases le_max_iff.mp h1 with h1 | h1
    · exact h1
    · exact absurd h1 (not_le.mpr h)

lemma av_three (v : AbsoluteValue K ℝ) (hv : ∀ a b, v (a + b) ≤ max (v a) (v b))
    (h2 : v 2 < 1) : v 3 = 1 := by
  have := av_add_eq_of_lt v hv (a := 1) (b := 2) (by simpa using h2)
  norm_num at this
  exact this

lemma av_i (v : AbsoluteValue K ℝ) {i : K} (hi : i ^ 2 = -1) : v i = 1 := by
  have h4 : i ^ 4 = 1 := by
    have : i ^ 4 = (i ^ 2) ^ 2 := by ring
    rw [this, hi]; norm_num
  have h : v i ^ 4 = 1 := by rw [← map_pow, h4, map_one]
  exact (pow_eq_one_iff_of_nonneg (v.nonneg i) (by norm_num)).mp h

/-- **Zhao's lemma, 3-torsion case.**  If `x` is the x-coordinate of a nonzero 3-torsion point
of `y² = x³ - x` (i.e. a root of `ψ₃ = 3x⁴ - 6x² - 1`), then for every nonarchimedean
absolute value over 2, `|x - i|⁴ = |2|³`, i.e. `v₂(x - i) = 3/4`. -/
theorem av_sub_i_pow_four_of_psi3 (v : AbsoluteValue K ℝ)
    (hv : ∀ a b, v (a + b) ≤ max (v a) (v b)) (h2 : v 2 < 1)
    {i : K} (hi : i ^ 2 = -1) {x : K} (hx : 3 * x ^ 4 - 6 * x ^ 2 - 1 = 0) :
    v (x - i) ^ 4 = v 2 ^ 3 := by
  set c := v 2 with hc
  have hc0 : 0 ≤ c := v.nonneg 2
  have hc1 : c ≤ 1 := h2.le
  set s := Real.sqrt (Real.sqrt (c ^ 3)) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs4 : s ^ 4 = c ^ 3 := by
    have : s ^ 4 = (s ^ 2) ^ 2 := by ring
    rw [this, hs, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (pow_nonneg hc0 3)]
  have h3 := av_three v hv h2
  have hvi := av_i v hi
  have hv4 : v 4 = c ^ 2 := by rw [show (4 : K) = 2 ^ 2 by norm_num, map_pow]
  have hv8 : v 8 = c ^ 3 := by rw [show (8 : K) = 2 ^ 3 by norm_num, map_pow]
  have hv12 : v 12 = c ^ 2 := by
    rw [show (12 : K) = 3 * 4 by norm_num, map_mul, h3, hv4, one_mul]
  have hv24 : v 24 = c ^ 3 := by
    rw [show (24 : K) = 3 * 8 by norm_num, map_mul, h3, hv8, one_mul]
  -- the polynomial ψ₃(i + t)
  let a : ℕ → K := fun j =>
    if j = 0 then 8 else if j = 1 then -24 * i else if j = 2 then -24 else
    if j = 3 then 12 * i else 3
  -- bounds `|a_j| ≤ s^(4-j)` via fourth powers
  have b1 : c ^ 2 ≤ s := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) hs0
    rw [hs4, ← pow_mul]
    exact pow_le_pow_of_le_one hc0 hc1 (by norm_num)
  have b2 : c ^ 3 ≤ s ^ 2 := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (pow_nonneg hs0 2)
    rw [← pow_mul, ← pow_mul, show 2 * 2 = 4 by rfl, hs4]
    exact pow_le_pow_of_le_one hc0 hc1 (by norm_num)
  have b3 : c ^ 3 ≤ s ^ 3 := by
    apply pow_le_pow_left₀ hc0
    apply le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) hs0
    rw [hs4]
    exact pow_le_pow_of_le_one hc0 hc1 (by norm_num)
  have key := av_root_eq_of_slope v hv 4 a s hs0
    (by simp [a, h3]) (by simp [a, hv8, hs4])
    (by
      intro j hj
      interval_cases j
      · simp [a, hv8, hs4]
      · simpa [a, map_mul, hv24, hvi] using b3
      · simpa [a, hv24] using b2
      · simpa [a, map_mul, hv12, hvi] using b1
      · simp [a, h3])
    (x - i) (by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, a]
      norm_num
      linear_combination hx - (18 * (x - i) ^ 2 + 12 * (x - i) * i + 3 * i ^ 2 - 9) * hi)
  rw [key, hs4]

end BsdB.Zhao
