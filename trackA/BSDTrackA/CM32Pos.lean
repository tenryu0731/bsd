import BSDTrackA.CM32Product
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Positivity of the level-32 theta functions on the imaginary axis

`thA t > 0` and `thC t > 0` for all `t > 0`; hence `thA (2t) · thB (8t) > 0`.
For `t ≥ 1/4` the leading term of `thA` dominates; for `t < 1/4` use the functional equation.
-/

open Real Set Filter

namespace BSDTrackA.CM32

lemma thC_pos {x : ℝ} (hx : 0 < x) : 0 < thC x := by
  rw [← (hasSum_thC hx).tsum_eq]
  exact (hasSum_thC hx).summable.tsum_pos (fun _ ↦ (Real.exp_pos _).le) 0 (Real.exp_pos _)

lemma exp_neg_pi_quarter_le : rexp (-π / 4) ≤ 1 / 2 := by
  have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ π / 4 by positivity)
  have hπ := Real.pi_gt_three
  have h2 : 2 ≤ rexp (π / 4) := by nlinarith
  rw [show -π / 4 = -(π / 4) by ring, Real.exp_neg]
  rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

/-- For `t ≥ 1/4`, the leading term `e^{-πt}` of `thA t` dominates. -/
lemma thA_pos_of_ge {t : ℝ} (ht : 1 / 4 ≤ t) : 0 < thA t := by
  have ht0 : 0 < t := by linarith
  set a : ℤ → ℝ := fun k ↦ (4 * k + 1 : ℝ) * rexp (-π * (4 * k + 1) ^ 2 * t)
  have hA := hasSum_thA ht0
  set r := rexp (-π * t)
  set s := rexp (-(3 * π) * t)
  have hr : r ≤ 1 / 2 := by
    refine le_trans (Real.exp_le_exp.2 ?_) exp_neg_pi_quarter_le
    nlinarith [Real.pi_pos]
  have hr0 : 0 < r := Real.exp_pos _
  have hs : s = r ^ 3 := by
    simp only [s, r, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hs0 : 0 < s := Real.exp_pos _
  have hr3 : r ^ 3 ≤ 1 / 8 := by
    have := pow_le_pow_left₀ hr0.le hr 3; norm_num at this; linarith
  have hs1 : s < 1 := by rw [hs]; linarith
  -- the tail
  set b : ℤ → ℝ := fun k ↦ if k = 0 then 0 else a k
  have hb : HasSum b (thA t - a 0) := by
    exact hasSum_ite_sub_hasSum hA 0
  -- bound `|b k| ≤ j s^j` with `j = |4k+1|`
  set j : ℤ → ℕ := fun k ↦ (4 * k + 1).natAbs
  have hj : Function.Injective j := by
    intro x y h
    simp only [j] at h
    rcases Int.natAbs_eq_natAbs_iff.1 h with h | h <;> omega
  have hbound : ∀ k, ‖b k‖ ≤ (j k : ℝ) * s ^ (j k) := by
    intro k
    simp only [b]
    split_ifs with hk
    · simp only [norm_zero]; positivity
    have hj3 : (3 : ℝ) ≤ j k := by
      have : 3 ≤ j k := by simp only [j]; omega
      exact_mod_cast this
    have hjabs : ((j k : ℕ) : ℝ) = |(4 * k + 1 : ℝ)| := by
      simp only [j]; rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; ring_nf
    simp only [a, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [← hjabs]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.exp_natCast_mul]
    apply Real.exp_le_exp.2
    have hsq : (4 * k + 1 : ℝ) ^ 2 = (j k : ℝ) ^ 2 := by rw [hjabs, sq_abs]
    rw [hsq]
    have h1 : 0 ≤ π * t * ((j k : ℝ) ^ 2 - 3 * j k) := by
      apply mul_nonneg (by positivity); nlinarith
    nlinarith [h1]
  have hgeo : HasSum (fun n : ℕ ↦ (n : ℝ) * s ^ n) (s / (1 - s) ^ 2) := by
    have h := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := s)
      (by rw [Real.norm_eq_abs, abs_of_pos hs0]; exact hs1)
    exact h
  have hsumb : Summable (fun k ↦ ‖b k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
      (hgeo.summable.comp_injective hj)
  have htail : |thA t - a 0| ≤ s / (1 - s) ^ 2 := by
    rw [← hb.tsum_eq, ← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hsumb).trans ?_
    rw [← hgeo.tsum_eq]
    exact hsumb.tsum_le_tsum_of_inj j hj (fun _ _ ↦ by positivity) hbound hgeo.summable
  have ha0 : a 0 = r := by simp [a, r]
  rw [ha0] at htail
  have hkey : s / (1 - s) ^ 2 < r := by
    rw [div_lt_iff₀ (by nlinarith), hs]
    have h1 : 49 / 64 ≤ (1 - r ^ 3) ^ 2 := by nlinarith [pow_pos hr0 3]
    have h2 : r ^ 3 ≤ r / 4 := by
      have : r ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith
    nlinarith
  have := (abs_le.1 htail).1
  linarith

lemma thA_pos {t : ℝ} (ht : 0 < t) : 0 < thA t := by
  rcases le_or_gt (1 / 4) t with h | h
  · exact thA_pos_of_ge h
  · set t' := 1 / (16 * t)
    have ht' : 1 / 4 ≤ t' := by
      simp only [t']; rw [le_div_iff₀ (by positivity)]; linarith
    have := thA_functional_equation (show 0 < t' by linarith)
    rw [show 1 / (16 * t') = t by simp only [t']; field_simp] at this
    rw [this]
    have := thA_pos_of_ge ht'
    positivity

/-- `f(it) = thA (2t) · thB (8t) > 0` for all `t > 0`. -/
theorem thA_mul_thB_pos {t : ℝ} (ht : 0 < t) : 0 < thA (2 * t) * thB (8 * t) := by
  have h := thA_mul_thC ht
  have : 0 < thA t * thC (4 * t) := mul_pos (thA_pos ht) (thC_pos (by positivity))
  linarith

end BSDTrackA.CM32
