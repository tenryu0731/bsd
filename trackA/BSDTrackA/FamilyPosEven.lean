import BSDTrackA.FamilyPos
import BSDTrackA.BSDFamilyEven
import BsdB.RankZero

/-!
# Non-vanishing of `L(E_{2m}, 1)` from kernel positivity; BSD for `y² = x³ - 4x`

The even-family analogues of `Ln_one_ne_zero_of_re_pos` and `Kn_re_lower`, and the
unconditional rank part of BSD for `y² = x³ - 4x` (`m = 1`, conductor 64, rank 0).
-/

open Real Set Filter MeasureTheory

namespace BSDTrackA.Family

open CM32

variable {m : ℕ}

theorem LnE_one_ne_zero_of_re_pos (hsq : Squarefree m) (hm : Odd m) (hε : εE m = 1)
    (hpos : ∀ x : ℝ, 1 ≤ x → 0 < (GE m x).re) : LnE m hsq hm 1 ≠ 0 := by
  have hall : ∀ x : ℝ, 0 < x → 0 < (GE m x).re := by
    intro x hx
    rcases le_or_gt 1 x with h | h
    · exact hpos x h
    · have hy : 1 ≤ 1 / x := by rw [le_div_iff₀ hx]; linarith
      have hfe := GE_functional_equation hsq hm (show 0 < 1 / x by positivity)
      rw [one_div_one_div, hε, one_mul] at hfe
      rw [hfe]
      have : ((1 / x : ℝ) : ℂ) ^ 2 = (((1 / x) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.re_ofReal_mul]
      exact mul_pos (by positivity) (hpos _ hy)
  have hM := (isStrong_fePairE hsq hm).hasMellin 1
  have hconv := hM.1
  have hval := hM.2
  simp only [MellinConvergent, mellin, sub_self, Complex.cpow_zero, one_smul] at hconv hval
  have hint : IntegrableOn (fun x ↦ (GE m x).re) (Ioi 0) := by
    have := hconv.re; simpa [fePairE] using this
  have hI : 0 < ∫ x in Ioi 0, (GE m x).re := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
    · have : Function.support (fun x ↦ (GE m x).re) ∩ Ioi 0 = Ioi 0 := by
        ext x; simp only [mem_inter_iff, Function.mem_support, mem_Ioi]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hall x h).ne', h⟩⟩
      rw [this, Real.volume_Ioi]; exact ENNReal.zero_lt_top
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact (hall x hx).le
  have hΛ : (ΛE m hsq hm 1).re = ∫ x in Ioi 0, (GE m x).re := by
    rw [ΛE, ← hval]
    have := integral_re (𝕜 := ℂ) hconv
    simpa [fePairE] using this.symm
  have hΛ0 : ΛE m hsq hm 1 ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hΛ; linarith
  have hc := cE_pos (show m ≠ 0 by rintro rfl; simp at hm)
  simp only [LnE, Complex.cpow_one, Complex.Gamma_one, inv_one, mul_one]
  exact mul_ne_zero (by exact_mod_cast (by positivity : (2 * π / cE m : ℝ) ≠ 0)) hΛ0

lemma acoE_abs_le (m : ℕ) (x : ℤ × ℤ) : |(acoE m x : ℝ)| ≤ |(aco x : ℝ)| := by
  unfold acoE; push_cast; rw [abs_mul, abs_mul]
  have h : |((jacobiSym (nrm x) m : ℤ) : ℝ)| ≤ 1 := by
    rcases jacobiSym.trichotomy (nrm x) m with h | h | h <;> rw [h] <;> simp
  calc |(aco x : ℝ)| * |(c8 (nrm x) : ℝ)| * |((jacobiSym (nrm x) m : ℤ) : ℝ)|
      ≤ |(aco x : ℝ)| * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (abs_c8_le _) (abs_nonneg _)) h (abs_nonneg _)
          (by positivity)
    _ = _ := by ring

theorem KE_re_lower (m : ℕ) (hm1 : acoE m (1, 0) = 1) {t : ℝ} (ht : 0 < t) :
    2 * rexp (-π * t) - (2 * ∑' k, ao t k) * (1 + 2 * ∑' k, be t (k + 1)) / 2 ≤
      (KE m t).re := by
  have hK := Complex.hasSum_re (hasSum_KE m ht)
  have hR := (hasSum_ite_eq ((1 : ℤ), (0 : ℤ)) (2 * rexp (-π * t))).sub (hasSum_wa ht)
  refine hasSum_le (fun x ↦ ?_) hR hK
  have hk : (kwE m t x).re =
      (acoE m x : ℝ) * rexp (-π * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) * t) := by
    rw [kwE_eq, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    congr 2; simp [nrm]
  rw [hk]
  simp only [Pi.sub_apply, wa]
  by_cases hx : x = (1, 0)
  · subst hx
    simp only [if_pos rfl, hm1]
    norm_num [aco] <;> linarith
  · rw [if_neg hx, zero_sub]
    have h1 := acoE_abs_le m x
    have h2 := neg_abs_le (acoE m x : ℝ)
    have hE := (Real.exp_pos (-π * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) * t)).le
    nlinarith

/-! ### `m = 1`: `y² = x³ - 4x` -/

lemma acoE_one : acoE 1 (1, 0) = 1 := by
  simp [acoE, aco, nrm, c8, ch8, jacobiSym.one_left]

lemma εE_one : εE 1 = 1 := by simp [εE]

lemma exp_bound_E2 {x : ℝ} (hx : 1 ≤ x) : rexp (-π * (2 * x / cE 1)) ≤ 7 / 10 := by
  have hπ := Real.pi_gt_d2
  have hy : 1 / 2 ≤ π * (2 * x / cE 1) := by
    simp only [cE, Nat.cast_one, mul_one]
    nlinarith
  have hq := Real.add_one_le_exp (π * (2 * x / cE 1))
  rw [neg_mul, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

theorem LnE_one_one_ne_zero (hsq : Squarefree 1) (hm : Odd 1) : LnE 1 hsq hm 1 ≠ 0 := by
  refine LnE_one_ne_zero_of_re_pos hsq hm εE_one fun x hx ↦ ?_
  have hc := cE_pos (show (1 : ℕ) ≠ 0 by norm_num)
  have ht : 0 < 2 * x / cE 1 := by positivity
  exact (lower_pos ht (exp_bound_E2 hx)).trans_le (KE_re_lower 1 acoE_one ht)

end BSDTrackA.Family

namespace BSDTrackA

open Family

lemma ECN_two_eq_E₂ : BsdB.ECN (2 * 1) = BsdB.E₂ := by
  ext <;> simp [BsdB.ECN, BsdB.E₂] <;> norm_num

/-- **The rank part of BSD for `y² = x³ - 4x`** (conductor 64, rank 0). Unconditional. -/
theorem bsdRank_E₂ : BSDRank BsdB.E₂ := by
  have hsq : Squarefree 1 := squarefree_one
  have hm : Odd 1 := odd_one
  rw [← ECN_two_eq_E₂, bsdRank_ECN_two_iff_order hsq hm, ECN_two_eq_E₂, mwRank,
    show Module.finrank ℤ BsdB.E₂.toAffine.Point = 0 from finrank_eq_zero_of_finite _]
  exact_mod_cast ((differentiable_LnE hsq hm).analyticAt 1).analyticOrderAt_eq_zero.2
      (LnE_one_one_ne_zero hsq hm)

end BSDTrackA
