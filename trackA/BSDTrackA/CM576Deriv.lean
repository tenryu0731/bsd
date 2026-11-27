import BSDTrackA.CM576FE

/-!
# `Λ₆'(1) = 2 ∫_{1}^{∞} G₆(x) log x dx`

Differentiate the Mellin transform under the integral sign, then fold `(0,1]` onto `[1,∞)` with
`x ↦ 1/x`, using `G₆ (1/x) = -x² G₆ x` (root number `-1`).
-/

open Real Set Filter Asymptotics MeasureTheory

namespace BSDTrackA.CM576

open CM32 CM64

/-- `h x = log x · G₆ x`. -/
noncomputable def hG (x : ℝ) : ℝ := Real.log x * G₆ x

lemma hG_inv {x : ℝ} (hx : 0 < x) : hG x⁻¹ = x ^ 2 * hG x := by
  simp only [hG]
  rw [Real.log_inv, ← one_div, G₆_functional_equation hx]
  ring

lemma mellin_hasDerivAt :
    MellinConvergent (fun t : ℝ ↦ Real.log t • ((G₆ t : ℝ) : ℂ)) 1 ∧
      HasDerivAt Λ₆ (mellin (fun t : ℝ ↦ Real.log t • ((G₆ t : ℝ) : ℂ)) 1) 1 := by
  rw [Λ₆_eq_mellin]
  exact mellin_hasDerivAt_of_isBigO_rpow (a := 2) (b := 0)
    ((Complex.continuous_ofReal.comp_continuousOn continuousOn_G₆).locallyIntegrableOn
      measurableSet_Ioi)
    (isBigO_rpow_G₆ (-2)) (by norm_num) (by rw [neg_zero]; exact isStrong_fePair.hf_zero 0)
    (by norm_num)

lemma smul_eq_ofReal_hG (t : ℝ) : Real.log t • ((G₆ t : ℝ) : ℂ) = ((hG t : ℝ) : ℂ) := by
  rw [hG, Complex.real_smul]; push_cast; ring

lemma integrableOn_hG : IntegrableOn hG (Ioi 0) := by
  have h := (mellin_hasDerivAt).1
  simp only [MellinConvergent, sub_self, Complex.cpow_zero, one_smul, smul_eq_ofReal_hG] at h
  have := h.re
  simpa using this

lemma mellin_eq_integral :
    mellin (fun t : ℝ ↦ Real.log t • ((G₆ t : ℝ) : ℂ)) 1 = ((∫ x in Ioi 0, hG x : ℝ) : ℂ) := by
  simp only [mellin, sub_self, Complex.cpow_zero, one_smul, smul_eq_ofReal_hG]
  exact integral_ofReal

/-- Folding: `∫_{(0,1]} h = ∫_{(1,∞)} h`. -/
lemma integral_Ioc_eq_integral_Ioi : ∫ x in Ioc 0 1, hG x = ∫ x in Ioi 1, hG x := by
  set f : ℝ → ℂ := (Ioc 0 1).indicator (fun t ↦ ((hG t : ℝ) : ℂ))
  have h := mellin_comp_inv f (-1)
  rw [neg_neg] at h
  have hR : mellin f 1 = ((∫ x in Ioc 0 1, hG x : ℝ) : ℂ) := by
    simp only [mellin, sub_self, Complex.cpow_zero, one_smul, f]
    rw [setIntegral_indicator measurableSet_Ioc,
      show Ioi (0 : ℝ) ∩ Ioc 0 1 = Ioc 0 1 by ext; simp]
    exact integral_ofReal
  have hL : mellin (fun t ↦ f t⁻¹) (-1) = ((∫ x in Ioi 1, hG x : ℝ) : ℂ) := by
    simp only [mellin]
    rw [setIntegral_congr_fun measurableSet_Ioi (g := (Ici 1).indicator
      (fun t ↦ ((hG t : ℝ) : ℂ))) ?_]
    · rw [setIntegral_indicator measurableSet_Ici,
        show Ioi (0 : ℝ) ∩ Ici 1 = Ici 1 by
          ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ici]; constructor
          · exact fun h ↦ h.2
          · exact fun h ↦ ⟨by linarith, h⟩,
        integral_Ici_eq_integral_Ioi]
      exact integral_ofReal
    · intro t (ht : 0 < t)
      simp only [f]
      by_cases h1 : 1 ≤ t
      · have hm : t⁻¹ ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, inv_le_one_of_one_le₀ h1⟩
        rw [indicator_of_mem hm, indicator_of_mem (show t ∈ Ici (1 : ℝ) from h1), hG_inv ht,
          smul_eq_mul]
        rw [show ((-1 : ℂ) - 1) = ((-2 : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cpow ht.le]
        push_cast
        rw [← mul_assoc, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
          Real.rpow_neg ht.le, Real.rpow_two, inv_mul_cancel₀ (by positivity)]
        simp
      · push Not at h1
        have hm : t⁻¹ ∉ Ioc (0 : ℝ) 1 := fun h ↦ by
          have := h.2; rw [inv_le_one₀ ht] at this; linarith
        rw [indicator_of_notMem hm, indicator_of_notMem (show t ∉ Ici (1 : ℝ) from
          fun h ↦ by simp only [mem_Ici] at h; linarith), smul_zero]
  rw [hR, hL] at h
  exact_mod_cast h.symm

/-- **`Λ₆'(1) = 2 ∫_{(1,∞)} log x · G₆ x dx`.** -/
theorem hasDerivAt_Λ₆_one :
    HasDerivAt Λ₆ ((2 * ∫ x in Ioi 1, hG x : ℝ) : ℂ) 1 := by
  have h := (mellin_hasDerivAt).2
  rw [mellin_eq_integral] at h
  convert h using 2
  have hsplit : ∫ x in Ioi 0, hG x = (∫ x in Ioc 0 1, hG x) + ∫ x in Ioi 1, hG x := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (integrableOn_hG.mono_set Ioc_subset_Ioi_self)
      (integrableOn_hG.mono_set (Ioi_subset_Ioi zero_le_one)),
      Ioc_union_Ioi_eq_Ioi zero_le_one]
  rw [hsplit, integral_Ioc_eq_integral_Ioi]
  ring

end BSDTrackA.CM576
