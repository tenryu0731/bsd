import BSDTrackA.CM32FE

/-!
# The completed L-function of the level-64 CM newform (`y² = x³ + x`)

`F₁ t = thA (2t) · thD (8t)`, where `thD x = ∑_{m ∈ ℤ} e^{-π m² x}` is Jacobi's theta function
(`= evenKernel 0`), is `f(it)` for the newform of level 64 attached to `y² = x³ + x`
(the twist by `χ₈` of the level-32 form). Since `thD` is self-dual
(`thD (1/x) = √x · thD x`), the Fricke equation `F₁ (1/(64t)) = 64 t² F₁ t` follows directly
from the one-variable functional equations, with no lattice identity. As for level 32 we get an
entire `Λ₁ = mellin G₁` with `Λ₁ 1 = ∫ G₁ > 0`, hence an entire `L₁` with `L₁ 1 ≠ 0`.
-/

open Real Set Filter Asymptotics MeasureTheory HurwitzZeta

namespace BSDTrackA.CM64

open CM32

/-- Jacobi's theta function `thD x = ∑_{m ∈ ℤ} e^{-π m² x}`. -/
noncomputable def thD (x : ℝ) : ℝ := evenKernel ((0 : ℝ) : UnitAddCircle) x

lemma coe_zero_UAC : ((0 : ℝ) : UnitAddCircle) = 0 := by simp

lemma hasSum_thD {x : ℝ} (hx : 0 < x) :
    HasSum (fun m : ℤ ↦ rexp (-π * (m : ℝ) ^ 2 * x)) (thD x) := by
  have := hasSum_int_evenKernel (0 : ℝ) hx
  simp only [add_zero] at this
  exact this

lemma thD_pos {x : ℝ} (hx : 0 < x) : 0 < thD x := by
  rw [← (hasSum_thD hx).tsum_eq]
  exact (hasSum_thD hx).summable.tsum_pos (fun _ ↦ (Real.exp_pos _).le) 0 (Real.exp_pos _)

lemma thD_eq_cosKernel : thD = cosKernel ((0 : ℝ) : UnitAddCircle) := by
  funext x
  rw [thD, coe_zero_UAC, evenKernel_eq_cosKernel_of_zero]

/-- `thD (1/x) = √x · thD x`. -/
theorem thD_functional_equation {x : ℝ} (hx : 0 < x) :
    thD (1 / x) = x ^ (1 / 2 : ℝ) * thD x := by
  have h := evenKernel_functional_equation ((0 : ℝ) : UnitAddCircle) (1 / x)
  rw [one_div_one_div, Real.div_rpow zero_le_one hx.le, Real.one_rpow, one_div_one_div] at h
  rw [thD, h, thD_eq_cosKernel]

/-- `F₁ t = f(it)` for the level-64 newform attached to `y² = x³ + x`. -/
noncomputable def F₁ (t : ℝ) : ℝ := thA (2 * t) * thD (8 * t)

lemma four_rpow_half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num

/-- The Fricke functional equation `F₁ (1/(64t)) = 64 t² F₁ t`. -/
theorem F₁_functional_equation {t : ℝ} (ht : 0 < t) :
    F₁ (1 / (64 * t)) = 64 * t ^ 2 * F₁ t := by
  have h2 : 0 < 2 * t := by positivity
  have hA := thA_functional_equation h2
  have hD := thD_functional_equation (show 0 < 8 * t by positivity)
  simp only [F₁]
  rw [show 2 * (1 / (64 * t)) = 1 / (16 * (2 * t)) by field_simp; ring,
    show 8 * (1 / (64 * t)) = 1 / (8 * t) by field_simp; ring, hA, hD,
    show 8 * t = 4 * (2 * t) by ring, Real.mul_rpow (by norm_num) h2.le, four_rpow_half]
  have hc : (2 * t) ^ (3 / 2 : ℝ) * (2 * t) ^ (1 / 2 : ℝ) = (2 * t) ^ 2 := by
    rw [← Real.rpow_add h2]; norm_num
  calc 8 * (2 * t) ^ (3 / 2 : ℝ) * thA (2 * t) * (2 * (2 * t) ^ (1 / 2 : ℝ) * thD (4 * (2 * t)))
      = 16 * ((2 * t) ^ (3 / 2 : ℝ) * (2 * t) ^ (1 / 2 : ℝ)) * (thA (2 * t) * thD (4 * (2 * t))) := by
        ring
    _ = 64 * t ^ 2 * (thA (2 * t) * thD (4 * (2 * t))) := by rw [hc]; ring

/-- The rescaled kernel `G₁ x = F₁ (x / 8)`, satisfying `G₁ (1/x) = x² G₁ x`. -/
noncomputable def G₁ (x : ℝ) : ℝ := F₁ (x / 8)

theorem G₁_functional_equation {x : ℝ} (hx : 0 < x) : G₁ (1 / x) = x ^ 2 * G₁ x := by
  have h := F₁_functional_equation (show 0 < x / 8 by positivity)
  simp only [G₁]
  rw [show 1 / x / 8 = 1 / (64 * (x / 8)) by field_simp; ring, h]
  ring

lemma G₁_pos {x : ℝ} (hx : 0 < x) : 0 < G₁ x :=
  mul_pos (thA_pos (by positivity)) (thD_pos (by positivity))

lemma continuousOn_G₁ : ContinuousOn G₁ (Ioi 0) := by
  have h1 : ContinuousOn (fun x : ℝ ↦ thA (2 * (x / 8))) (Ioi 0) :=
    continuousOn_thA.comp ((continuous_const_mul 2).comp
      (continuous_id.div_const 8)).continuousOn (fun x (hx : 0 < x) ↦ by
        show 0 < 2 * (x / 8); positivity)
  have h2 : ContinuousOn (fun x : ℝ ↦ thD (8 * (x / 8))) (Ioi 0) :=
    (continuousOn_evenKernel _).comp ((continuous_const_mul 8).comp
      (continuous_id.div_const 8)).continuousOn (fun x (hx : 0 < x) ↦ by
        show 0 < 8 * (x / 8); positivity)
  exact h1.mul h2

/-- `G₁` decays exponentially at `+∞`. -/
lemma isBigO_atTop_G₁ : ∃ p, 0 < p ∧ G₁ =O[atTop] (fun x ↦ rexp (-p * x)) := by
  obtain ⟨p, hp, hA⟩ := isBigO_atTop_oddKernel ((1 / 4 : ℝ) : UnitAddCircle)
  obtain ⟨q, hq, hB⟩ := isBigO_atTop_cosKernel_sub ((0 : ℝ) : UnitAddCircle)
  have hexp : (fun x : ℝ ↦ rexp (-q * x)) =O[atTop] (fun _ ↦ (1 : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_one, one_mul, Real.exp_le_one_iff]
    nlinarith
  have hB' : (cosKernel ((0 : ℝ) : UnitAddCircle)) =O[atTop] (fun _ ↦ (1 : ℝ)) := by
    have := (hB.trans hexp).add (isBigO_refl (fun _ : ℝ ↦ (1 : ℝ)) atTop)
    simpa using this
  have hk : ∀ a : ℝ, 0 < a → Tendsto (fun x : ℝ ↦ a * x) atTop atTop :=
    fun a ha ↦ tendsto_id.const_mul_atTop ha
  have hA2 := (hA.comp_tendsto (hk 4 (by norm_num))).const_mul_left 4
  have hB2 := hB'.comp_tendsto (hk 1 (by norm_num))
  refine ⟨p * 4, by positivity, ?_⟩
  have := hA2.mul hB2
  refine (this.congr' ?_ ?_)
  · filter_upwards with x
    simp only [Function.comp, G₁, F₁, thA, thD_eq_cosKernel]
    rw [show 4 * x = 16 * (2 * (x / 8)) by ring, show 1 * x = 8 * (x / 8) by ring]
  · filter_upwards with x
    simp only [Function.comp, mul_one]
    congr 1; ring

/-- The strong FE-pair `(G₁, G₁)` of weight 2 and root number 1. -/
noncomputable def fePair : WeakFEPair ℂ where
  f := fun x ↦ (G₁ x : ℂ)
  g := fun x ↦ (G₁ x : ℂ)
  k := 2
  ε := 1
  f₀ := 0
  g₀ := 0
  hf_int := (Complex.continuous_ofReal.comp_continuousOn continuousOn_G₁).locallyIntegrableOn
    measurableSet_Ioi
  hg_int := (Complex.continuous_ofReal.comp_continuousOn continuousOn_G₁).locallyIntegrableOn
    measurableSet_Ioi
  hk := by norm_num
  hε := one_ne_zero
  h_feq x hx := by
    simp only [one_mul, Complex.real_smul]
    rw [G₁_functional_equation hx, Real.rpow_two]
    push_cast; ring
  hf_top r := by
    obtain ⟨v, hv, hv'⟩ := isBigO_atTop_G₁
    rw [← isBigO_norm_left] at hv' ⊢
    simpa using hv'.trans (isLittleO_exp_neg_mul_rpow_atTop hv _).isBigO
  hg_top r := by
    obtain ⟨v, hv, hv'⟩ := isBigO_atTop_G₁
    rw [← isBigO_norm_left] at hv' ⊢
    simpa using hv'.trans (isLittleO_exp_neg_mul_rpow_atTop hv _).isBigO

lemma isStrong_fePair : IsStrongFEPair fePair where
  hf₀ := rfl
  hg₀ := rfl

/-- The completed L-function of the level-64 newform, entire. -/
noncomputable def Λ₁ : ℂ → ℂ := fePair.Λ

theorem differentiable_Λ₁ : Differentiable ℂ Λ₁ := isStrong_fePair.differentiable_Λ

/-- `Λ₁ 1 = ∫_{0}^{∞} G₁ > 0`. -/
theorem Λ₁_one : ∃ r : ℝ, 0 < r ∧ Λ₁ 1 = r := by
  have hM := isStrong_fePair.hasMellin 1
  have hconv := hM.1
  have hval := hM.2
  simp only [MellinConvergent, mellin, sub_self, Complex.cpow_zero, one_smul] at hconv hval
  have hint : IntegrableOn G₁ (Ioi 0) := by
    have := hconv.re
    simpa [fePair] using this
  refine ⟨∫ x in Ioi 0, G₁ x, ?_, ?_⟩
  · rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
    · have : Function.support G₁ ∩ Ioi 0 = Ioi 0 := by
        ext x; simp only [mem_inter_iff, Function.mem_support, mem_Ioi]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨(G₁_pos h).ne', h⟩⟩
      rw [this, Real.volume_Ioi]; exact ENNReal.zero_lt_top
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact (G₁_pos hx).le
  · rw [Λ₁, ← hval]
    simp only [fePair]
    exact integral_ofReal

/-- The L-function `L₁ s = (2π/8)^s Λ₁(s) / Γ(s)`. -/
noncomputable def L₁ (s : ℂ) : ℂ :=
  ((2 * π / 8 : ℝ) : ℂ) ^ s * Λ₁ s * (Complex.Gamma s)⁻¹

theorem differentiable_L₁ : Differentiable ℂ L₁ := by
  have h0 : ((2 * π / 8 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * π / 8 : ℝ) ≠ 0)
  exact ((differentiable_id.const_cpow (Or.inl h0)).mul differentiable_Λ₁).mul
    Complex.differentiable_one_div_Gamma

theorem L₁_one_ne_zero : L₁ 1 ≠ 0 := by
  obtain ⟨r, hr, h⟩ := Λ₁_one
  simp only [L₁, Complex.cpow_one, Complex.Gamma_one, inv_one, mul_one, h]
  exact mul_ne_zero (by exact_mod_cast (by positivity : (2 * π / 8 : ℝ) ≠ 0))
    (by exact_mod_cast hr.ne')

/-- **Analytic rank 0** for the level-64 L-function. -/
theorem analyticOrderAt_L₁_one : analyticOrderAt L₁ 1 = 0 :=
  (differentiable_L₁.analyticAt 1).analyticOrderAt_eq_zero.2 L₁_one_ne_zero

end BSDTrackA.CM64
