import BSDTrackA.CM32Pos
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Analytic.Order

/-!
# The completed L-function of the level-32 CM newform is entire and positive at `s = 1`

`Fk t = thA (2t) · thB (8t)` is `f(it)` for `f = η(4τ)²η(8τ)²`. It satisfies the Fricke
functional equation `Fk (1/(32t)) = 32 t² Fk t`. With `Gk x = Fk (x / √32)` we get a strong
FE-pair of weight 2 and root number 1, hence an entire completed L-function `Λ = mellin Gk`.
Since `Gk > 0`, `Λ 1 = ∫ Gk > 0`. The L-function
`Lk s = (2π/√32)^s · Λ s / Γ(s)` is therefore entire with `Lk 1 ≠ 0`.
-/

open Real Set Filter Asymptotics MeasureTheory HurwitzZeta

namespace BSDTrackA.CM32

/-- `Fk t = f(it)` for the level-32 newform `f = η(4τ)²η(8τ)²`. -/
noncomputable def Fk (t : ℝ) : ℝ := thA (2 * t) * thB (8 * t)

/-- The Fricke functional equation `Fk (1/(32t)) = 32 t² Fk t`. -/
theorem Fk_functional_equation {t : ℝ} (ht : 0 < t) :
    Fk (1 / (32 * t)) = 32 * t ^ 2 * Fk t := by
  have hA := thA_functional_equation ht
  have hB := thB_functional_equation ht
  have hP := thA_mul_thC ht
  simp only [Fk]
  rw [show 2 * (1 / (32 * t)) = 1 / (16 * t) by field_simp; ring,
    show 8 * (1 / (32 * t)) = 1 / (4 * t) by field_simp; ring, hA, hB]
  have ht2 : t ^ (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t ^ 2 := by
    rw [← Real.rpow_add ht]; norm_num
  calc 8 * t ^ (3 / 2 : ℝ) * thA t * (2 * t ^ (1 / 2 : ℝ) * thC (4 * t))
      = 16 * (t ^ (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) * (thA t * thC (4 * t)) := by ring
    _ = 32 * t ^ 2 * (thA (2 * t) * thB (8 * t)) := by rw [ht2, hP]; ring

/-- `√32`. -/
noncomputable def c32 : ℝ := √32

lemma c32_pos : 0 < c32 := by unfold c32; positivity

lemma c32_sq : c32 ^ 2 = 32 := by unfold c32; rw [sq_sqrt (by norm_num)]

/-- The rescaled kernel `Gk x = Fk (x / √32)`, satisfying `Gk (1/x) = x² Gk x`. -/
noncomputable def Gk (x : ℝ) : ℝ := Fk (x / c32)

theorem Gk_functional_equation {x : ℝ} (hx : 0 < x) : Gk (1 / x) = x ^ 2 * Gk x := by
  have h := Fk_functional_equation (show 0 < x / c32 from div_pos hx c32_pos)
  have hc := c32_pos
  have hc2 := c32_sq
  have e : 1 / x / c32 = 1 / (32 * (x / c32)) := by
    field_simp; exact hc2.symm
  simp only [Gk]
  rw [e, h]
  field_simp
  rw [hc2]

lemma Gk_pos {x : ℝ} (hx : 0 < x) : 0 < Gk x := thA_mul_thB_pos (div_pos hx c32_pos)

lemma continuousOn_thA : ContinuousOn thA (Ioi 0) := by
  show ContinuousOn (fun x ↦ 4 * oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (16 * x)) (Ioi 0)
  refine continuousOn_const.mul ((continuousOn_oddKernel _).comp
    (continuous_const_mul (16 : ℝ)).continuousOn ?_)
  intro x hx
  simp only [mem_Ioi] at hx ⊢
  positivity

lemma continuousOn_thB : ContinuousOn thB (Ioi 0) :=
  continuousOn_cosKernel _

lemma continuousOn_Gk : ContinuousOn Gk (Ioi 0) := by
  have h1 : ContinuousOn (fun x : ℝ ↦ thA (2 * (x / c32))) (Ioi 0) :=
    continuousOn_thA.comp ((continuous_const_mul 2).comp
      (continuous_id.div_const c32)).continuousOn (fun x (hx : 0 < x) ↦ by
        show 0 < 2 * (x / c32); have := c32_pos; positivity)
  have h2 : ContinuousOn (fun x : ℝ ↦ thB (8 * (x / c32))) (Ioi 0) :=
    continuousOn_thB.comp ((continuous_const_mul 8).comp
      (continuous_id.div_const c32)).continuousOn (fun x (hx : 0 < x) ↦ by
        show 0 < 8 * (x / c32); have := c32_pos; positivity)
  exact h1.mul h2

/-- `Gk` decays exponentially at `+∞`. -/
lemma isBigO_atTop_Gk : ∃ p, 0 < p ∧ Gk =O[atTop] (fun x ↦ rexp (-p * x)) := by
  obtain ⟨p, hp, hA⟩ := isBigO_atTop_oddKernel ((1 / 4 : ℝ) : UnitAddCircle)
  obtain ⟨q, hq, hB⟩ := isBigO_atTop_cosKernel_sub ((1 / 2 : ℝ) : UnitAddCircle)
  have hc := c32_pos
  -- `cosKernel` is bounded at `∞`
  have hexp : (fun x : ℝ ↦ rexp (-q * x)) =O[atTop] (fun _ ↦ (1 : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_one, one_mul, Real.exp_le_one_iff]
    nlinarith
  have hB' : (cosKernel ((1 / 2 : ℝ) : UnitAddCircle)) =O[atTop] (fun _ ↦ (1 : ℝ)) := by
    have := (hB.trans hexp).add (isBigO_refl (fun _ : ℝ ↦ (1 : ℝ)) atTop)
    simpa using this
  have hk : ∀ a : ℝ, 0 < a → Tendsto (fun x : ℝ ↦ a * x) atTop atTop :=
    fun a ha ↦ tendsto_id.const_mul_atTop ha
  have hA2 := (hA.comp_tendsto (hk (32 / c32) (by positivity))).const_mul_left 4
  have hB2 := hB'.comp_tendsto (hk (8 / c32) (by positivity))
  refine ⟨p * (32 / c32), by positivity, ?_⟩
  have := hA2.mul hB2
  refine (this.congr' ?_ ?_)
  · filter_upwards with x
    simp only [Function.comp, Gk, Fk, thA, thB]
    rw [show 32 / c32 * x = 16 * (2 * (x / c32)) by ring, show 8 / c32 * x = 8 * (x / c32) by ring]
  · filter_upwards with x
    simp only [Function.comp, mul_one]
    congr 1; ring

/-- The strong FE-pair `(Gk, Gk)` of weight 2 and root number 1. -/
noncomputable def fePair : WeakFEPair ℂ where
  f := fun x ↦ (Gk x : ℂ)
  g := fun x ↦ (Gk x : ℂ)
  k := 2
  ε := 1
  f₀ := 0
  g₀ := 0
  hf_int := (Complex.continuous_ofReal.comp_continuousOn continuousOn_Gk).locallyIntegrableOn
    measurableSet_Ioi
  hg_int := (Complex.continuous_ofReal.comp_continuousOn continuousOn_Gk).locallyIntegrableOn
    measurableSet_Ioi
  hk := by norm_num
  hε := one_ne_zero
  h_feq x hx := by
    simp only [one_mul, Complex.real_smul]
    rw [Gk_functional_equation hx, Real.rpow_two]
    push_cast; ring
  hf_top r := by
    obtain ⟨v, hv, hv'⟩ := isBigO_atTop_Gk
    rw [← isBigO_norm_left] at hv' ⊢
    simpa using hv'.trans (isLittleO_exp_neg_mul_rpow_atTop hv _).isBigO
  hg_top r := by
    obtain ⟨v, hv, hv'⟩ := isBigO_atTop_Gk
    rw [← isBigO_norm_left] at hv' ⊢
    simpa using hv'.trans (isLittleO_exp_neg_mul_rpow_atTop hv _).isBigO

lemma isStrong_fePair : IsStrongFEPair fePair where
  hf₀ := rfl
  hg₀ := rfl

/-- The completed L-function `Λ(f, s)` of the level-32 newform (up to the normalisation
`Λ(s) = (√32/(2π))^s Γ(s) L(f, s)`), entire. -/
noncomputable def Λk : ℂ → ℂ := fePair.Λ

theorem differentiable_Λk : Differentiable ℂ Λk := isStrong_fePair.differentiable_Λ

/-- `Λk 1 = ∫_{0}^{∞} Gk > 0`. -/
theorem Λk_one : ∃ r : ℝ, 0 < r ∧ Λk 1 = r := by
  have hM := isStrong_fePair.hasMellin 1
  have hconv := hM.1
  have hval := hM.2
  simp only [MellinConvergent, mellin, sub_self, Complex.cpow_zero, one_smul] at hconv hval
  have hint : IntegrableOn Gk (Ioi 0) := by
    have := hconv.re
    simpa [fePair] using this
  refine ⟨∫ x in Ioi 0, Gk x, ?_, ?_⟩
  · rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
    · have : Function.support Gk ∩ Ioi 0 = Ioi 0 := by
        ext x; simp only [mem_inter_iff, Function.mem_support, mem_Ioi]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨(Gk_pos h).ne', h⟩⟩
      rw [this, Real.volume_Ioi]; exact ENNReal.zero_lt_top
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact (Gk_pos hx).le
  · rw [Λk, ← hval]
    simp only [fePair]
    exact integral_ofReal

/-- The L-function `Lk s = (2π/√32)^s Λk(s) / Γ(s)`. -/
noncomputable def Lk (s : ℂ) : ℂ :=
  ((2 * π / c32 : ℝ) : ℂ) ^ s * Λk s * (Complex.Gamma s)⁻¹

theorem differentiable_Lk : Differentiable ℂ Lk := by
  have h0 : ((2 * π / c32 : ℝ) : ℂ) ≠ 0 := by
    have := c32_pos; exact_mod_cast (by positivity : (2 * π / c32 : ℝ) ≠ 0)
  exact ((differentiable_id.const_cpow (Or.inl h0)).mul differentiable_Λk).mul
    Complex.differentiable_one_div_Gamma

theorem Lk_one_ne_zero : Lk 1 ≠ 0 := by
  obtain ⟨r, hr, h⟩ := Λk_one
  simp only [Lk, Complex.cpow_one, Complex.Gamma_one, inv_one, mul_one, h]
  have := c32_pos
  exact mul_ne_zero (by exact_mod_cast (by positivity : (2 * π / c32 : ℝ) ≠ 0))
    (by exact_mod_cast hr.ne')

/-- **Analytic rank 0**: the entire function `Lk` has order of vanishing `0` at `s = 1`. -/
theorem analyticOrderAt_Lk_one : analyticOrderAt Lk 1 = 0 :=
  (differentiable_Lk.analyticAt 1).analyticOrderAt_eq_zero.2 Lk_one_ne_zero

end BSDTrackA.CM32
