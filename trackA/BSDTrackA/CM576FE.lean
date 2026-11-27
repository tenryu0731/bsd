import BSDTrackA.CM64FE

/-!
# The completed L-function of `y² = x³ - 36x` (conductor 576, root number `-1`)

The newform attached to `y² = x³ - 36x` is the twist of the level-64 form by the character
`(·/3)`. Writing `(n/3) = 2[3|p] + 2[3|q] - 3[3|p][3|q] - 1` for `n = p² + q²`, its value on the
imaginary axis is a combination of four rescaled products of `thA` and `thD`:
`F₆ t = -P + 9 Q - 6 R + 2 S` with
`P = thA (2t) thD (8t)`, `Q = thA (18t) thD (72t)`, `R = thA (18t) thD (8t)`,
`S = thA (2t) thD (72t)`.
The Fricke involution `t ↦ 1/(576 t)` permutes `P ↔ Q`, `R ↔ S` (up to explicit factors), and
`F₆ (1/(576t)) = -576 t² F₆ t`: the root number is `-1`. Hence `Λ₆ 1 = 0`.
-/

open Real Set Filter Asymptotics MeasureTheory HurwitzZeta

namespace BSDTrackA.CM576

open CM32 CM64

/-- `(γt)^{3/2} (δt)^{1/2} = γ r t²` when `γ δ = r²`. -/
lemma rpow_key {γ δ r t : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hr : 0 ≤ r) (hsq : γ * δ = r ^ 2)
    (ht : 0 < t) : (γ * t) ^ (3 / 2 : ℝ) * (δ * t) ^ (1 / 2 : ℝ) = γ * r * t ^ 2 := by
  have h1 : 0 < γ * t := by positivity
  have h2 : 0 < δ * t := by positivity
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h1, Real.rpow_one, mul_assoc,
    ← Real.mul_rpow h1.le h2.le,
    show γ * t * (δ * t) = (r * t) ^ 2 by rw [mul_pow, ← hsq]; ring,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num
  ring

/-- Fricke transform of a rescaled product `thA (α t) · thD (β t)`. -/
lemma fe_piece {N α β γ δ r : ℝ} (hN : 0 < N) (hα : 0 < α) (hβ : 0 < β)
    (hγ : N / (16 * α) = γ) (hδ : N / β = δ) (hr : 0 ≤ r) (hsq : γ * δ = r ^ 2)
    {t : ℝ} (ht : 0 < t) :
    thA (α * (1 / (N * t))) * thD (β * (1 / (N * t))) =
      8 * γ * r * t ^ 2 * (thA (γ * t) * thD (δ * t)) := by
  have hγ0 : 0 < γ := by rw [← hγ]; positivity
  have hδ0 : 0 < δ := by rw [← hδ]; positivity
  have e1 : α * (1 / (N * t)) = 1 / (16 * (γ * t)) := by
    rw [← hγ]; field_simp
  have e2 : β * (1 / (N * t)) = 1 / (δ * t) := by
    rw [← hδ]; field_simp
  rw [e1, e2, thA_functional_equation (by positivity), thD_functional_equation (by positivity)]
  have := rpow_key hγ0 hδ0 hr hsq ht
  calc 8 * (γ * t) ^ (3 / 2 : ℝ) * thA (γ * t) * ((δ * t) ^ (1 / 2 : ℝ) * thD (δ * t))
      = 8 * ((γ * t) ^ (3 / 2 : ℝ) * (δ * t) ^ (1 / 2 : ℝ)) * (thA (γ * t) * thD (δ * t)) := by
        ring
    _ = _ := by rw [this]; ring

/-- `F₆ t = f(it)` for the newform of `y² = x³ - 36x`. -/
noncomputable def F₆ (t : ℝ) : ℝ :=
  -(thA (2 * t) * thD (8 * t)) + 9 * (thA (18 * t) * thD (72 * t))
    - 6 * (thA (18 * t) * thD (8 * t)) + 2 * (thA (2 * t) * thD (72 * t))

/-- The Fricke functional equation with root number `-1`. -/
theorem F₆_functional_equation {t : ℝ} (ht : 0 < t) :
    F₆ (1 / (576 * t)) = -(576 * t ^ 2 * F₆ t) := by
  have hN : (0 : ℝ) < 576 := by norm_num
  have hP := fe_piece (α := 2) (β := 8) (γ := 18) (δ := 72) (r := 36) hN (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht
  have hQ := fe_piece (α := 18) (β := 72) (γ := 2) (δ := 8) (r := 4) hN (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht
  have hR := fe_piece (α := 18) (β := 8) (γ := 2) (δ := 72) (r := 12) hN (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht
  have hS := fe_piece (α := 2) (β := 72) (γ := 18) (δ := 8) (r := 12) hN (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht
  simp only [F₆]
  rw [hP, hQ, hR, hS]
  ring

/-- The rescaled kernel `G₆ x = F₆ (x / 24)`, satisfying `G₆ (1/x) = -x² G₆ x`. -/
noncomputable def G₆ (x : ℝ) : ℝ := F₆ (x / 24)

theorem G₆_functional_equation {x : ℝ} (hx : 0 < x) : G₆ (1 / x) = -(x ^ 2 * G₆ x) := by
  have h := F₆_functional_equation (show 0 < x / 24 by positivity)
  simp only [G₆]
  rw [show 1 / x / 24 = 1 / (576 * (x / 24)) by field_simp; ring, h]
  ring

lemma continuousOn_prod (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (fun x : ℝ ↦ thA (a * x) * thD (b * x)) (Ioi 0) := by
  have h1 : ContinuousOn (fun x : ℝ ↦ thA (a * x)) (Ioi 0) :=
    continuousOn_thA.comp (continuous_const_mul a).continuousOn (fun x (hx : 0 < x) ↦ by
        show 0 < a * x; positivity)
  have h2 : ContinuousOn (fun x : ℝ ↦ thD (b * x)) (Ioi 0) :=
    (continuousOn_evenKernel _).comp (continuous_const_mul b).continuousOn
      (fun x (hx : 0 < x) ↦ by show 0 < b * x; positivity)
  exact h1.mul h2

lemma G₆_eq (x : ℝ) : G₆ x =
    -(thA (1 / 12 * x) * thD (1 / 3 * x)) + 9 * (thA (3 / 4 * x) * thD (3 * x))
      - 6 * (thA (3 / 4 * x) * thD (1 / 3 * x)) + 2 * (thA (1 / 12 * x) * thD (3 * x)) := by
  simp only [G₆, F₆]
  ring_nf

lemma continuousOn_G₆ : ContinuousOn G₆ (Ioi 0) := by
  have e : G₆ = fun x ↦
      -(thA (1 / 12 * x) * thD (1 / 3 * x)) + 9 * (thA (3 / 4 * x) * thD (3 * x))
      - 6 * (thA (3 / 4 * x) * thD (1 / 3 * x)) + 2 * (thA (1 / 12 * x) * thD (3 * x)) :=
    funext G₆_eq
  rw [e]
  have c := continuousOn_prod
  exact (((c _ _ (by norm_num) (by norm_num)).neg.add
    ((c _ _ (by norm_num) (by norm_num)).const_smul (9 : ℝ))).sub
    ((c _ _ (by norm_num) (by norm_num)).const_smul (6 : ℝ))).add
    ((c _ _ (by norm_num) (by norm_num)).const_smul (2 : ℝ))

/-- Each rescaled product decays exponentially at `+∞`. -/
lemma isBigO_prod (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ p, 0 < p ∧ (fun x : ℝ ↦ thA (a * x) * thD (b * x)) =O[atTop] (fun x ↦ rexp (-p * x)) := by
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
  have hA2 := (hA.comp_tendsto (hk (16 * a) (by positivity))).const_mul_left 4
  have hB2 := hB'.comp_tendsto (hk b hb)
  refine ⟨p * (16 * a), by positivity, ?_⟩
  have := hA2.mul hB2
  refine (this.congr' ?_ ?_)
  · filter_upwards with x
    simp only [Function.comp, thA, thD_eq_cosKernel]
    rw [show 16 * a * x = 16 * (a * x) by ring]
  · filter_upwards with x
    simp only [Function.comp, mul_one]
    congr 1; ring

lemma isBigO_rpow_prod (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (r : ℝ) :
    (fun x : ℝ ↦ ((thA (a * x) * thD (b * x) : ℝ) : ℂ)) =O[atTop] (· ^ r) := by
  obtain ⟨v, hv, hv'⟩ := isBigO_prod a b ha hb
  rw [← isBigO_norm_left] at hv' ⊢
  simpa using hv'.trans (isLittleO_exp_neg_mul_rpow_atTop hv _).isBigO

lemma isBigO_rpow_G₆ (r : ℝ) : (fun x : ℝ ↦ (G₆ x : ℂ)) =O[atTop] (· ^ r) := by
  have e : (fun x : ℝ ↦ (G₆ x : ℂ)) = fun x ↦
      -((thA (1 / 12 * x) * thD (1 / 3 * x) : ℝ) : ℂ) +
        9 * ((thA (3 / 4 * x) * thD (3 * x) : ℝ) : ℂ)
      - 6 * ((thA (3 / 4 * x) * thD (1 / 3 * x) : ℝ) : ℂ) +
        2 * ((thA (1 / 12 * x) * thD (3 * x) : ℝ) : ℂ) := by
    funext x; rw [G₆_eq]; push_cast; ring
  rw [e]
  have c := isBigO_rpow_prod
  exact (((c _ _ (by norm_num) (by norm_num) r).neg_left.add
    ((c _ _ (by norm_num) (by norm_num) r).const_mul_left 9)).sub
    ((c _ _ (by norm_num) (by norm_num) r).const_mul_left 6)).add
    ((c _ _ (by norm_num) (by norm_num) r).const_mul_left 2)

/-- The strong FE-pair `(G₆, G₆)` of weight 2 and root number `-1`. -/
noncomputable def fePair : WeakFEPair ℂ where
  f := fun x ↦ (G₆ x : ℂ)
  g := fun x ↦ (G₆ x : ℂ)
  k := 2
  ε := -1
  f₀ := 0
  g₀ := 0
  hf_int := (Complex.continuous_ofReal.comp_continuousOn continuousOn_G₆).locallyIntegrableOn
    measurableSet_Ioi
  hg_int := (Complex.continuous_ofReal.comp_continuousOn continuousOn_G₆).locallyIntegrableOn
    measurableSet_Ioi
  hk := by norm_num
  hε := by norm_num
  h_feq x hx := by
    rw [G₆_functional_equation hx, Real.rpow_two, smul_eq_mul]
    push_cast; ring
  hf_top r := by simpa using isBigO_rpow_G₆ r
  hg_top r := by simpa using isBigO_rpow_G₆ r

lemma isStrong_fePair : IsStrongFEPair fePair where
  hf₀ := rfl
  hg₀ := rfl

/-- The completed L-function of `y² = x³ - 36x`, entire. -/
noncomputable def Λ₆ : ℂ → ℂ := fePair.Λ

theorem differentiable_Λ₆ : Differentiable ℂ Λ₆ := isStrong_fePair.differentiable_Λ

lemma Λ₆_eq_mellin : Λ₆ = mellin (fun x ↦ (G₆ x : ℂ)) := isStrong_fePair.Λ_eq

/-- Root number `-1` forces `Λ₆ 1 = 0`. -/
theorem Λ₆_one : Λ₆ 1 = 0 := by
  have h := fePair.functional_equation 1
  have hs : fePair.symm.Λ = fePair.Λ := by
    rw [isStrong_fePair.symm_Λ_eq, isStrong_fePair.Λ_eq]; rfl
  rw [hs] at h
  have hk : ((fePair.k : ℝ) : ℂ) - 1 = 1 := by simp [fePair]; norm_num
  rw [hk] at h
  have hε : fePair.ε = -1 := rfl
  rw [hε, neg_one_smul] at h
  have : (2 : ℂ) * fePair.Λ 1 = 0 := by linear_combination h
  simpa [Λ₆] using this

/-- The L-function `L₆ s = (2π/24)^s Λ₆(s) / Γ(s)`. -/
noncomputable def L₆ (s : ℂ) : ℂ :=
  ((2 * π / 24 : ℝ) : ℂ) ^ s * Λ₆ s * (Complex.Gamma s)⁻¹

theorem differentiable_L₆ : Differentiable ℂ L₆ := by
  have h0 : ((2 * π / 24 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * π / 24 : ℝ) ≠ 0)
  exact ((differentiable_id.const_cpow (Or.inl h0)).mul differentiable_Λ₆).mul
    Complex.differentiable_one_div_Gamma

theorem L₆_one : L₆ 1 = 0 := by simp [L₆, Λ₆_one]

end BSDTrackA.CM576
