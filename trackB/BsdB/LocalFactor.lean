import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import BsdB.PointCount
import BsdB.RightTriangle

/-!
# Track B, step 4: Mathlib's local L-factor of a curve with good reduction

For a DVR `R` with fraction field `K` and an integral Weierstrass curve `W₀ / R` whose
discriminant is a unit, we compute Mathlib's `WeierstrassCurve.localPolynomial`
(defined through an arbitrary *chosen* minimal model) as `1 - a T + q T²`
with `a = q + 1 - #W₀(k)`. Specialised to `y² = x³ + x` with `q ≡ 3 (mod 4)` this gives
the local factor `1 + q T²`.
-/

namespace BsdB

open WeierstrassCurve Polynomial
open scoped WithZero

section PointCountInvariance

variable {F : Type*} [Field F]

/-- The equation of `C • W` at `(X, Y)` is the equation of `W` at the transformed point. -/
lemma equation_variableChange_iff (W : WeierstrassCurve F) (C : VariableChange F) (X Y : F) :
    (C • W).toAffine.Equation X Y ↔
      W.toAffine.Equation (C.u ^ 2 * X + C.r) (C.u ^ 3 * Y + C.u ^ 2 * C.s * X + C.t) := by
  rw [Affine.equation_iff', Affine.equation_iff', variableChange_def]
  simp only [Units.val_inv_eq_inv_val]
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  constructor <;> intro h
  · have : (C.u : F)⁻¹ ^ 6 * ((C.u ^ 3 * Y + C.u ^ 2 * C.s * X + C.t) ^ 2 +
        W.a₁ * (C.u ^ 2 * X + C.r) * (C.u ^ 3 * Y + C.u ^ 2 * C.s * X + C.t) +
        W.a₃ * (C.u ^ 3 * Y + C.u ^ 2 * C.s * X + C.t) -
        ((C.u ^ 2 * X + C.r) ^ 3 + W.a₂ * (C.u ^ 2 * X + C.r) ^ 2 +
          W.a₄ * (C.u ^ 2 * X + C.r) + W.a₆)) = 0 := by
      rw [← h]; field_simp; ring
    simpa [hu] using this
  · rw [← mul_zero ((C.u : F)⁻¹ ^ 6), ← h]; field_simp; ring

/-- Point counts are invariant under change of variables. -/
theorem card_point_variableChange (W : WeierstrassCurve F) [W.IsElliptic]
    (C : VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  have e1 := Affine.nonsingularPointEquiv (W' := (C • W).toAffine)
  have e2 := Affine.nonsingularPointEquiv (W' := W.toAffine)
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  let φ : {xy : F × F // (C • W).toAffine.Nonsingular xy.1 xy.2} ≃
      {xy : F × F // W.toAffine.Nonsingular xy.1 xy.2} :=
    { toFun := fun P => ⟨(C.u ^ 2 * P.1.1 + C.r, C.u ^ 3 * P.1.2 + C.u ^ 2 * C.s * P.1.1 + C.t),
        Affine.equation_iff_nonsingular.mp
          ((equation_variableChange_iff W C _ _).mp (Affine.equation_iff_nonsingular.mpr P.2))⟩
      invFun := fun Q => ⟨((Q.1.1 - C.r) / C.u ^ 2,
          (Q.1.2 - C.s * (Q.1.1 - C.r) - C.t) / C.u ^ 3),
        Affine.equation_iff_nonsingular.mp ((equation_variableChange_iff W C _ _).mpr (by
          have := Affine.equation_iff_nonsingular.mpr Q.2
          convert this using 2 <;> field_simp <;> ring))⟩
      left_inv := fun P => by ext <;> simp <;> field_simp <;> ring
      right_inv := fun Q => by ext <;> simp <;> field_simp <;> ring }
  exact Nat.card_congr (e1.trans ((Equiv.optionCongr φ).trans e2.symm))

end PointCountInvariance

section GoodReduction

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

open IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum

lemma valuation_eq_one_iff_unit (x : K) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) x = 1 ↔
      ∃ b : R, IsUnit b ∧ algebraMap R K b = x := by
  have := congrArg (x ∈ ·) (mker_valuation_eq_isUnitSubmonoid (A := R) (K := K))
  simp only [MonoidHom.mem_mker, Submonoid.mem_map, eq_iff_iff] at this
  simpa [IsUnit.mem_submonoid_iff] using this

variable {R}

lemma valuation_Δ_baseChange (W₀ : WeierstrassCurve R) (hΔ : IsUnit W₀.Δ) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (W₀.baseChange K).Δ = 1 := by
  rw [valuation_eq_one_iff_unit]
  exact ⟨W₀.Δ, hΔ, by simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]⟩

instance isIntegral_baseChange (W₀ : WeierstrassCurve R) : IsIntegral R (W₀.baseChange K) :=
  ⟨⟨W₀, rfl⟩⟩

lemma isMinimal_of_isUnit_Δ (W₀ : WeierstrassCurve R) (hΔ : IsUnit W₀.Δ) :
    IsMinimal R (W₀.baseChange K) := by
  refine ⟨⟨by simp only [one_smul]; infer_instance, fun j _ _ => ?_⟩⟩
  simp only [one_smul]
  rw [← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral R (W₀.baseChange K),
    valuation_Δ_baseChange W₀ hΔ]
  exact (valuation_Δ_aux R _).2

/-- The chosen minimal model of a curve with an integral model of unit discriminant
has good reduction, and its reduction has as many points as the reduction of `W₀`. -/
theorem minimal_goodReduction_and_card (W₀ : WeierstrassCurve R) (hΔ : IsUnit W₀.Δ) :
    ∃ h : ((W₀.baseChange K).minimal R).HasGoodReduction R,
      Nat.card (((W₀.baseChange K).minimal R).reduction R).toAffine.Point =
        Nat.card (W₀.map (residue R)).toAffine.Point := by
  set W := W₀.baseChange K
  set C₀ := (W.exists_isMinimal R).choose
  have hW' : (W.minimal R) = C₀ • W := rfl
  have hmin := (inferInstance : IsMinimal R (W.minimal R))
  obtain ⟨hint', hmax⟩ := hmin.val_Δ_maximal
  rw [one_smul] at hint'
  -- the minimal model's discriminant has valuation 1
  have := hint'
  have e1 : C₀⁻¹ • W.minimal R = W := by rw [hW', inv_smul_smul]
  have hval : valuation K (IsDiscreteValuationRing.maximalIdeal R) (W.minimal R).Δ = 1 := by
    have hj : (fun C : VariableChange K => IsIntegral R (C • W.minimal R)) C₀⁻¹ := by
      simp only [e1]; infer_instance
    have hle : (fun C : VariableChange K => valuation_Δ_aux R (C • W.minimal R)) 1 ≤
        (fun C : VariableChange K => valuation_Δ_aux R (C • W.minimal R)) C₀⁻¹ := by
      simp only [one_smul, e1]
      rw [← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral R W,
        valuation_Δ_baseChange W₀ hΔ]
      exact (valuation_Δ_aux R _).2
    have h2 := hmax hj hle
    simp only [one_smul, e1] at h2
    rw [← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral R W,
      valuation_Δ_aux_eq_of_isIntegral R (W.minimal R), valuation_Δ_baseChange W₀ hΔ] at h2
    have hle1 := (valuation_Δ_aux R (W.minimal R)).2
    rw [valuation_Δ_aux_eq_of_isIntegral R (W.minimal R)] at hle1
    exact le_antisymm hle1 h2
  have hgood : (W.minimal R).HasGoodReduction R := ⟨hval⟩
  refine ⟨hgood, ?_⟩
  -- the change of variables has unit `u`
  have hu : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C₀.u : K) = 1 := by
    have h12 := hval
    rw [hW', variableChange_Δ, map_mul, valuation_Δ_baseChange W₀ hΔ, mul_one, map_pow,
      Units.val_inv_eq_inv_val, map_inv₀] at h12
    set v := valuation K (IsDiscreteValuationRing.maximalIdeal R) (C₀.u : K)
    have hv0 : v ≠ 0 := by simp [v]
    rcases lt_trichotomy v 1 with h | h | h
    · exfalso
      have : v⁻¹ ^ 12 > 1 := one_lt_pow₀ (one_lt_inv_iff₀.mpr ⟨pos_iff_ne_zero.mpr hv0, h⟩)
        (by norm_num)
      rw [h12] at this; exact lt_irrefl _ this
    · exact h
    · exfalso
      have : v⁻¹ ^ 12 < 1 := pow_lt_one₀ zero_le (inv_lt_one_of_one_lt₀ h) (by norm_num)
      rw [h12] at this; exact lt_irrefl _ this
  obtain ⟨b, hb, hbu⟩ := (valuation_eq_one_iff_unit R _).mp hu
  obtain ⟨CR, hCR⟩ := variableChange_integral_of_u_integral (W := W) (W' := W.minimal R)
    hW'.symm (u := hb.unit) (by simpa using hbu)
  -- identify the integral model of the minimal model
  have hmodel : integralModel R (W.minimal R) = CR • W₀ := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    change (integralModel R (W.minimal R)).baseChange K = (CR • W₀).baseChange K
    rw [baseChange_integralModel_eq, hW', ← hCR]
    exact map_variableChange W₀ CR (algebraMap R K)
  have : (W₀.map (residue R)).IsElliptic := ⟨by rw [map_Δ]; exact hΔ.map _⟩
  rw [reduction, hmodel, ← map_variableChange, card_point_variableChange]

/-- **Mathlib's local polynomial at a place of good reduction.** -/
theorem localPolynomial_of_isUnit_Δ (W₀ : WeierstrassCurve R) (hΔ : IsUnit W₀.Δ) :
    (W₀.baseChange K).localPolynomial R =
      1 - C ((Nat.card (ResidueField R) : ℤ) + 1 - Nat.card (W₀.map (residue R)).toAffine.Point)
        * X + C (Nat.card (ResidueField R) : ℤ) * X ^ 2 := by
  obtain ⟨hgood, hcard⟩ := minimal_goodReduction_and_card (K := K) W₀ hΔ
  rw [localPolynomial, if_pos hgood, hcard]

/-! ### The curves `y² = x³ + c x` with `c` a unit -/

variable (R) in
lemma isUnit_two_of_ringChar (hk : ringChar (ResidueField R) ≠ 2) : IsUnit (2 : R) := by
  rw [← residue_ne_zero_iff_isUnit, map_ofNat]
  exact Ring.two_ne_zero hk

lemma Ecx_map (c : R) {A : Type*} [CommRing A] (φ : R →+* A) : (Ecx c).map φ = Ecx (φ c) := by
  ext <;> simp [Ecx]

lemma isUnit_Δ_Ecx {c : R} (hc : IsUnit c) (h2 : IsUnit (2 : R)) : IsUnit (Ecx c).Δ := by
  rw [Ecx_Δ, show (-64 : R) * c ^ 3 = -(2 ^ 6 * c ^ 3) by ring]
  exact ((h2.pow 6).mul (hc.pow 3)).neg

/-- **Local factor of `y² = x³ + c x` at a place of residue characteristic `≠ 2` with
`#k ≡ 3 (mod 4)`**: Mathlib's `localPolynomial` is `1 + q T²` (supersingular, `a = 0`). -/
theorem localPolynomial_Ecx_of_three_mod_four [Finite (ResidueField R)] {c : R} (hc : IsUnit c)
    (hk : ringChar (ResidueField R) ≠ 2) (h3 : Nat.card (ResidueField R) % 4 = 3) :
    ((Ecx c).baseChange K).localPolynomial R =
      1 + C (Nat.card (ResidueField R) : ℤ) * X ^ 2 := by
  classical
  have : Fintype (ResidueField R) := Fintype.ofFinite _
  rw [localPolynomial_of_isUnit_Δ (Ecx c) (isUnit_Δ_Ecx hc (isUnit_two_of_ringChar R hk)),
    Ecx_map, card_points_c hk (by rwa [← Nat.card_eq_fintype_card])
      ((residue_ne_zero_iff_isUnit c).mpr hc), ← Nat.card_eq_fintype_card]
  simp

end GoodReduction

/-! ### Specialisation to `E₃ : y² = x³ - x` and `E₁ : y² = x³ + x` over `ℚ` -/

open IsDedekindDomain NumberField

lemma E₃_eq_Ecx : E₃ = Ecx (-1 : ℚ) := rfl

lemma E₁_eq_Ecx : E₁ = Ecx (1 : ℚ) := rfl

/-- For every finite place `v` of `ℚ` whose residue field is finite of odd order `q ≡ 3 (mod 4)`,
the local polynomial of `y² = x³ - x` used in Mathlib's `WeierstrassCurve.LFunction`
is `1 + q T²`. -/
theorem E₃_localPolynomial (v : HeightOneSpectrum (𝓞 ℚ))
    [Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))]
    (hk : ringChar (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ≠ 2)
    (h3 : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) % 4 = 3) :
    (E₃.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) =
      1 + C (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) : ℤ) * X ^ 2 := by
  have hE : E₃.baseChange (v.adicCompletion ℚ) =
      (Ecx (-1 : v.adicCompletionIntegers ℚ)).baseChange (v.adicCompletion ℚ) := by
    ext <;> simp [E₃, Ecx, WeierstrassCurve.baseChange]
  rw [hE]
  exact localPolynomial_Ecx_of_three_mod_four isUnit_one.neg hk h3

/-- Same for `y² = x³ + x`. -/
theorem E₁_localPolynomial (v : HeightOneSpectrum (𝓞 ℚ))
    [Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))]
    (hk : ringChar (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ≠ 2)
    (h3 : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) % 4 = 3) :
    (E₁.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) =
      1 + C (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) : ℤ) * X ^ 2 := by
  have hE : E₁.baseChange (v.adicCompletion ℚ) =
      (Ecx (1 : v.adicCompletionIntegers ℚ)).baseChange (v.adicCompletion ℚ) := by
    ext <;> simp [E₁, Ecx, WeierstrassCurve.baseChange]
  rw [hE]
  exact localPolynomial_Ecx_of_three_mod_four isUnit_one hk h3

end BsdB
