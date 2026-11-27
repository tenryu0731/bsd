import BsdB.LocalFactor

/-!
# Track B, step 5: the local factor of `y² = x³ + c x` at a place where `2` is a uniformizer

If `R` is a DVR in which `2` is irreducible (e.g. the completion of `ℤ` at `2`) and `c ∈ Rˣ`,
then *every* integral model of `y² = x³ + c x` has `ord(Δ) ≡ 6 (mod 12)` and
`ord(c₄) = 4 - 4k` where `ord(Δ) = 6 - 12k`. Hence the (chosen) minimal model has neither
good nor multiplicative reduction, and Mathlib's `localPolynomial` equals `1`.
-/

namespace BsdB

open WeierstrassCurve Polynomial IsDiscreteValuationRing IsLocalRing
  IsDedekindDomain.HeightOneSpectrum WithZero
open scoped WithZero

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

lemma Ecx_c₄ {A : Type*} [CommRing A] (c : A) : (Ecx c).c₄ = -48 * c := by
  simp [Ecx, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring

theorem localPolynomial_Ecx_of_irreducible_two {c : R} (hc : IsUnit c) (h2 : Irreducible (2 : R)) :
    ((Ecx c).baseChange K).localPolynomial R = 1 := by
  classical
  set W := (Ecx c).baseChange K
  set C₀ := (W.exists_isMinimal R).choose
  have hW' : W.minimal R = C₀ • W := rfl
  have hint' : IsIntegral R (W.minimal R) := by
    have := (inferInstance : IsMinimal R (W.minimal R)).val_Δ_maximal.1
    simpa using this
  set v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have hv2 : v (2 : K) = exp (-1 : ℤ) := by
    rw [← map_ofNat (algebraMap R K) 2, valuation_of_algebraMap]
    exact intValuation_singleton _ h2.ne_zero h2.maximalIdeal_eq
  have hvc : v (algebraMap R K c) = 1 := (valuation_eq_one_iff_unit R _).mpr ⟨c, hc, rfl⟩
  have h3 : IsUnit (3 : R) := by
    rw [← residue_ne_zero_iff_isUnit]
    have h20 : residue R 2 = 0 := (residue_eq_zero_iff _).mpr
      ((mem_maximalIdeal _).mpr h2.not_isUnit)
    rw [show (3 : R) = 2 + 1 by norm_num, map_add, h20, zero_add, map_one]
    exact one_ne_zero
  have hv3 : v (3 : K) = 1 := (valuation_eq_one_iff_unit R _).mpr ⟨3, h3, map_ofNat _ 3⟩
  have hu0 : (C₀.u : K) ≠ 0 := C₀.u.ne_zero
  set a := log (v C₀.u)
  have hva : v C₀.u = exp a := (exp_log (by simpa [v] using hu0)).symm
  have hvui : v ((C₀.u⁻¹ : Kˣ) : K) = exp (-a) := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hva, exp_neg]
  have hWΔ : W.Δ = -(2 ^ 6) * (algebraMap R K c) ^ 3 := by
    rw [show W = (Ecx c).map (algebraMap R K) from rfl, map_Δ, Ecx_Δ]
    simp only [map_mul, map_neg, map_pow, map_ofNat]; ring
  have hWc₄ : W.c₄ = -(2 ^ 4 * 3) * algebraMap R K c := by
    rw [show W = (Ecx c).map (algebraMap R K) from rfl, map_c₄, Ecx_c₄]
    simp only [map_mul, map_neg, map_pow, map_ofNat]; ring
  have hΔ : v (W.minimal R).Δ = exp (-12 * a - 6) := by
    rw [hW', variableChange_Δ, hWΔ]
    simp only [Valuation.map_mul, Valuation.map_neg, Valuation.map_pow, hv2, hvc, hvui]
    simp only [one_pow, mul_one, ← exp_nsmul, ← exp_add]
    congr 1; simp; ring
  have hc₄ : v (W.minimal R).c₄ = exp (-4 * a - 4) := by
    rw [hW', variableChange_c₄, hWc₄]
    simp only [Valuation.map_mul, Valuation.map_neg, Valuation.map_pow, hv2, hv3, hvc, hvui]
    simp only [mul_one, ← exp_nsmul, ← exp_add]
    congr 1; simp; ring
  have hint : v (W.minimal R).Δ ≤ 1 := by
    have := (valuation_Δ_aux R (W.minimal R)).2
    rwa [valuation_Δ_aux_eq_of_isIntegral] at this
  rw [hΔ, exp_le_one_iff] at hint
  have hng : ¬ (W.minimal R).HasGoodReduction R := by
    intro h
    have := h.goodReduction
    rw [hΔ, ← exp_zero, exp_injective.eq_iff] at this
    omega
  have hnm : ¬ (W.minimal R).HasMultiplicativeReduction R := by
    intro h
    have := h.multiplicativeReduction
    rw [hc₄, ← exp_zero, exp_injective.eq_iff] at this
    omega
  have hns : ¬ (W.minimal R).HasSplitMultiplicativeReduction R :=
    fun h => hnm h.toHasMultiplicativeReduction
  rw [localPolynomial, if_neg hng, if_neg hns, if_neg hnm]

open IsDedekindDomain NumberField in
/-- At a finite place `v` of `ℚ` where `2` is a uniformizer of the completed integers
(i.e. `v = 2`), the local polynomial of `y² = x³ - x` in Mathlib's `LFunction` is `1`. -/
theorem E₃_localPolynomial_two (v : HeightOneSpectrum (𝓞 ℚ))
    (h2 : Irreducible (2 : v.adicCompletionIntegers ℚ)) :
    (E₃.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) = 1 := by
  have hE : E₃.baseChange (v.adicCompletion ℚ) =
      (Ecx (-1 : v.adicCompletionIntegers ℚ)).baseChange (v.adicCompletion ℚ) := by
    ext <;> simp [E₃, Ecx, WeierstrassCurve.baseChange]
  rw [hE]
  exact localPolynomial_Ecx_of_irreducible_two isUnit_one.neg h2

end BsdB
