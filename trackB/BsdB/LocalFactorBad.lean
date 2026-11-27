import BsdB.LocalFactorTwo

/-!
# Track B: local factor `1` at places of additive reduction, from valuations alone

`localPolynomial_eq_one_of_val`: if `v(Δ) = exp(-n)`, `v(c₄) = exp(-k)` and no change of
variables can make `Δ` a unit (resp. `c₄` a unit while keeping the model integral), then
Mathlib's `localPolynomial` is `1`.

`c₄_ne_four_mul_unit`: over a DVR in which `2` is a uniformizer, no integral Weierstrass
equation has `c₄ = 4 u` with `u` a unit (`b₂ = a₁² + 4a₂` has valuation `0` or `≥ 2`).
-/

namespace BsdB

open WeierstrassCurve Polynomial IsDiscreteValuationRing IsLocalRing
  IsDedekindDomain.HeightOneSpectrum WithZero
open scoped WithZero

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem localPolynomial_eq_one_of_val (W : WeierstrassCurve K) (n k : ℤ)
    (hΔ : valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ = exp (-n))
    (hc₄ : valuation K (IsDiscreteValuationRing.maximalIdeal R) W.c₄ = exp (-k))
    (hgood : ∀ a : ℤ, -12 * a - n = 0 →
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (W.minimal R).c₄ = exp (-4 * a - k) →
        False)
    (hmult : ∀ a : ℤ, -12 * a - n ≤ 0 → -4 * a - k ≠ 0) :
    W.localPolynomial R = 1 := by
  classical
  set C₀ := (W.exists_isMinimal R).choose
  have hW' : W.minimal R = C₀ • W := rfl
  set v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have hu0 : (C₀.u : K) ≠ 0 := C₀.u.ne_zero
  set a := log (v C₀.u)
  have hva : v C₀.u = exp a := (exp_log (by simpa [v] using hu0)).symm
  have hvui : v ((C₀.u⁻¹ : Kˣ) : K) = exp (-a) := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hva, exp_neg]
  have hΔ' : v (W.minimal R).Δ = exp (-12 * a - n) := by
    rw [hW', variableChange_Δ, Valuation.map_mul, Valuation.map_pow, hvui, hΔ, ← exp_nsmul,
      ← exp_add]
    congr 1; simp; ring
  have hc₄' : v (W.minimal R).c₄ = exp (-4 * a - k) := by
    rw [hW', variableChange_c₄, Valuation.map_mul, Valuation.map_pow, hvui, hc₄, ← exp_nsmul,
      ← exp_add]
    congr 1; simp; ring
  have hint : v (W.minimal R).Δ ≤ 1 := by
    have := (valuation_Δ_aux R (W.minimal R)).2
    rwa [valuation_Δ_aux_eq_of_isIntegral] at this
  rw [hΔ', exp_le_one_iff] at hint
  have hng : ¬ (W.minimal R).HasGoodReduction R := by
    intro h
    have := h.goodReduction
    rw [hΔ', ← exp_zero, exp_injective.eq_iff] at this
    exact hgood a this hc₄'
  have hnm : ¬ (W.minimal R).HasMultiplicativeReduction R := by
    intro h
    have := h.multiplicativeReduction
    rw [hc₄', ← exp_zero, exp_injective.eq_iff] at this
    exact hmult a hint this
  have hns : ¬ (W.minimal R).HasSplitMultiplicativeReduction R :=
    fun h => hnm h.toHasMultiplicativeReduction
  rw [localPolynomial, if_neg hng, if_neg hns, if_neg hnm]

lemma residue_two_eq_zero (h2 : Irreducible (2 : R)) : residue R 2 = 0 :=
  (residue_eq_zero_iff _).mpr ((mem_maximalIdeal _).mpr h2.not_isUnit)

theorem c₄_ne_four_mul_unit (W₀ : WeierstrassCurve R) (h2 : Irreducible (2 : R)) {u : R}
    (hu : IsUnit u) : W₀.c₄ ≠ 4 * u := by
  intro h
  have h20 := residue_two_eq_zero h2
  have h4 : residue R 4 = 0 := by
    rw [show (4 : R) = 2 * 2 by norm_num, map_mul, h20, zero_mul]
  have hc : W₀.b₂ ^ 2 = 4 * (u + 6 * W₀.b₄) := by
    have : W₀.c₄ = W₀.b₂ ^ 2 - 24 * W₀.b₄ := rfl
    linear_combination h.symm.trans this |>.symm
  have hw : residue R (u + 6 * W₀.b₄) ≠ 0 := by
    rw [map_add, map_mul, show (6 : R) = 2 * 3 by norm_num, map_mul, h20, zero_mul, zero_mul,
      add_zero]
    exact (residue_ne_zero_iff_isUnit _).mpr hu
  have hb₂ : W₀.b₂ = W₀.a₁ ^ 2 + 4 * W₀.a₂ := rfl
  by_cases ha : residue R W₀.a₁ = 0
  · obtain ⟨α, hα⟩ : (2 : R) ∣ W₀.a₁ := by
      have hmem : W₀.a₁ ∈ IsLocalRing.maximalIdeal R := (residue_eq_zero_iff _).mp ha
      rw [h2.maximalIdeal_eq] at hmem
      exact Ideal.mem_span_singleton.mp hmem
    have h40 : (4 : R) ≠ 0 := by
      rw [show (4 : R) = 2 * 2 by norm_num]; exact mul_ne_zero h2.ne_zero h2.ne_zero
    have e : (4 : R) * (4 * (α ^ 2 + W₀.a₂) ^ 2) = 4 * (u + 6 * W₀.b₄) := by
      rw [← hc, hb₂, hα]; ring
    have e' := mul_left_cancel₀ h40 e
    apply hw
    rw [← e', map_mul, h4, zero_mul]
  · have : residue R (W₀.b₂ ^ 2) ≠ 0 := by
      rw [hb₂, map_pow, map_add, map_mul, h4, zero_mul, add_zero]
      exact pow_ne_zero _ (pow_ne_zero _ ha)
    apply this
    rw [hc, map_mul, h4, zero_mul]

end BsdB
