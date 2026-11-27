import BsdB.Rank36
import BsdB.E1Coeff
import BsdB.LocalFactorBad
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Track B: `y² = x³ - 36x` — local factors at every prime and the Dirichlet-coefficient
interface for Mathlib's `LFunction`

* `p = 2, 3`: additive reduction, local factor `1` (`localPolynomial_eq_one_of_val`; at `2` the
  would-be good model with `u = 2` is excluded by `c₄_ne_four_mul_unit`).
* `p ≡ 3 (mod 4)`, `p ≠ 3`: `1 + pT²`.
* `p ≡ 1 (mod 4)`: `1 - (p/3)(2/p) 2(-1)^m a T + pT²`, via `x ↦ 6x`, which gives
  `∑ χ(x³ - 36x) = χ(6) ∑ χ(x³ - x)`, and quadratic reciprocity for `(3/p)`.
-/

namespace BsdB

open IsDedekindDomain NumberField Rat.HeightOneSpectrum WeierstrassCurve ArithmeticFunction
  Filter IsDiscreteValuationRing IsLocalRing WithZero IsDedekindDomain.HeightOneSpectrum
open scoped WithZero

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-! ### Point count over `𝔽_p`, `p ≡ 1 (mod 4)` -/

/-- The sign `(p/3)` (`= (3/p)` for `p ≡ 1 (mod 4)`). -/
def eps3 (p : ℕ) : ℤ := if p % 3 = 1 then 1 else -1

lemma quadraticChar_two_eq_eps8 (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    quadraticChar (ZMod p) 2 = eps8 p := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  rw [quadraticChar_two hF, ZMod.card, ZMod.χ₈_nat_eq_if_mod_eight, eps8]
  have : p % 2 = 1 := by omega
  by_cases h8 : p % 8 = 1
  · simp [h8, this]
  · have : ¬ (p % 8 = 7) := by omega
    simp [h8, this, ‹p % 2 = 1›]

lemma quadraticChar_three_eq_eps3 (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    quadraticChar (ZMod p) 3 = eps3 p := by
  have hpp : p.Prime := Fact.out
  have hp3 : p ≠ 3 := by omega
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).mp this
    exact hp3 this
  have hrec := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := p) (q := 3) hp (by norm_num)
  have hmod : ((p : ℕ) : ZMod 3) = ((p % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod p 3).symm
  have hp3' : p % 3 = 1 ∨ p % 3 = 2 := by
    have : p % 3 ≠ 0 := by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp (Nat.dvd_of_mod_eq_zero h)
      exact hp3 this.symm
    omega
  push_cast at hrec
  rcases hp3' with h | h
  · rw [(quadraticChar_one_iff_isSquare h3).mpr, eps3, if_pos h]
    rw [hrec, hmod, h]
    exact ⟨1, by norm_num⟩
  · rw [quadraticChar_neg_one_iff_not_isSquare.mpr, eps3, if_neg (by omega)]
    rw [hrec, hmod, h]
    decide

theorem gauss_E₃₆ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    ∃ a m : ℤ, (p : ℤ) = a ^ 2 + 4 * m ^ 2 ∧ a % 4 = 1 ∧
      (Nat.card (Ecx (-36 : ZMod p)).toAffine.Point : ℤ) =
        p + 1 - eps3 p * (eps8 p * (2 * (-1) ^ m.natAbs * a)) := by
  have hpp : p.Prime := Fact.out
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨a, m, h1, h2, h3⟩ := gauss_E₃ p hp
  refine ⟨a, m, h1, h2, ?_⟩
  have h6 : (6 : ZMod p) ≠ 0 := by
    intro h
    have : ((6 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have hle := Nat.le_of_dvd (by norm_num) this
    interval_cases p <;> first | omega | exact absurd hpp Nat.not_prime_one | exact absurd hpp (by norm_num) | exact absurd this (by norm_num)
  have h36 : (-36 : ZMod p) ≠ 0 := by
    rw [show (-36 : ZMod p) = -(6 ^ 2) by norm_num, neg_ne_zero]
    exact pow_ne_zero 2 h6
  have hcard3 := card_points_sum (F := ZMod p) hF (c := -1) (by norm_num)
  have hcard36 := card_points_sum (F := ZMod p) hF (c := -36) h36
  rw [ZMod.card, sum_eq_jac] at hcard3 hcard36
  rw [show (EF (ZMod p)) = (Ecx (-1 : ZMod p)).toAffine from rfl, hcard3] at h3
  have hJ : jac (-36 : ZMod p) = quadraticChar (ZMod p) 6 * jac (-1 : ZMod p) := by
    rw [show (-36 : ZMod p) = -1 * 6 ^ 2 by norm_num, jac_mul_sq (-1) h6]
  have hχ6 : quadraticChar (ZMod p) 6 = eps3 p * eps8 p := by
    rw [show (6 : ZMod p) = 2 * 3 by norm_num, map_mul, quadraticChar_two_eq_eps8 p hp,
      quadraticChar_three_eq_eps3 p hp, mul_comm]
  rw [hcard36, hJ, hχ6]
  have : jac (-1 : ZMod p) = -(2 * (-1) ^ m.natAbs * a) := by linarith
  rw [this]; ring

/-! ### Local factors of `E₃₆` -/

variable (v : HeightOneSpectrum (𝓞 ℚ))

lemma E₃₆_c₄ : E₃₆.c₄ = 1728 := by
  simp [E₃₆, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; norm_num

lemma E₃₆_eq_Ecx_baseChange :
    E₃₆.baseChange (v.adicCompletion ℚ) =
      (Ecx (-36 : v.adicCompletionIntegers ℚ)).baseChange (v.adicCompletion ℚ) := by
  ext <;> simp [E₃₆, Ecx, WeierstrassCurve.baseChange] <;> norm_cast

lemma E₃₆_baseChange_Δ :
    (E₃₆.baseChange (v.adicCompletion ℚ)).Δ = (2 : v.adicCompletion ℚ) ^ 12 * 3 ^ 6 := by
  rw [show E₃₆.baseChange (v.adicCompletion ℚ) = E₃₆.map (algebraMap ℚ (v.adicCompletion ℚ))
    from rfl, map_Δ, E₃₆_Δ]
  norm_num

lemma E₃₆_baseChange_c₄ :
    (E₃₆.baseChange (v.adicCompletion ℚ)).c₄ = (2 : v.adicCompletion ℚ) ^ 6 * 3 ^ 3 := by
  rw [show E₃₆.baseChange (v.adicCompletion ℚ) = E₃₆.map (algebraMap ℚ (v.adicCompletion ℚ))
    from rfl, map_c₄, E₃₆_c₄]
  norm_num

lemma val_of_irreducible {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {π : R} (hπ : Irreducible π) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K π) = exp (-1 : ℤ) := by
  rw [valuation_of_algebraMap]
  exact intValuation_singleton _ hπ.ne_zero hπ.maximalIdeal_eq

lemma val_of_unit {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {b : R} (hb : IsUnit b) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K b) = 1 :=
  (valuation_eq_one_iff_unit R _).mpr ⟨b, hb, rfl⟩

/-- Local factor of `y² = x³ - 36x` at `p = 3`: `1`. -/
theorem E₃₆_localPolynomial_of_prime_three (hp : (placePrime v : ℕ) = 3) :
    (E₃₆.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) = 1 := by
  set R := v.adicCompletionIntegers ℚ
  set K := v.adicCompletion ℚ
  have h3 : Irreducible (3 : R) := by
    have := irreducible_placePrime v
    rw [hp] at this
    exact_mod_cast this
  have h2 : IsUnit (2 : R) := isUnit_two_of_ringChar R (by rw [ringChar_residueField, hp]; norm_num)
  have hv3 : valuation K (IsDiscreteValuationRing.maximalIdeal R) (3 : K) = exp (-1 : ℤ) := by
    rw [← map_ofNat (algebraMap R K) 3]; exact val_of_irreducible h3
  have hv2 : valuation K (IsDiscreteValuationRing.maximalIdeal R) (2 : K) = 1 := by
    rw [← map_ofNat (algebraMap R K) 2]; exact val_of_unit h2
  apply localPolynomial_eq_one_of_val _ 6 3
  · rw [E₃₆_baseChange_Δ, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hv2, hv3,
      one_pow, one_mul, ← exp_nsmul]; norm_num
  · rw [E₃₆_baseChange_c₄, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hv2, hv3,
      one_pow, one_mul, ← exp_nsmul]; norm_num
  · intro a ha; omega
  · intro a _; omega

/-- Local factor of `y² = x³ - 36x` at `p = 2`: `1`. -/
theorem E₃₆_localPolynomial_of_prime_two (hp : (placePrime v : ℕ) = 2) :
    (E₃₆.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) = 1 := by
  set R := v.adicCompletionIntegers ℚ
  set K := v.adicCompletion ℚ
  have h2 : Irreducible (2 : R) := by
    have := irreducible_placePrime v
    rw [hp] at this
    exact_mod_cast this
  have h3 : IsUnit (3 : R) := by
    rw [← residue_ne_zero_iff_isUnit]
    rw [show (3 : R) = 2 + 1 by norm_num, map_add, residue_two_eq_zero h2, zero_add, map_one]
    exact one_ne_zero
  have hv2 : valuation K (IsDiscreteValuationRing.maximalIdeal R) (2 : K) = exp (-1 : ℤ) := by
    rw [← map_ofNat (algebraMap R K) 2]; exact val_of_irreducible h2
  have hv3 : valuation K (IsDiscreteValuationRing.maximalIdeal R) (3 : K) = 1 := by
    rw [← map_ofNat (algebraMap R K) 3]; exact val_of_unit h3
  apply localPolynomial_eq_one_of_val _ 12 6
  · rw [E₃₆_baseChange_Δ, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hv2, hv3,
      one_pow, mul_one, ← exp_nsmul]; norm_num
  · rw [E₃₆_baseChange_c₄, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hv2, hv3,
      one_pow, mul_one, ← exp_nsmul]; norm_num
  · intro a ha hc
    have ha' : a = -1 := by omega
    subst ha'
    set W' := (E₃₆.baseChange K).minimal R
    have hint' : IsIntegral R W' := by
      have := (inferInstance : IsMinimal R W').val_Δ_maximal.1
      simpa using this
    set W₀ := integralModel R W'
    have hW₀ : algebraMap R K W₀.c₄ = W'.c₄ := integralModel_c₄_eq R W'
    have hv4 : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K 4) =
        valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K W₀.c₄) := by
      rw [hW₀, hc, show (4 : R) = 2 * 2 by norm_num, map_mul, Valuation.map_mul,
        val_of_irreducible h2, ← exp_add]
      norm_num
    obtain ⟨u, hu⟩ := associated_of_valuation_eq _ _ hv4
    rw [Units.smul_def, Algebra.smul_def, ← map_mul] at hu
    have := IsFractionRing.injective R K hu
    exact c₄_ne_four_mul_unit W₀ h2 u.isUnit (by rw [← this]; ring)
  · intro a _; omega

lemma isUnit_natCast_of_ringChar {R : Type*} [CommRing R] [IsLocalRing R] (n : ℕ)
    (h : ¬ ringChar (ResidueField R) ∣ n) : IsUnit (n : R) := by
  rw [← residue_ne_zero_iff_isUnit, map_natCast]
  intro h0
  exact h ((CharP.cast_eq_zero_iff (ResidueField R) (ringChar (ResidueField R)) n).mp h0)

lemma isUnit_neg36 (hp2 : (placePrime v : ℕ) ≠ 2) (hp3 : (placePrime v : ℕ) ≠ 3) :
    IsUnit (-36 : v.adicCompletionIntegers ℚ) := by
  have h := isUnit_natCast_of_ringChar (R := v.adicCompletionIntegers ℚ) 36 (by
    rw [ringChar_residueField]
    intro hd
    have hpp := (placePrime v).property
    have h36 : (36 : ℕ) = 2 ^ 2 * 3 ^ 2 := by norm_num
    rw [h36] at hd
    rcases (Nat.Prime.dvd_mul hpp).mp hd with h | h
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow h))
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).mp (hpp.dvd_of_dvd_pow h)))
  have : (-36 : v.adicCompletionIntegers ℚ) = -((36 : ℕ) : v.adicCompletionIntegers ℚ) := by
    push_cast; ring
  rw [this]; exact h.neg

open Polynomial in
/-- Local factor of `y² = x³ - 36x` at `p ≡ 3 (mod 4)`, `p ≠ 3`: `1 + pT²`. -/
theorem E₃₆_localPolynomial_of_prime_three_mod_four (hp : (placePrime v : ℕ) % 4 = 3)
    (hp3 : (placePrime v : ℕ) ≠ 3) :
    (E₃₆.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) =
      1 + C ((placePrime v : ℕ) : ℤ) * X ^ 2 := by
  have hk : ringChar (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ≠ 2 := by
    rw [ringChar_residueField]; omega
  rw [E₃₆_eq_Ecx_baseChange, localPolynomial_Ecx_of_three_mod_four
    (isUnit_neg36 v (by omega) hp3) hk (by rw [card_residueField]; exact hp), card_residueField]

open Polynomial in
/-- Local factor of `y² = x³ - 36x` at `p ≡ 1 (mod 4)`. -/
theorem E₃₆_localPolynomial_of_prime_one_mod_four (hp : (placePrime v : ℕ) % 4 = 1) :
    ∃ a m : ℤ, ((placePrime v : ℕ) : ℤ) = a ^ 2 + 4 * m ^ 2 ∧ a % 4 = 1 ∧
      (E₃₆.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) =
        1 - C (eps3 (placePrime v : ℕ) * (eps8 (placePrime v : ℕ) * (2 * (-1) ^ m.natAbs * a))) * X +
          C ((placePrime v : ℕ) : ℤ) * X ^ 2 := by
  classical
  set R := v.adicCompletionIntegers ℚ
  set p : ℕ := (placePrime v : ℕ)
  have hk : ringChar (IsLocalRing.ResidueField R) ≠ 2 := by
    rw [ringChar_residueField]; omega
  obtain ⟨a, m, h1, h2, h3⟩ := gauss_E₃₆ p hp
  refine ⟨a, m, h1, h2, ?_⟩
  rw [E₃₆_eq_Ecx_baseChange, localPolynomial_of_isUnit_Δ (Ecx (-36 : R))
    (isUnit_Δ_Ecx (isUnit_neg36 v (by omega) (by omega)) (isUnit_two_of_ringChar R hk)),
    card_residueField, Ecx_map]
  have hcard : Nat.card (Ecx ((IsLocalRing.residue R) (-36))).toAffine.Point =
      Nat.card (Ecx (-36 : ZMod p)).toAffine.Point := by
    rw [← card_point_map_ringEquiv _ (residueFieldEquiv v), Ecx_map']
    congr 3
    simp only [map_neg, map_ofNat]
  rw [hcard, h3]
  simp only [p]
  ring

/-! ### Coefficients and the interface theorem -/

lemma coeff_psW_of_one (W : WeierstrassCurve ℚ)
    (h : (W.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) = 1)
    (k : ℕ) : PowerSeries.coeff k (psW W v) = if k = 0 then 1 else 0 := by
  rw [psW_eq, h]
  have h1 : PowerSeries.invOfUnit (((1 : Polynomial ℤ)) : PowerSeries ℤ) 1 = 1 := by
    have := PowerSeries.mul_invOfUnit (((1 : Polynomial ℤ)) : PowerSeries ℤ) 1 (by simp)
    simpa using this
  rw [h1, PowerSeries.coeff_one]

/-- **Dirichlet coefficients of `L(E, s)` for `E : y² = x³ - 36x`.** -/
theorem LFunction_E₃₆_eq_of' (c : ℕ → ℤ) (hc1 : c 1 = 1)
    (hcmul : ∀ m n, Nat.Coprime m n → c (m * n) = c m * c n)
    (h2 : ∀ k, c (2 ^ (k + 1)) = 0)
    (h3' : ∀ k, c (3 ^ (k + 1)) = 0)
    (h3 : ∀ p : ℕ, p.Prime → p % 4 = 3 → p ≠ 3 →
      c p = 0 ∧ ∀ k, c (p ^ (k + 2)) = -(p : ℤ) * c (p ^ k))
    (h1 : ∀ p : ℕ, p.Prime → p % 4 = 1 →
      (∃ a m : ℤ, (p : ℤ) = a ^ 2 + 4 * m ^ 2 ∧ a % 4 = 1 ∧
        c p = (if p % 3 = 1 then 1 else -1) *
          ((if p % 8 = 1 then 1 else -1) * (2 * (-1) ^ m.natAbs * a))) ∧
      ∀ k, c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - (p : ℤ) * c (p ^ k)) :
    ∀ n, 0 < n → E₃₆.LFunction n = c n := by
  have hpp : ∀ p, p.Prime → ∀ k, E₃₆.LFunction (p ^ k) = c (p ^ k) := by
    intro p hp
    set v : HeightOneSpectrum (𝓞 ℚ) := primesEquiv.symm ⟨p, hp⟩
    have hv : ((placePrime v : Nat.Primes) : ℕ) = p :=
      congrArg Subtype.val (primesEquiv.apply_symm_apply (⟨p, hp⟩ : Nat.Primes))
    have hL : ∀ k, E₃₆.LFunction (p ^ k) = PowerSeries.coeff k (psW E₃₆ v) := by
      intro k; rw [← LFunction_prime_pow E₃₆ v k, hv]
    simp_rw [hL]
    by_cases hp2 : p = 2
    · subst hp2
      have e := coeff_psW_of_one v E₃₆ (E₃₆_localPolynomial_of_prime_two v hv)
      apply seq_eq _ _ 0 0
      · simp [e, hc1]
      · simpa [e] using (h2 0).symm
      · intro k; simp [e]
      · intro k; simpa using h2 (k + 1)
    by_cases hp3 : p = 3
    · subst hp3
      have e := coeff_psW_of_one v E₃₆ (E₃₆_localPolynomial_of_prime_three v hv)
      apply seq_eq _ _ 0 0
      · simp [e, hc1]
      · simpa [e] using (h3' 0).symm
      · intro k; simp [e]
      · intro k; simpa using h3' (k + 1)
    have hodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
    have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases h4 with h4 | h4
    · obtain ⟨a, m, ha1, ha2, hpoly⟩ := E₃₆_localPolynomial_of_prime_one_mod_four v (hv ▸ h4)
      rw [hv] at ha1 hpoly
      have hq := coeff_inv_quadratic (eps3 p * (eps8 p * (2 * (-1) ^ m.natAbs * a))) (p : ℤ)
      rw [← hpoly, ← psW_eq] at hq
      obtain ⟨b, n, hb1, hb2, hcp⟩ := (h1 p hp h4).1
      obtain ⟨rfl, hmn⟩ := sum_sq_unique hp ha1 hb1 ha2 hb2
      have hcp' : c p = eps3 p * (eps8 p * (2 * (-1) ^ m.natAbs * a)) := by
        rw [hcp, hmn, eps3, eps8]
      apply seq_eq _ _ (eps3 p * (eps8 p * (2 * (-1) ^ m.natAbs * a))) (-(p : ℤ))
      · simp [hq.1, hc1]
      · simp [hq.2.1, hcp']
      · intro k; rw [hq.2.2 k]; ring
      · intro k; rw [(h1 p hp h4).2 k, hcp']; ring
    · have hpoly := E₃₆_localPolynomial_of_prime_three_mod_four v (hv ▸ h4) (hv ▸ hp3)
      rw [hv] at hpoly
      have hpoly' : (1 + Polynomial.C ((p : ℕ) : ℤ) * Polynomial.X ^ 2 : Polynomial ℤ) =
          1 - Polynomial.C 0 * Polynomial.X + Polynomial.C ((p : ℕ) : ℤ) * Polynomial.X ^ 2 := by
        simp
      have hq := coeff_inv_quadratic 0 (p : ℤ)
      rw [← hpoly', ← hpoly, ← psW_eq] at hq
      apply seq_eq _ _ 0 (-(p : ℤ))
      · simp [hq.1, hc1]
      · simp [hq.2.1, (h3 p hp h4 hp3).1]
      · intro k; rw [hq.2.2 k]; ring
      · intro k; rw [(h3 p hp h4 hp3).2 k]; ring
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp _ => exact fun _ ↦ hpp p hp k
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | one => intro _; rw [(isMultiplicative_LFunction E₃₆).map_one, hc1]
  | coprime a b ha hb hab iha ihb =>
    intro _
    rw [(isMultiplicative_LFunction E₃₆).map_mul_of_coprime hab, hcmul a b hab,
      iha (by omega), ihb (by omega)]

end BsdB
