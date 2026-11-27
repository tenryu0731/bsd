import BsdB.Rank25
import BsdB.E36Coeff

/-!
# Track B: `y² = x³ - 25x` — local factors at every prime and the Dirichlet-coefficient
interface for Mathlib's `LFunction`

* `p = 2, 5`: additive reduction, local factor `1` (`localPolynomial_eq_one_of_val`).
* `p ≡ 3 (mod 4)`: `1 + pT²`.
* `p ≡ 1 (mod 4)`, `p ≠ 5`: `1 - (p/5) 2(-1)^m a T + pT²`, via `x ↦ 5x`, which gives
  `∑ χ(x³ - 25x) = χ(5) ∑ χ(x³ - x)`, and quadratic reciprocity for `(5/p)`.
-/

namespace BsdB

open IsDedekindDomain NumberField Rat.HeightOneSpectrum WeierstrassCurve ArithmeticFunction
  Filter IsDiscreteValuationRing IsLocalRing WithZero IsDedekindDomain.HeightOneSpectrum
open scoped WithZero

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-! ### Point count over `𝔽_p`, `p ≡ 1 (mod 4)`, `p ≠ 5` -/

/-- The sign `(p/5)` (`= (5/p)` by quadratic reciprocity). -/
def eps5 (p : ℕ) : ℤ := if p % 5 = 1 ∨ p % 5 = 4 then 1 else -1

lemma sq5_1 : IsSquare ((1 : ℕ) : ZMod 5) := by decide
lemma sq5_4 : IsSquare ((4 : ℕ) : ZMod 5) := by decide
lemma sq5_2 : ¬ IsSquare ((2 : ℕ) : ZMod 5) := by decide
lemma sq5_3 : ¬ IsSquare ((3 : ℕ) : ZMod 5) := by decide

lemma quadraticChar_five_eq_eps5 (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp5 : p ≠ 5) :
    quadraticChar (ZMod p) 5 = eps5 p := by
  have hpp : p.Prime := Fact.out
  have h5 : (5 : ZMod p) ≠ 0 := by
    intro h
    have : ((5 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp5 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_five).mp this)
  have := Fact.mk Nat.prime_five
  have hrec := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p) (by norm_num)
    (by omega)
  have hmod : ((p : ℕ) : ZMod 5) = ((p % 5 : ℕ) : ZMod 5) := (ZMod.natCast_mod p 5).symm
  have hp5' : p % 5 ≠ 0 := by
    intro h
    exact hp5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hpp).mp (Nat.dvd_of_mod_eq_zero h)).symm
  push_cast at hrec
  by_cases hsq : p % 5 = 1 ∨ p % 5 = 4
  · rw [(quadraticChar_one_iff_isSquare h5).mpr, eps5, if_pos hsq]
    rw [← hrec, hmod]
    rcases hsq with h | h <;> rw [h]
    · exact sq5_1
    · exact sq5_4
  · rw [quadraticChar_neg_one_iff_not_isSquare.mpr, eps5, if_neg hsq]
    rw [← hrec, hmod]
    have : p % 5 = 2 ∨ p % 5 = 3 := by omega
    rcases this with h | h <;> rw [h]
    · exact sq5_2
    · exact sq5_3

theorem gauss_E₂₅ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp5 : p ≠ 5) :
    ∃ a m : ℤ, (p : ℤ) = a ^ 2 + 4 * m ^ 2 ∧ a % 4 = 1 ∧
      (Nat.card (Ecx (-25 : ZMod p)).toAffine.Point : ℤ) =
        p + 1 - eps5 p * (2 * (-1) ^ m.natAbs * a) := by
  have hpp : p.Prime := Fact.out
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨a, m, h1, h2, h3⟩ := gauss_E₃ p hp
  refine ⟨a, m, h1, h2, ?_⟩
  have h5 : (5 : ZMod p) ≠ 0 := by
    intro h
    have : ((5 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp5 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_five).mp this)
  have h25 : (-25 : ZMod p) ≠ 0 := by
    rw [show (-25 : ZMod p) = -(5 ^ 2) by norm_num, neg_ne_zero]
    exact pow_ne_zero 2 h5
  have hcard3 := card_points_sum (F := ZMod p) hF (c := -1) (by norm_num)
  have hcard25 := card_points_sum (F := ZMod p) hF (c := -25) h25
  rw [ZMod.card, sum_eq_jac] at hcard3 hcard25
  rw [show (EF (ZMod p)) = (Ecx (-1 : ZMod p)).toAffine from rfl, hcard3] at h3
  have hJ : jac (-25 : ZMod p) = quadraticChar (ZMod p) 5 * jac (-1 : ZMod p) := by
    rw [show (-25 : ZMod p) = -1 * 5 ^ 2 by norm_num, jac_mul_sq (-1) h5]
  rw [hcard25, hJ, quadraticChar_five_eq_eps5 p hp hp5]
  have : jac (-1 : ZMod p) = -(2 * (-1) ^ m.natAbs * a) := by linarith
  rw [this]; ring

/-! ### Local factors of `E₂₅` -/

variable (v : HeightOneSpectrum (𝓞 ℚ))

lemma E₂₅_c₄ : E₂₅.c₄ = 1200 := by
  simp [E₂₅, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; norm_num

lemma E₂₅_eq_Ecx_baseChange :
    E₂₅.baseChange (v.adicCompletion ℚ) =
      (Ecx (-25 : v.adicCompletionIntegers ℚ)).baseChange (v.adicCompletion ℚ) := by
  ext <;> simp [E₂₅, Ecx, WeierstrassCurve.baseChange] <;> norm_cast

lemma E₂₅_baseChange_Δ :
    (E₂₅.baseChange (v.adicCompletion ℚ)).Δ = (2 : v.adicCompletion ℚ) ^ 6 * 5 ^ 6 := by
  rw [show E₂₅.baseChange (v.adicCompletion ℚ) = E₂₅.map (algebraMap ℚ (v.adicCompletion ℚ))
    from rfl, map_Δ, E₂₅_Δ]
  norm_num

lemma E₂₅_baseChange_c₄ :
    (E₂₅.baseChange (v.adicCompletion ℚ)).c₄ = (2 : v.adicCompletion ℚ) ^ 4 * 3 * 5 ^ 2 := by
  rw [show E₂₅.baseChange (v.adicCompletion ℚ) = E₂₅.map (algebraMap ℚ (v.adicCompletion ℚ))
    from rfl, map_c₄, E₂₅_c₄]
  norm_num

/-- Local factor of `y² = x³ - 25x` at `p = 5`: `1`. -/
theorem E₂₅_localPolynomial_of_prime_five (hp : (placePrime v : ℕ) = 5) :
    (E₂₅.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) = 1 := by
  set R := v.adicCompletionIntegers ℚ
  set K := v.adicCompletion ℚ
  have h5 : Irreducible (5 : R) := by
    have := irreducible_placePrime v
    rw [hp] at this
    exact_mod_cast this
  have h2 : IsUnit (2 : R) := by
    have := isUnit_natCast_of_ringChar (R := R) 2 (by rw [ringChar_residueField, hp]; norm_num)
    exact_mod_cast this
  have h3 : IsUnit (3 : R) := by
    have := isUnit_natCast_of_ringChar (R := R) 3 (by rw [ringChar_residueField, hp]; norm_num)
    exact_mod_cast this
  have hv5 : valuation K (IsDiscreteValuationRing.maximalIdeal R) (5 : K) = exp (-1 : ℤ) := by
    rw [← map_ofNat (algebraMap R K) 5]; exact val_of_irreducible h5
  have hv2 : valuation K (IsDiscreteValuationRing.maximalIdeal R) (2 : K) = 1 := by
    rw [← map_ofNat (algebraMap R K) 2]; exact val_of_unit h2
  have hv3 : valuation K (IsDiscreteValuationRing.maximalIdeal R) (3 : K) = 1 := by
    rw [← map_ofNat (algebraMap R K) 3]; exact val_of_unit h3
  apply localPolynomial_eq_one_of_val _ 6 2
  · rw [E₂₅_baseChange_Δ, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hv2, hv5,
      one_pow, one_mul, ← exp_nsmul]; norm_num
  · rw [E₂₅_baseChange_c₄, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow,
      Valuation.map_pow, hv2, hv3, hv5, one_pow, one_mul, one_mul, ← exp_nsmul]; norm_num
  · intro a ha; omega
  · intro a _; omega

/-- Local factor of `y² = x³ - 25x` at `p = 2`: `1`. -/
theorem E₂₅_localPolynomial_of_prime_two (hp : (placePrime v : ℕ) = 2) :
    (E₂₅.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) = 1 := by
  set R := v.adicCompletionIntegers ℚ
  set K := v.adicCompletion ℚ
  have h2 : Irreducible (2 : R) := by
    have := irreducible_placePrime v
    rw [hp] at this
    exact_mod_cast this
  have h3 : IsUnit (3 : R) := by
    have := isUnit_natCast_of_ringChar (R := R) 3 (by rw [ringChar_residueField, hp]; norm_num)
    exact_mod_cast this
  have h5 : IsUnit (5 : R) := by
    have := isUnit_natCast_of_ringChar (R := R) 5 (by rw [ringChar_residueField, hp]; norm_num)
    exact_mod_cast this
  have hv2 : valuation K (IsDiscreteValuationRing.maximalIdeal R) (2 : K) = exp (-1 : ℤ) := by
    rw [← map_ofNat (algebraMap R K) 2]; exact val_of_irreducible h2
  have hv3 : valuation K (IsDiscreteValuationRing.maximalIdeal R) (3 : K) = 1 := by
    rw [← map_ofNat (algebraMap R K) 3]; exact val_of_unit h3
  have hv5 : valuation K (IsDiscreteValuationRing.maximalIdeal R) (5 : K) = 1 := by
    rw [← map_ofNat (algebraMap R K) 5]; exact val_of_unit h5
  apply localPolynomial_eq_one_of_val _ 6 4
  · rw [E₂₅_baseChange_Δ, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hv2, hv5,
      one_pow, mul_one, ← exp_nsmul]; norm_num
  · rw [E₂₅_baseChange_c₄, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow,
      Valuation.map_pow, hv2, hv3, hv5, one_pow, mul_one, mul_one, ← exp_nsmul]; norm_num
  · intro a ha; omega
  · intro a h1 h2; omega

lemma isUnit_neg25 (hp2 : (placePrime v : ℕ) ≠ 2) (hp5 : (placePrime v : ℕ) ≠ 5) :
    IsUnit (-25 : v.adicCompletionIntegers ℚ) := by
  have h := isUnit_natCast_of_ringChar (R := v.adicCompletionIntegers ℚ) 25 (by
    rw [ringChar_residueField]
    intro hd
    have hpp := (placePrime v).property
    rw [show (25 : ℕ) = 5 ^ 2 by norm_num] at hd
    exact hp5 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_five).mp (hpp.dvd_of_dvd_pow hd)))
  have : (-25 : v.adicCompletionIntegers ℚ) = -((25 : ℕ) : v.adicCompletionIntegers ℚ) := by
    push_cast; ring
  rw [this]; exact h.neg

open Polynomial in
/-- Local factor of `y² = x³ - 25x` at `p ≡ 3 (mod 4)`: `1 + pT²`. -/
theorem E₂₅_localPolynomial_of_prime_three_mod_four (hp : (placePrime v : ℕ) % 4 = 3) :
    (E₂₅.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) =
      1 + C ((placePrime v : ℕ) : ℤ) * X ^ 2 := by
  have hk : ringChar (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ≠ 2 := by
    rw [ringChar_residueField]; omega
  rw [E₂₅_eq_Ecx_baseChange, localPolynomial_Ecx_of_three_mod_four
    (isUnit_neg25 v (by omega) (by omega)) hk (by rw [card_residueField]; exact hp),
    card_residueField]

open Polynomial in
/-- Local factor of `y² = x³ - 25x` at `p ≡ 1 (mod 4)`, `p ≠ 5`. -/
theorem E₂₅_localPolynomial_of_prime_one_mod_four (hp : (placePrime v : ℕ) % 4 = 1)
    (hp5 : (placePrime v : ℕ) ≠ 5) :
    ∃ a m : ℤ, ((placePrime v : ℕ) : ℤ) = a ^ 2 + 4 * m ^ 2 ∧ a % 4 = 1 ∧
      (E₂₅.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) =
        1 - C (eps5 (placePrime v : ℕ) * (2 * (-1) ^ m.natAbs * a)) * X +
          C ((placePrime v : ℕ) : ℤ) * X ^ 2 := by
  classical
  set R := v.adicCompletionIntegers ℚ
  set p : ℕ := (placePrime v : ℕ)
  have hk : ringChar (IsLocalRing.ResidueField R) ≠ 2 := by
    rw [ringChar_residueField]; omega
  obtain ⟨a, m, h1, h2, h3⟩ := gauss_E₂₅ p hp hp5
  refine ⟨a, m, h1, h2, ?_⟩
  rw [E₂₅_eq_Ecx_baseChange, localPolynomial_of_isUnit_Δ (Ecx (-25 : R))
    (isUnit_Δ_Ecx (isUnit_neg25 v (by omega) hp5) (isUnit_two_of_ringChar R hk)),
    card_residueField, Ecx_map]
  have hcard : Nat.card (Ecx ((IsLocalRing.residue R) (-25))).toAffine.Point =
      Nat.card (Ecx (-25 : ZMod p)).toAffine.Point := by
    rw [← card_point_map_ringEquiv _ (residueFieldEquiv v), Ecx_map']
    congr 3
    simp only [map_neg, map_ofNat]
  rw [hcard, h3]
  simp only [p]
  ring

/-! ### The interface theorem -/

/-- **Dirichlet coefficients of `L(E, s)` for `E : y² = x³ - 25x`.** -/
theorem LFunction_E₂₅_eq_of' (c : ℕ → ℤ) (hc1 : c 1 = 1)
    (hcmul : ∀ m n, Nat.Coprime m n → c (m * n) = c m * c n)
    (h2 : ∀ k, c (2 ^ (k + 1)) = 0)
    (h5 : ∀ k, c (5 ^ (k + 1)) = 0)
    (h3 : ∀ p : ℕ, p.Prime → p % 4 = 3 →
      c p = 0 ∧ ∀ k, c (p ^ (k + 2)) = -(p : ℤ) * c (p ^ k))
    (h1 : ∀ p : ℕ, p.Prime → p % 4 = 1 → p ≠ 5 →
      (∃ a m : ℤ, (p : ℤ) = a ^ 2 + 4 * m ^ 2 ∧ a % 4 = 1 ∧
        c p = (if p % 5 = 1 ∨ p % 5 = 4 then 1 else -1) * (2 * (-1) ^ m.natAbs * a)) ∧
      ∀ k, c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - (p : ℤ) * c (p ^ k)) :
    ∀ n, 0 < n → E₂₅.LFunction n = c n := by
  have hpp : ∀ p, p.Prime → ∀ k, E₂₅.LFunction (p ^ k) = c (p ^ k) := by
    intro p hp
    set v : HeightOneSpectrum (𝓞 ℚ) := primesEquiv.symm ⟨p, hp⟩
    have hv : ((placePrime v : Nat.Primes) : ℕ) = p :=
      congrArg Subtype.val (primesEquiv.apply_symm_apply (⟨p, hp⟩ : Nat.Primes))
    have hL : ∀ k, E₂₅.LFunction (p ^ k) = PowerSeries.coeff k (psW E₂₅ v) := by
      intro k; rw [← LFunction_prime_pow E₂₅ v k, hv]
    simp_rw [hL]
    by_cases hp2 : p = 2
    · subst hp2
      have e := coeff_psW_of_one v E₂₅ (E₂₅_localPolynomial_of_prime_two v hv)
      apply seq_eq _ _ 0 0
      · simp [e, hc1]
      · simpa [e] using (h2 0).symm
      · intro k; simp [e]
      · intro k; simpa using h2 (k + 1)
    by_cases hp5 : p = 5
    · subst hp5
      have e := coeff_psW_of_one v E₂₅ (E₂₅_localPolynomial_of_prime_five v hv)
      apply seq_eq _ _ 0 0
      · simp [e, hc1]
      · simpa [e] using (h5 0).symm
      · intro k; simp [e]
      · intro k; simpa using h5 (k + 1)
    have hodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
    have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases h4 with h4 | h4
    · obtain ⟨a, m, ha1, ha2, hpoly⟩ :=
        E₂₅_localPolynomial_of_prime_one_mod_four v (hv ▸ h4) (hv ▸ hp5)
      rw [hv] at ha1 hpoly
      have hq := coeff_inv_quadratic (eps5 p * (2 * (-1) ^ m.natAbs * a)) (p : ℤ)
      rw [← hpoly, ← psW_eq] at hq
      obtain ⟨b, n, hb1, hb2, hcp⟩ := (h1 p hp h4 hp5).1
      obtain ⟨rfl, hmn⟩ := sum_sq_unique hp ha1 hb1 ha2 hb2
      have hcp' : c p = eps5 p * (2 * (-1) ^ m.natAbs * a) := by
        rw [hcp, hmn, eps5]
      apply seq_eq _ _ (eps5 p * (2 * (-1) ^ m.natAbs * a)) (-(p : ℤ))
      · simp [hq.1, hc1]
      · simp [hq.2.1, hcp']
      · intro k; rw [hq.2.2 k]; ring
      · intro k; rw [(h1 p hp h4 hp5).2 k, hcp']; ring
    · have hpoly := E₂₅_localPolynomial_of_prime_three_mod_four v (hv ▸ h4)
      rw [hv] at hpoly
      have hpoly' : (1 + Polynomial.C ((p : ℕ) : ℤ) * Polynomial.X ^ 2 : Polynomial ℤ) =
          1 - Polynomial.C 0 * Polynomial.X + Polynomial.C ((p : ℕ) : ℤ) * Polynomial.X ^ 2 := by
        simp
      have hq := coeff_inv_quadratic 0 (p : ℤ)
      rw [← hpoly', ← hpoly, ← psW_eq] at hq
      apply seq_eq _ _ 0 (-(p : ℤ))
      · simp [hq.1, hc1]
      · simp [hq.2.1, (h3 p hp h4).1]
      · intro k; rw [hq.2.2 k]; ring
      · intro k; rw [(h3 p hp h4).2 k]; ring
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp _ => exact fun _ ↦ hpp p hp k
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | one => intro _; rw [(isMultiplicative_LFunction E₂₅).map_one, hc1]
  | coprime a b ha hb hab iha ihb =>
    intro _
    rw [(isMultiplicative_LFunction E₂₅).map_mul_of_coprime hab, hcmul a b hab,
      iha (by omega), ihb (by omega)]

end BsdB
