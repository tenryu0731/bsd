import BsdB.SumSqUnique
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum

/-!
# Track B: `y² = x³ + x` (conductor 64) — point counts, local factors and the
Dirichlet-coefficient interface for Mathlib's `LFunction`

* `gauss_E₁`: for `p ≡ 1 (mod 4)`, `#E₁(𝔽_p) = p + 1 - ε · 2 (-1)^m a` where `p = a² + 4m²`,
  `a ≡ 1 (mod 4)` and `ε = (2/p)` (`= 1` iff `p ≡ 1 (mod 8)`).
  Proof: rescaling `x ↦ i x` gives `∑ χ(x³ + x) = χ(i) ∑ χ(x³ - x)`, and `χ(i) = χ(2)` because
  `(1 + i)² = 2i`.
* local factors of `E₁` at every prime, and a generic Euler-product coefficient lemma valid for
  any Weierstrass curve over `ℚ`.
* `LFunction_E₁_eq_of'`: interface theorem in the same shape as `LFunction_E₃_eq_of'`.
-/

namespace BsdB

open IsDedekindDomain NumberField Rat.HeightOneSpectrum WeierstrassCurve ArithmeticFunction
  Filter

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-! ### Point count of `y² = x³ + x` over `𝔽_p`, `p ≡ 1 (mod 4)` -/

/-- The sign `(2/p)` for `p ≡ 1 (mod 4)`. -/
def eps8 (p : ℕ) : ℤ := if p % 8 = 1 then 1 else -1

theorem gauss_E₁ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    ∃ a m : ℤ, (p : ℤ) = a ^ 2 + 4 * m ^ 2 ∧ a % 4 = 1 ∧
      (Nat.card (Ecx (1 : ZMod p)).toAffine.Point : ℤ) =
        p + 1 - eps8 p * (2 * (-1) ^ m.natAbs * a) := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨a, m, h1, h2, h3⟩ := gauss_E₃ p hp
  refine ⟨a, m, h1, h2, ?_⟩
  obtain ⟨i, hi'⟩ : IsSquare (-1 : ZMod p) := FiniteField.isSquare_neg_one_iff.mpr (by
    rw [ZMod.card]; omega)
  have hi : i ^ 2 = -1 := by rw [sq]; exact hi'.symm
  have hi0 : i ≠ 0 := by rintro rfl; simp at hi
  have hcard3 := card_points_sum (F := ZMod p) hF (c := -1) (by norm_num)
  have hcard1 := card_points_sum (F := ZMod p) hF (c := 1) (by norm_num)
  rw [ZMod.card, sum_eq_jac] at hcard3 hcard1
  rw [show (EF (ZMod p)) = (Ecx (-1 : ZMod p)).toAffine from rfl, hcard3] at h3
  have hJneg : jac (-1 : ZMod p) = quadraticChar (ZMod p) i * jac (1 : ZMod p) := by
    rw [show (-1 : ZMod p) = 1 * i ^ 2 by rw [hi]; ring, jac_mul_sq 1 hi0]
  -- `χ(i) = χ(2) = ε`
  have h2ne : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero hF
  have h1i : (1 + i) ≠ 0 := by
    intro h
    have : i = -1 := by linear_combination h
    rw [this] at hi
    apply h2ne
    linear_combination hi
  have hchi2i : quadraticChar (ZMod p) 2 * quadraticChar (ZMod p) i = 1 := by
    rw [← map_mul, show (2 : ZMod p) * i = (1 + i) ^ 2 by linear_combination -hi]
    exact quadraticChar_sq_one' h1i
  have hchi2 : quadraticChar (ZMod p) 2 = eps8 p := by
    rw [quadraticChar_two hF, ZMod.card, ZMod.χ₈_nat_eq_if_mod_eight, eps8]
    have : p % 2 = 1 := by omega
    by_cases h8 : p % 8 = 1
    · simp [h8, this]
    · have : ¬ (p % 8 = 7) := by omega
      simp [h8, this, ‹p % 2 = 1›]
  have hchii : quadraticChar (ZMod p) i = eps8 p := by
    have hsq := quadraticChar_sq_one h2ne
    rw [← hchi2]
    calc quadraticChar (ZMod p) i
        = quadraticChar (ZMod p) 2 ^ 2 * quadraticChar (ZMod p) i := by rw [hsq, one_mul]
      _ = quadraticChar (ZMod p) 2 := by rw [sq, mul_assoc, hchi2i, mul_one]
  have hsqi := quadraticChar_sq_one hi0
  have hJ1 : jac (1 : ZMod p) = eps8 p * jac (-1 : ZMod p) := by
    rw [hJneg, ← mul_assoc, ← hchii, ← sq, hsqi, one_mul]
  rw [hcard1, hJ1]
  have : jac (-1 : ZMod p) = -(2 * (-1) ^ m.natAbs * a) := by linarith
  rw [this]; ring

/-! ### Local factors of `E₁` -/

variable (v : HeightOneSpectrum (𝓞 ℚ))

lemma E₁_eq_Ecx_baseChange :
    E₁.baseChange (v.adicCompletion ℚ) =
      (Ecx (1 : v.adicCompletionIntegers ℚ)).baseChange (v.adicCompletion ℚ) := by
  ext <;> simp [E₁, Ecx, WeierstrassCurve.baseChange]

/-- Local factor of `y² = x³ + x` at `p = 2`: `1`. -/
theorem E₁_localPolynomial_of_prime_two (hp : (placePrime v : ℕ) = 2) :
    (E₁.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) = 1 := by
  rw [E₁_eq_Ecx_baseChange]
  apply localPolynomial_Ecx_of_irreducible_two isUnit_one
  have := irreducible_placePrime v
  rw [hp] at this
  exact_mod_cast this

open Polynomial in
/-- Local factor of `y² = x³ + x` at `p ≡ 1 (mod 4)`. -/
theorem E₁_localPolynomial_of_prime_one_mod_four (hp : (placePrime v : ℕ) % 4 = 1) :
    ∃ a m : ℤ, ((placePrime v : ℕ) : ℤ) = a ^ 2 + 4 * m ^ 2 ∧ a % 4 = 1 ∧
      (E₁.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) =
        1 - C (eps8 (placePrime v : ℕ) * (2 * (-1) ^ m.natAbs * a)) * X +
          C ((placePrime v : ℕ) : ℤ) * X ^ 2 := by
  classical
  set R := v.adicCompletionIntegers ℚ
  set p : ℕ := (placePrime v : ℕ)
  have hk : ringChar (IsLocalRing.ResidueField R) ≠ 2 := by
    rw [ringChar_residueField]; omega
  obtain ⟨a, m, h1, h2, h3⟩ := gauss_E₁ p hp
  refine ⟨a, m, h1, h2, ?_⟩
  rw [E₁_eq_Ecx_baseChange, localPolynomial_of_isUnit_Δ (Ecx (1 : R))
    (isUnit_Δ_Ecx isUnit_one (isUnit_two_of_ringChar R hk)), card_residueField, Ecx_map]
  have hcard : Nat.card (Ecx ((IsLocalRing.residue R) 1)).toAffine.Point =
      Nat.card (Ecx (1 : ZMod p)).toAffine.Point := by
    rw [← card_point_map_ringEquiv _ (residueFieldEquiv v), Ecx_map']
    congr 3
    simp
  rw [hcard, h3]
  simp only [p]
  ring

/-! ### Generic: Dirichlet coefficients of `W.LFunction` for any `W / ℚ` -/

/-- The local power series of `W` at the place `v`. -/
noncomputable abbrev psW (W : WeierstrassCurve ℚ) (v : HeightOneSpectrum (𝓞 ℚ)) :
    PowerSeries ℤ :=
  (W.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)

lemma constantCoeff_psW (W : WeierstrassCurve ℚ) (v : HeightOneSpectrum (𝓞 ℚ)) :
    PowerSeries.constantCoeff (psW W v) = 1 := by
  simp [psW, WeierstrassCurve.localPowerSeries]

lemma LFunction_eq_eulerProduct (W : WeierstrassCurve ℚ) :
    W.LFunction = eulerProduct fun v ↦ ofPowerSeries ((placePrime v : Nat.Primes) : ℕ) (psW W v) := by
  unfold WeierstrassCurve.LFunction WeierstrassCurve.localEulerFactor
  simp_rw [card_residueField]

/-- `W.LFunction` is multiplicative for every Weierstrass curve over `ℚ`. -/
theorem isMultiplicative_LFunction (W : WeierstrassCurve ℚ) : W.LFunction.IsMultiplicative := by
  rw [LFunction_eq_eulerProduct]
  apply isMultiplicative_eulerProduct
  intro v
  exact isMultiplicative_ofPowerSeries_of_isPrimePow _ (placePrime v).property.isPrimePow _
    (constantCoeff_psW W v)

/-- `W.LFunction (p ^ k)` is the `k`-th coefficient of the local power series at `p`. -/
theorem LFunction_prime_pow (W : WeierstrassCurve ℚ) (v : HeightOneSpectrum (𝓞 ℚ)) (k : ℕ) :
    W.LFunction (((placePrime v : Nat.Primes) : ℕ) ^ k) = PowerSeries.coeff k (psW W v) := by
  classical
  have hp : ((placePrime v : Nat.Primes) : ℕ).Prime := (placePrime v).property
  rw [LFunction_eq_eulerProduct]
  obtain ⟨s, hs1, hs2⟩ := ((tendsTo_eulerProduct_ofPowerSeries
    (fun v ↦ ((placePrime v : Nat.Primes) : ℕ)) (psW W) (constantCoeff_psW W)
    (((placePrime v : Nat.Primes) : ℕ) ^ k)).and (eventually_ge_atTop {v})).exists
  rw [← hs1]
  have hv : v ∈ s := Finset.singleton_subset_iff.mp hs2
  rw [← Finset.mul_prod_erase s _ hv, mul_apply_prime_pow_of_delta hp,
    ofPowerSeries_apply_pow hp.one_lt]
  apply prod_delta hp
  intro w hw j
  apply ofPowerSeries_delta hp (placePrime w).property _ _ (constantCoeff_psW W w)
  intro h
  apply Finset.ne_of_mem_erase hw
  exact primesEquiv.injective (Subtype.ext h.symm)

/-! ### Coefficients of the local power series of `E₁` -/

lemma psW_eq (W : WeierstrassCurve ℚ) (v : HeightOneSpectrum (𝓞 ℚ)) :
    psW W v = PowerSeries.invOfUnit
      ((W.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) :
        PowerSeries ℤ) 1 := rfl

lemma coeff_psE₁_two (hp : ((placePrime v : Nat.Primes) : ℕ) = 2) (k : ℕ) :
    PowerSeries.coeff k (psW E₁ v) = if k = 0 then 1 else 0 := by
  rw [psW_eq, E₁_localPolynomial_of_prime_two v hp]
  have h : PowerSeries.invOfUnit (((1 : Polynomial ℤ)) : PowerSeries ℤ) 1 = 1 := by
    have := PowerSeries.mul_invOfUnit (((1 : Polynomial ℤ)) : PowerSeries ℤ) 1 (by simp)
    simpa using this
  rw [h, PowerSeries.coeff_one]

lemma coeff_psE₁_three (hp : ((placePrime v : Nat.Primes) : ℕ) % 4 = 3) :
    PowerSeries.coeff 0 (psW E₁ v) = 1 ∧ PowerSeries.coeff 1 (psW E₁ v) = 0 ∧
      ∀ k, PowerSeries.coeff (k + 2) (psW E₁ v) =
        0 * PowerSeries.coeff (k + 1) (psW E₁ v) +
          (-(((placePrime v : Nat.Primes) : ℕ) : ℤ)) * PowerSeries.coeff k (psW E₁ v) := by
  have hpoly : (1 + Polynomial.C (((placePrime v : Nat.Primes) : ℕ) : ℤ) * Polynomial.X ^ 2 :
      Polynomial ℤ) = 1 - Polynomial.C 0 * Polynomial.X +
        Polynomial.C (((placePrime v : Nat.Primes) : ℕ) : ℤ) * Polynomial.X ^ 2 := by simp
  rw [psW_eq, E₁_localPolynomial_of_prime_three_mod_four v hp, hpoly]
  have h := coeff_inv_quadratic 0 (((placePrime v : Nat.Primes) : ℕ) : ℤ)
  refine ⟨h.1, h.2.1, fun k ↦ ?_⟩
  rw [h.2.2 k]; ring

lemma coeff_psE₁_one (hp : ((placePrime v : Nat.Primes) : ℕ) % 4 = 1) :
    ∃ a m : ℤ, ((placePrime v : Nat.Primes) : ℕ) = a ^ 2 + 4 * m ^ 2 ∧ a % 4 = 1 ∧
      PowerSeries.coeff 0 (psW E₁ v) = 1 ∧
      PowerSeries.coeff 1 (psW E₁ v) =
        eps8 (placePrime v : ℕ) * (2 * (-1) ^ m.natAbs * a) ∧
      ∀ k, PowerSeries.coeff (k + 2) (psW E₁ v) =
        (eps8 (placePrime v : ℕ) * (2 * (-1) ^ m.natAbs * a)) *
            PowerSeries.coeff (k + 1) (psW E₁ v) +
          (-(((placePrime v : Nat.Primes) : ℕ) : ℤ)) * PowerSeries.coeff k (psW E₁ v) := by
  obtain ⟨a, m, h1, h2, h3⟩ := E₁_localPolynomial_of_prime_one_mod_four v hp
  refine ⟨a, m, h1, h2, ?_⟩
  rw [psW_eq, h3]
  have h := coeff_inv_quadratic (eps8 (placePrime v : ℕ) * (2 * (-1) ^ m.natAbs * a))
    (((placePrime v : Nat.Primes) : ℕ) : ℤ)
  refine ⟨h.1, h.2.1, fun k ↦ ?_⟩
  rw [h.2.2 k]; ring

/-! ### The interface theorem for `E₁` -/

/-- **Dirichlet coefficients of `L(E, s)` for `E : y² = x³ + x`.**
Any multiplicative `c` satisfying these local recursions agrees with Mathlib's `E₁.LFunction`
on all `n ≥ 1`. -/
theorem LFunction_E₁_eq_of' (c : ℕ → ℤ) (hc1 : c 1 = 1)
    (hcmul : ∀ m n, Nat.Coprime m n → c (m * n) = c m * c n)
    (h2 : ∀ k, c (2 ^ (k + 1)) = 0)
    (h3 : ∀ p : ℕ, p.Prime → p % 4 = 3 →
      c p = 0 ∧ ∀ k, c (p ^ (k + 2)) = -(p : ℤ) * c (p ^ k))
    (h1 : ∀ p : ℕ, p.Prime → p % 4 = 1 →
      (∃ a m : ℤ, (p : ℤ) = a ^ 2 + 4 * m ^ 2 ∧ a % 4 = 1 ∧
        c p = (if p % 8 = 1 then 1 else -1) * (2 * (-1) ^ m.natAbs * a)) ∧
      ∀ k, c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - (p : ℤ) * c (p ^ k)) :
    ∀ n, 0 < n → E₁.LFunction n = c n := by
  have hpp : ∀ p, p.Prime → ∀ k, E₁.LFunction (p ^ k) = c (p ^ k) := by
    intro p hp
    set v : HeightOneSpectrum (𝓞 ℚ) := primesEquiv.symm ⟨p, hp⟩
    have hv : ((placePrime v : Nat.Primes) : ℕ) = p :=
      congrArg Subtype.val (primesEquiv.apply_symm_apply (⟨p, hp⟩ : Nat.Primes))
    have hL : ∀ k, E₁.LFunction (p ^ k) = PowerSeries.coeff k (psW E₁ v) := by
      intro k; rw [← LFunction_prime_pow E₁ v k, hv]
    simp_rw [hL]
    rcases hp.eq_two_or_odd with rfl | hodd
    · apply seq_eq _ _ 0 0
      · simp [coeff_psE₁_two v hv, hc1]
      · simpa [coeff_psE₁_two v hv] using (h2 0).symm
      · intro k; simp [coeff_psE₁_two v hv]
      · intro k; simpa using h2 (k + 1)
    · have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases h4 with h4 | h4
      · obtain ⟨a, m, ha1, ha2, e0, e1, erec⟩ := coeff_psE₁_one v (hv ▸ h4)
        rw [hv] at ha1 erec e1
        obtain ⟨b, n, hb1, hb2, hcp⟩ := (h1 p hp h4).1
        obtain ⟨rfl, hmn⟩ := sum_sq_unique hp ha1 hb1 ha2 hb2
        have hcp' : c p = eps8 p * (2 * (-1) ^ m.natAbs * a) := by rw [hcp, hmn, eps8]
        apply seq_eq _ _ (eps8 p * (2 * (-1) ^ m.natAbs * a)) (-(p : ℤ))
        · simp [e0, hc1]
        · simp [e1, hcp']
        · exact erec
        · intro k; rw [(h1 p hp h4).2 k, hcp']; ring
      · obtain ⟨e0, e1, erec⟩ := coeff_psE₁_three v (hv ▸ h4)
        rw [hv] at erec
        apply seq_eq _ _ 0 (-(p : ℤ))
        · simp [e0, hc1]
        · simp [e1, (h3 p hp h4).1]
        · exact erec
        · intro k; rw [(h3 p hp h4).2 k]; ring
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp _ => exact fun _ ↦ hpp p hp k
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | one => intro _; rw [(isMultiplicative_LFunction E₁).map_one, hc1]
  | coprime a b ha hb hab iha ihb =>
    intro _
    rw [(isMultiplicative_LFunction E₁).map_mul_of_coprime hab, hcmul a b hab,
      iha (by omega), ihb (by omega)]

end BsdB
