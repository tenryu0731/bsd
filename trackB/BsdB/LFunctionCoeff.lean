import BsdB.LocalFactorOne

/-!
# Track B: Dirichlet coefficients of Mathlib's `LFunction` for `y² = x³ - x`

Interface theorem: any `c : ℕ → ℤ` that is multiplicative and satisfies the Hecke-type
recursions at `p = 2`, `p ≡ 3 (mod 4)` and `p ≡ 1 (mod 4)` (with `c p = 2 (-1)^m a` whenever
`p = a² + 4m²`, `a ≡ 1 (mod 4)`) equals `E₃.LFunction` on all `n ≥ 1`.
-/

namespace BsdB

open IsDedekindDomain NumberField Rat.HeightOneSpectrum WeierstrassCurve ArithmeticFunction
  Filter

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-! ### Generic lemmas -/

/-- Coefficients of `1 / (1 - a T + q T²)`. -/
lemma coeff_inv_quadratic (a q : ℤ) :
    PowerSeries.coeff 0 (PowerSeries.invOfUnit
      ((1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2 : Polynomial ℤ) :
        PowerSeries ℤ) 1) = 1 ∧
    PowerSeries.coeff 1 (PowerSeries.invOfUnit
      ((1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2 : Polynomial ℤ) :
        PowerSeries ℤ) 1) = a ∧
    ∀ k, PowerSeries.coeff (k + 2) (PowerSeries.invOfUnit
      ((1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2 : Polynomial ℤ) :
        PowerSeries ℤ) 1) =
      a * PowerSeries.coeff (k + 1) (PowerSeries.invOfUnit
      ((1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2 : Polynomial ℤ) :
        PowerSeries ℤ) 1) -
      q * PowerSeries.coeff k (PowerSeries.invOfUnit
      ((1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2 : Polynomial ℤ) :
        PowerSeries ℤ) 1) := by
  set ψ := PowerSeries.invOfUnit
      ((1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2 : Polynomial ℤ) :
        PowerSeries ℤ) 1 with hψ
  have hφ : ((1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2 :
      Polynomial ℤ) : PowerSeries ℤ) =
      1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2 := by
    rw [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
  have hmul : (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) * ψ
      = 1 := by
    rw [← hφ]; exact PowerSeries.mul_invOfUnit _ _ (by simp)
  have key : ∀ n, PowerSeries.coeff n ψ
      - a * PowerSeries.coeff n (PowerSeries.X * ψ)
      + q * PowerSeries.coeff n (PowerSeries.X ^ 2 * ψ) = PowerSeries.coeff n (1 : PowerSeries ℤ) := by
    intro n
    rw [← hmul, add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, map_add, map_sub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  have h0 : PowerSeries.coeff 0 ψ = 1 := by simp [ψ]
  refine ⟨h0, ?_, fun k ↦ ?_⟩
  · have := key 1
    rw [show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_X_pow_mul'] at this
    simp [h0] at this
    linarith
  · have := key (k + 2)
    rw [show k + 2 = (k + 1) + 1 from rfl, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_X_pow_mul'] at this
    simp at this
    linarith

/-- Two sequences with the same two initial values and the same linear recursion agree. -/
lemma seq_eq (x y : ℕ → ℤ) (A B : ℤ) (h0 : x 0 = y 0) (h1 : x 1 = y 1)
    (hx : ∀ k, x (k + 2) = A * x (k + 1) + B * x k)
    (hy : ∀ k, y (k + 2) = A * y (k + 1) + B * y k) : ∀ k, x k = y k := by
  have : ∀ k, x k = y k ∧ x (k + 1) = y (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨h0, h1⟩
    | succ k ih => exact ⟨ih.2, by rw [hx, hy, ih.1, ih.2]⟩
  exact fun k ↦ (this k).1

/-- If `g (p ^ j) = δ_{j,0}`, then `(f * g) (p ^ k) = f (p ^ k)`. -/
lemma mul_apply_prime_pow_of_delta {p : ℕ} (hp : p.Prime) (f g : ArithmeticFunction ℤ)
    (hg : ∀ j, g (p ^ j) = if j = 0 then 1 else 0) (k : ℕ) : (f * g) (p ^ k) = f (p ^ k) := by
  have hg1 : g 1 = 1 := by simpa using hg 0
  rw [ArithmeticFunction.mul_apply, Finset.sum_eq_single (p ^ k, 1)]
  · simp [hg1]
  · rintro ⟨a, b⟩ hab hne
    rw [Nat.mem_divisorsAntidiagonal] at hab
    obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro_left a hab.1)
    have hj0 : j ≠ 0 := by
      rintro rfl
      apply hne
      simp only [pow_zero, mul_one] at hab
      simp [hab.1]
    simp [hg, hj0]
  · intro h
    exfalso
    apply h
    simp [Nat.mem_divisorsAntidiagonal, hp.ne_zero]

lemma ofPowerSeries_delta {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (f : PowerSeries ℤ) (hf : PowerSeries.constantCoeff f = 1) (j : ℕ) :
    ofPowerSeries q f (p ^ j) = if j = 0 then 1 else 0 := by
  split_ifs with hj
  · subst hj; simp [hf]
  · rw [ofPowerSeries_apply hq.one_lt, Function.extend_apply']
    · rfl
    rintro ⟨m, hm⟩
    rcases m with _ | m
    · have := Nat.one_lt_pow hj hp.one_lt
      simp at hm
      omega
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      exact hpq (hq.pow_inj hp hm).1.symm

lemma prod_delta {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (F : ι → ArithmeticFunction ℤ)
    (hF : ∀ i ∈ s, ∀ j, F i (p ^ j) = if j = 0 then 1 else 0) :
    ∀ j, (∏ i ∈ s, F i) (p ^ j) = if j = 0 then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro j
    simp [ArithmeticFunction.one_apply, hp.ne_one]
  | insert i s hi ih =>
    intro j
    rw [Finset.prod_insert hi, mul_comm,
      mul_apply_prime_pow_of_delta hp _ _ (hF i (Finset.mem_insert_self i s))]
    exact ih (fun i' hi' ↦ hF i' (Finset.mem_insert_of_mem hi')) j

/-! ### The Euler product over the places of `ℚ` -/

instance northcott_placePrime :
    Northcott (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ ((placePrime v : Nat.Primes) : ℕ)) where
  finite_le b := by
    have : {v : HeightOneSpectrum (𝓞 ℚ) | ((placePrime v : Nat.Primes) : ℕ) ≤ b} =
        (fun v ↦ ((primesEquiv v : Nat.Primes) : ℕ)) ⁻¹' Set.Iic b := rfl
    rw [this]
    exact (Set.finite_Iic b).preimage (Subtype.val_injective.comp primesEquiv.injective).injOn

/-- The local power series of `y² = x³ - x` at the place `v`. -/
noncomputable abbrev psE₃ (v : HeightOneSpectrum (𝓞 ℚ)) : PowerSeries ℤ :=
  (E₃.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)

lemma constantCoeff_psE₃ (v : HeightOneSpectrum (𝓞 ℚ)) :
    PowerSeries.constantCoeff (psE₃ v) = 1 := by
  simp [psE₃, WeierstrassCurve.localPowerSeries]

lemma LFunction_E₃_eq :
    E₃.LFunction = eulerProduct fun v ↦ ofPowerSeries ((placePrime v : Nat.Primes) : ℕ) (psE₃ v) := by
  unfold WeierstrassCurve.LFunction WeierstrassCurve.localEulerFactor
  simp_rw [card_residueField]

/-- `E₃.LFunction` is multiplicative. -/
theorem isMultiplicative_LFunction_E₃ : E₃.LFunction.IsMultiplicative := by
  rw [LFunction_E₃_eq]
  apply isMultiplicative_eulerProduct
  intro v
  exact isMultiplicative_ofPowerSeries_of_isPrimePow _ (placePrime v).property.isPrimePow _
    (constantCoeff_psE₃ v)

/-- The value of `E₃.LFunction` at `p ^ k` is the `k`-th coefficient of the local power series
at the place over `p`. -/
theorem LFunction_E₃_prime_pow (v : HeightOneSpectrum (𝓞 ℚ)) (k : ℕ) :
    E₃.LFunction (((placePrime v : Nat.Primes) : ℕ) ^ k) = PowerSeries.coeff k (psE₃ v) := by
  classical
  have hp : ((placePrime v : Nat.Primes) : ℕ).Prime := (placePrime v).property
  rw [LFunction_E₃_eq]
  obtain ⟨s, hs1, hs2⟩ := ((tendsTo_eulerProduct_ofPowerSeries
    (fun v ↦ ((placePrime v : Nat.Primes) : ℕ)) psE₃ constantCoeff_psE₃
    (((placePrime v : Nat.Primes) : ℕ) ^ k)).and (eventually_ge_atTop {v})).exists
  rw [← hs1]
  have hv : v ∈ s := Finset.singleton_subset_iff.mp hs2
  rw [← Finset.mul_prod_erase s _ hv, mul_apply_prime_pow_of_delta hp,
    ofPowerSeries_apply_pow hp.one_lt]
  apply prod_delta hp
  intro w hw j
  apply ofPowerSeries_delta hp (placePrime w).property _ _ (constantCoeff_psE₃ w)
  intro h
  apply Finset.ne_of_mem_erase hw
  exact primesEquiv.injective (Subtype.ext h.symm)

/-! ### The coefficients at each type of prime -/

lemma psE₃_eq (v : HeightOneSpectrum (𝓞 ℚ)) :
    psE₃ v = PowerSeries.invOfUnit
      ((E₃.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) :
        PowerSeries ℤ) 1 := rfl

lemma coeff_psE₃_two (v : HeightOneSpectrum (𝓞 ℚ)) (hp : ((placePrime v : Nat.Primes) : ℕ) = 2)
    (k : ℕ) : PowerSeries.coeff k (psE₃ v) = if k = 0 then 1 else 0 := by
  rw [psE₃_eq, E₃_localPolynomial_of_prime_two v hp]
  have h : PowerSeries.invOfUnit (((1 : Polynomial ℤ)) : PowerSeries ℤ) 1 = 1 := by
    have := PowerSeries.mul_invOfUnit (((1 : Polynomial ℤ)) : PowerSeries ℤ) 1 (by simp)
    simpa using this
  rw [h, PowerSeries.coeff_one]

lemma coeff_psE₃_three (v : HeightOneSpectrum (𝓞 ℚ))
    (hp : ((placePrime v : Nat.Primes) : ℕ) % 4 = 3) :
    PowerSeries.coeff 0 (psE₃ v) = 1 ∧ PowerSeries.coeff 1 (psE₃ v) = 0 ∧
      ∀ k, PowerSeries.coeff (k + 2) (psE₃ v) =
        0 * PowerSeries.coeff (k + 1) (psE₃ v) +
          (-(((placePrime v : Nat.Primes) : ℕ) : ℤ)) * PowerSeries.coeff k (psE₃ v) := by
  have hpoly : (1 + Polynomial.C (((placePrime v : Nat.Primes) : ℕ) : ℤ) * Polynomial.X ^ 2 :
      Polynomial ℤ) = 1 - Polynomial.C 0 * Polynomial.X +
        Polynomial.C (((placePrime v : Nat.Primes) : ℕ) : ℤ) * Polynomial.X ^ 2 := by simp
  rw [psE₃_eq, E₃_localPolynomial_of_prime_three_mod_four v hp, hpoly]
  have h := coeff_inv_quadratic 0 (((placePrime v : Nat.Primes) : ℕ) : ℤ)
  refine ⟨h.1, h.2.1, fun k ↦ ?_⟩
  rw [h.2.2 k]; ring

lemma coeff_psE₃_one (v : HeightOneSpectrum (𝓞 ℚ))
    (hp : ((placePrime v : Nat.Primes) : ℕ) % 4 = 1) :
    ∃ a m : ℤ, ((placePrime v : Nat.Primes) : ℕ) = a ^ 2 + 4 * m ^ 2 ∧ a % 4 = 1 ∧
      PowerSeries.coeff 0 (psE₃ v) = 1 ∧
      PowerSeries.coeff 1 (psE₃ v) = 2 * (-1) ^ m.natAbs * a ∧
      ∀ k, PowerSeries.coeff (k + 2) (psE₃ v) =
        (2 * (-1) ^ m.natAbs * a) * PowerSeries.coeff (k + 1) (psE₃ v) +
          (-(((placePrime v : Nat.Primes) : ℕ) : ℤ)) * PowerSeries.coeff k (psE₃ v) := by
  obtain ⟨a, m, h1, h2, h3⟩ := E₃_localPolynomial_of_prime_one_mod_four v hp
  refine ⟨a, m, h1, h2, ?_⟩
  rw [psE₃_eq, h3]
  have h := coeff_inv_quadratic (2 * (-1) ^ m.natAbs * a) (((placePrime v : Nat.Primes) : ℕ) : ℤ)
  refine ⟨h.1, h.2.1, fun k ↦ ?_⟩
  rw [h.2.2 k]; ring

/-! ### The interface theorem -/

/-- **Dirichlet coefficients of `L(E, s)` for `E : y² = x³ - x`.**
Any multiplicative `c` satisfying the local recursions coincides with Mathlib's
`E₃.LFunction` on all `n ≥ 1`. -/
theorem LFunction_E₃_eq_of (c : ℕ → ℤ) (hc1 : c 1 = 1)
    (hcmul : ∀ m n, Nat.Coprime m n → c (m * n) = c m * c n)
    (h2 : ∀ k, c (2 ^ (k + 1)) = 0)
    (h3 : ∀ p : ℕ, p.Prime → p % 4 = 3 →
      c p = 0 ∧ ∀ k, c (p ^ (k + 2)) = -(p : ℤ) * c (p ^ k))
    (h1 : ∀ p : ℕ, p.Prime → p % 4 = 1 →
      (∀ a m : ℤ, (p : ℤ) = a ^ 2 + 4 * m ^ 2 → a % 4 = 1 → c p = 2 * (-1) ^ m.natAbs * a) ∧
      ∀ k, c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - (p : ℤ) * c (p ^ k)) :
    ∀ n, 0 < n → E₃.LFunction n = c n := by
  have hpp : ∀ p, p.Prime → ∀ k, E₃.LFunction (p ^ k) = c (p ^ k) := by
    intro p hp
    set v : HeightOneSpectrum (𝓞 ℚ) := primesEquiv.symm ⟨p, hp⟩
    have hv : ((placePrime v : Nat.Primes) : ℕ) = p := by
      exact congrArg Subtype.val (primesEquiv.apply_symm_apply (⟨p, hp⟩ : Nat.Primes))
    have hL : ∀ k, E₃.LFunction (p ^ k) = PowerSeries.coeff k (psE₃ v) := by
      intro k; rw [← LFunction_E₃_prime_pow v k, hv]
    simp_rw [hL]
    rcases hp.eq_two_or_odd with rfl | hodd
    · apply seq_eq _ _ 0 0
      · simp [coeff_psE₃_two v hv, hc1]
      · simpa [coeff_psE₃_two v hv] using (h2 0).symm
      · intro k; simp [coeff_psE₃_two v hv]
      · intro k; simpa using h2 (k + 1)
    · have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases h4 with h4 | h4
      · obtain ⟨a, m, ha1, ha2, e0, e1, erec⟩ := coeff_psE₃_one v (hv ▸ h4)
        rw [hv] at ha1 erec
        have hcp := (h1 p hp h4).1 a m ha1 ha2
        apply seq_eq _ _ (2 * (-1) ^ m.natAbs * a) (-(p : ℤ))
        · simp [e0, hc1]
        · simp [e1, hcp]
        · exact erec
        · intro k; rw [(h1 p hp h4).2 k, hcp]; ring
      · obtain ⟨e0, e1, erec⟩ := coeff_psE₃_three v (hv ▸ h4)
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
  | one => intro _; rw [isMultiplicative_LFunction_E₃.map_one, hc1]
  | coprime a b ha hb hab iha ihb =>
    intro _
    rw [isMultiplicative_LFunction_E₃.map_mul_of_coprime hab, hcmul a b hab,
      iha (by omega), ihb (by omega)]

end BsdB
