import BsdB.E36Coeff
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Track B: all congruent-number curves `y² = x³ - n²x` (`n` square-free) — local factors at
every prime and the Dirichlet-coefficient interface for Mathlib's `LFunction`

* `p ∣ 2n`: additive reduction, local factor `1` (valuations only; for `2 ∣ n` the would-be
  good model at `2` is excluded by `c₄_ne_four_mul_unit`).
* `p ∤ 2n`, `p ≡ 3 (mod 4)`: `1 + pT²`.
* `p ∤ 2n`, `p ≡ 1 (mod 4)`: `1 - (n/p) 2(-1)^m a T + pT²` with `p = a² + 4m²`, `a ≡ 1 (mod 4)`,
  via `x ↦ nx`: `∑ χ(x³ - n²x) = χ(n) ∑ χ(x³ - x)`.
-/

namespace BsdB

open IsDedekindDomain NumberField Rat.HeightOneSpectrum WeierstrassCurve ArithmeticFunction
  Filter IsDiscreteValuationRing IsLocalRing WithZero IsDedekindDomain.HeightOneSpectrum
open scoped WithZero

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- The congruent-number curve `y² = x³ - n²x`. -/
def ECN (n : ℕ) : WeierstrassCurve ℚ := { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -((n : ℚ) ^ 2), a₆ := 0 }

lemma ECN_Δ (n : ℕ) : (ECN n).Δ = ((2 ^ 6 * n ^ 6 : ℕ) : ℚ) := by
  simp [ECN, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]; ring

lemma ECN_c₄ (n : ℕ) : (ECN n).c₄ = ((2 ^ 4 * 3 * n ^ 2 : ℕ) : ℚ) := by
  simp [ECN, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring

/-! ### Point count over `𝔽_p` -/

theorem gauss_ECN (n : ℕ) (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hpn : ¬ p ∣ n) :
    ∃ a m : ℤ, (p : ℤ) = a ^ 2 + 4 * m ^ 2 ∧ a % 4 = 1 ∧
      (Nat.card (Ecx (-((n : ZMod p) ^ 2))).toAffine.Point : ℤ) =
        p + 1 - jacobiSym n p * (2 * (-1) ^ m.natAbs * a) := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨a, m, h1, h2, h3⟩ := gauss_E₃ p hp
  refine ⟨a, m, h1, h2, ?_⟩
  have hn : (n : ZMod p) ≠ 0 := by rwa [ne_eq, ZMod.natCast_eq_zero_iff]
  have hn2 : -((n : ZMod p) ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hn)
  have hcard3 := card_points_sum (F := ZMod p) hF (c := -1) (by norm_num)
  have hcardn := card_points_sum (F := ZMod p) hF (c := -((n : ZMod p) ^ 2)) hn2
  rw [ZMod.card, sum_eq_jac] at hcard3 hcardn
  rw [show (EF (ZMod p)) = (Ecx (-1 : ZMod p)).toAffine from rfl, hcard3] at h3
  have hJ : jac (-((n : ZMod p) ^ 2)) = quadraticChar (ZMod p) n * jac (-1 : ZMod p) := by
    rw [show -((n : ZMod p) ^ 2) = -1 * (n : ZMod p) ^ 2 by ring, jac_mul_sq (-1) hn]
  have hχ : quadraticChar (ZMod p) n = jacobiSym n p := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]; simp [legendreSym]
  rw [hcardn, hJ, hχ]
  have : jac (-1 : ZMod p) = -(2 * (-1) ^ m.natAbs * a) := by linarith
  rw [this]; ring

/-! ### Valuations of natural numbers in `ℚ_p` -/

variable (v : HeightOneSpectrum (𝓞 ℚ))

lemma val_natCast_of_not_dvd {u : ℕ} (hu : ¬ (placePrime v : ℕ) ∣ u) :
    valuation (v.adicCompletion ℚ) (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
      (u : v.adicCompletion ℚ) = 1 := by
  have h := isUnit_natCast_of_ringChar (R := v.adicCompletionIntegers ℚ) u
    (by rw [ringChar_residueField]; exact hu)
  rw [← map_natCast (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ))]
  exact val_of_unit h

lemma val_natCast (m : ℕ) (hm : m ≠ 0) :
    valuation (v.adicCompletion ℚ) (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
      (m : v.adicCompletion ℚ) = exp (-(m.factorization (placePrime v : ℕ) : ℤ)) := by
  set p : ℕ := (placePrime v : ℕ)
  have hp : p.Prime := (placePrime v).property
  obtain ⟨e, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  have hu0 : u ≠ 0 := by rintro rfl; simp at hm
  have hpv : (p ^ e * u).factorization p = e := by
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hu0, Finsupp.add_apply,
      hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hu,
      add_zero]
  have hvp : valuation (v.adicCompletion ℚ)
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
      (p : v.adicCompletion ℚ) = exp (-1 : ℤ) := by
    rw [← map_natCast (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ))]
    exact val_of_irreducible (irreducible_placePrime v)
  rw [hpv]
  push_cast
  rw [Valuation.map_mul, Valuation.map_pow, hvp, val_natCast_of_not_dvd v hu, mul_one,
    ← exp_nsmul]
  congr 1; simp

/-! ### Local factors -/

lemma fact_sqfree {p n : ℕ} (hp : p.Prime) (hn : Squarefree n) :
    n.factorization p = if p ∣ n then 1 else 0 := by
  split_ifs with h
  · have h1 : 1 ≤ n.factorization p :=
      (hp.dvd_iff_one_le_factorization hn.ne_zero).mp h
    have h2 : n.factorization p ≤ 1 :=
      (Nat.squarefree_iff_factorization_le_one hn.ne_zero).mp hn p
    omega
  · exact Nat.factorization_eq_zero_of_not_dvd h

lemma fact_prime_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    q.factorization p = if p = q then 1 else 0 := by
  rw [hq.factorization, Finsupp.single_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

lemma ECN_baseChange (n : ℕ) :
    (ECN n).baseChange (v.adicCompletion ℚ) = (ECN n).map (algebraMap ℚ (v.adicCompletion ℚ)) := rfl

lemma ECN_val_Δ (n : ℕ) (hn : n ≠ 0) :
    valuation (v.adicCompletion ℚ) (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
      ((ECN n).baseChange (v.adicCompletion ℚ)).Δ =
      exp (-(6 * (2 : ℕ).factorization (placePrime v : ℕ) + 6 * n.factorization (placePrime v : ℕ) : ℤ)) := by
  rw [ECN_baseChange, map_Δ, ECN_Δ, map_natCast, val_natCast v _ (by positivity)]
  congr 2
  rw [Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_pow,
    Nat.factorization_pow]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  push_cast; ring

lemma ECN_val_c₄ (n : ℕ) (hn : n ≠ 0) :
    valuation (v.adicCompletion ℚ) (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
      ((ECN n).baseChange (v.adicCompletion ℚ)).c₄ =
      exp (-(4 * (2 : ℕ).factorization (placePrime v : ℕ) + (3 : ℕ).factorization (placePrime v : ℕ) +
        2 * n.factorization (placePrime v : ℕ) : ℤ)) := by
  rw [ECN_baseChange, map_c₄, ECN_c₄, map_natCast, val_natCast v _ (by positivity)]
  congr 2
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by norm_num), Nat.factorization_pow,
    Nat.factorization_pow]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  push_cast; ring

/-- Local factor of `y² = x³ - n²x` (`n` square-free) at `p ∣ 2n`: `1`. -/
theorem ECN_localPolynomial_of_bad (n : ℕ) (hn : Squarefree n) (hp : (placePrime v : ℕ) ∣ 2 * n) :
    ((ECN n).baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) = 1 := by
  set R := v.adicCompletionIntegers ℚ
  set K := v.adicCompletion ℚ
  have hn0 : n ≠ 0 := hn.ne_zero
  have hirr := irreducible_placePrime v
  have hpp0 := (placePrime v).property
  apply localPolynomial_eq_one_of_val _ _ _ (ECN_val_Δ v n hn0) (ECN_val_c₄ v n hn0)
  all_goals generalize hP : ((placePrime v : Nat.Primes) : ℕ) = p at *
  all_goals have hpp : p.Prime := hpp0
  all_goals have v2 := fact_prime_eq hpp Nat.prime_two
  all_goals have v3 := fact_prime_eq hpp Nat.prime_three
  all_goals have vn := fact_sqfree hpp hn
  · intro a ha hc
    -- the only possibility: `p = 2 ∣ n`, `a = -1`
    have hp2 : p = 2 := by
      by_contra h2
      have hpn : p ∣ n := (Nat.Coprime.dvd_mul_left
        ((Nat.coprime_primes hpp Nat.prime_two).mpr h2)).mp hp
      rw [if_neg h2] at v2; rw [if_pos hpn] at vn
      rw [v2, vn] at ha; omega
    have h2n : 2 ∣ n := by
      by_contra h
      rw [if_pos hp2] at v2; rw [if_neg (by rw [hp2]; exact h)] at vn
      rw [v2, vn] at ha; omega
    rw [if_pos hp2] at v2; rw [if_pos (by rw [hp2]; exact h2n)] at vn
    rw [if_neg (by omega)] at v3
    rw [v2, vn] at ha
    have ha' : a = -1 := by omega
    subst ha'
    rw [v2, v3, vn] at hc
    have h2 : Irreducible (2 : R) := by
      rw [hp2] at hirr
      exact_mod_cast hirr
    set W' := (((ECN n).baseChange K)).minimal R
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
  · intro a ha
    by_cases hp2 : p = 2
    · rw [if_pos hp2] at v2; rw [if_neg (by omega)] at v3
      rw [v2, v3]
      split_ifs at vn <;> rw [vn] at ha ⊢ <;> omega
    · have hpn : p ∣ n := (Nat.Coprime.dvd_mul_left
        ((Nat.coprime_primes hpp Nat.prime_two).mpr hp2)).mp hp
      rw [if_neg hp2] at v2; rw [if_pos hpn] at vn
      rw [v2, vn]
      split_ifs at v3 <;> rw [v3] <;> omega

lemma ECN_eq_Ecx_baseChange (n : ℕ) :
    (ECN n).baseChange (v.adicCompletion ℚ) =
      (Ecx (-((n : v.adicCompletionIntegers ℚ) ^ 2))).baseChange (v.adicCompletion ℚ) := by
  ext <;> simp [ECN, Ecx, WeierstrassCurve.baseChange]

lemma isUnit_neg_sq (n : ℕ) (hpn : ¬ (placePrime v : ℕ) ∣ n) :
    IsUnit (-((n : v.adicCompletionIntegers ℚ) ^ 2)) := by
  have h := isUnit_natCast_of_ringChar (R := v.adicCompletionIntegers ℚ) n
    (by rw [ringChar_residueField]; exact hpn)
  exact (h.pow 2).neg

open Polynomial in
/-- Local factor at `p ∤ 2n`, `p ≡ 3 (mod 4)`: `1 + pT²`. -/
theorem ECN_localPolynomial_of_three_mod_four (n : ℕ) (hp : (placePrime v : ℕ) % 4 = 3)
    (hpn : ¬ (placePrime v : ℕ) ∣ n) :
    ((ECN n).baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) =
      1 + C ((placePrime v : ℕ) : ℤ) * X ^ 2 := by
  have hk : ringChar (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ≠ 2 := by
    rw [ringChar_residueField]; omega
  rw [ECN_eq_Ecx_baseChange, localPolynomial_Ecx_of_three_mod_four
    (isUnit_neg_sq v n hpn) hk (by rw [card_residueField]; exact hp), card_residueField]

open Polynomial in
/-- Local factor at `p ∤ 2n`, `p ≡ 1 (mod 4)`. -/
theorem ECN_localPolynomial_of_one_mod_four (n : ℕ) (hp : (placePrime v : ℕ) % 4 = 1)
    (hpn : ¬ (placePrime v : ℕ) ∣ n) :
    ∃ a m : ℤ, ((placePrime v : ℕ) : ℤ) = a ^ 2 + 4 * m ^ 2 ∧ a % 4 = 1 ∧
      ((ECN n).baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) =
        1 - C (jacobiSym n (placePrime v : ℕ) * (2 * (-1) ^ m.natAbs * a)) * X +
          C ((placePrime v : ℕ) : ℤ) * X ^ 2 := by
  classical
  set R := v.adicCompletionIntegers ℚ
  set p : ℕ := (placePrime v : ℕ)
  have hk : ringChar (IsLocalRing.ResidueField R) ≠ 2 := by
    rw [ringChar_residueField]; omega
  obtain ⟨a, m, h1, h2, h3⟩ := gauss_ECN n p hp hpn
  refine ⟨a, m, h1, h2, ?_⟩
  rw [ECN_eq_Ecx_baseChange, localPolynomial_of_isUnit_Δ (Ecx (-((n : R) ^ 2)))
    (isUnit_Δ_Ecx (isUnit_neg_sq v n hpn) (isUnit_two_of_ringChar R hk)),
    card_residueField, Ecx_map]
  have hcard : Nat.card (Ecx ((IsLocalRing.residue R) (-((n : R) ^ 2)))).toAffine.Point =
      Nat.card (Ecx (-((n : ZMod p) ^ 2))).toAffine.Point := by
    rw [← card_point_map_ringEquiv _ (residueFieldEquiv v), Ecx_map']
    congr 3
    simp only [map_neg, map_pow, map_natCast]
  rw [hcard, h3]
  simp only [p]
  ring

/-! ### The interface theorem -/

/-- **Dirichlet coefficients of `L(E, s)` for every congruent-number curve
`E : y² = x³ - n²x`, `n` square-free.** -/
theorem LFunction_ECN_eq_of (n : ℕ) (hn : Squarefree n) (c : ℕ → ℤ) (hc1 : c 1 = 1)
    (hcmul : ∀ a b, Nat.Coprime a b → c (a * b) = c a * c b)
    (hbad : ∀ p : ℕ, p.Prime → p ∣ 2 * n → ∀ k, c (p ^ (k + 1)) = 0)
    (h3 : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ n →
      c p = 0 ∧ ∀ k, c (p ^ (k + 2)) = -(p : ℤ) * c (p ^ k))
    (h1 : ∀ p : ℕ, p.Prime → p % 4 = 1 → ¬ p ∣ n →
      (∃ a m : ℤ, (p : ℤ) = a ^ 2 + 4 * m ^ 2 ∧ a % 4 = 1 ∧
        c p = jacobiSym n p * (2 * (-1) ^ m.natAbs * a)) ∧
      ∀ k, c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - (p : ℤ) * c (p ^ k)) :
    ∀ k, 0 < k → (ECN n).LFunction k = c k := by
  have hpp : ∀ p, p.Prime → ∀ k, (ECN n).LFunction (p ^ k) = c (p ^ k) := by
    intro p hp
    have := Fact.mk hp
    set v : HeightOneSpectrum (𝓞 ℚ) := primesEquiv.symm ⟨p, hp⟩
    have hv : ((placePrime v : Nat.Primes) : ℕ) = p :=
      congrArg Subtype.val (primesEquiv.apply_symm_apply (⟨p, hp⟩ : Nat.Primes))
    have hL : ∀ k, (ECN n).LFunction (p ^ k) = PowerSeries.coeff k (psW (ECN n) v) := by
      intro k; rw [← LFunction_prime_pow (ECN n) v k, hv]
    simp_rw [hL]
    by_cases hb : p ∣ 2 * n
    · have e := coeff_psW_of_one v (ECN n) (ECN_localPolynomial_of_bad v n hn (hv ▸ hb))
      apply seq_eq _ _ 0 0
      · simp [e, hc1]
      · simpa [e] using (hbad p hp hb 0).symm
      · intro k; simp [e]
      · intro k; simpa using hbad p hp hb (k + 1)
    have hp2 : p ≠ 2 := by rintro rfl; exact hb (dvd_mul_right 2 n)
    have hpn : ¬ p ∣ n := fun h ↦ hb (h.mul_left 2)
    have hodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
    have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases h4 with h4 | h4
    · obtain ⟨a, m, ha1, ha2, hpoly⟩ :=
        ECN_localPolynomial_of_one_mod_four v n (hv ▸ h4) (hv ▸ hpn)
      rw [hv] at ha1 hpoly
      have hq := coeff_inv_quadratic (jacobiSym n p * (2 * (-1) ^ m.natAbs * a)) (p : ℤ)
      rw [← hpoly, ← psW_eq] at hq
      obtain ⟨b, n', hb1, hb2, hcp⟩ := (h1 p hp h4 hpn).1
      obtain ⟨rfl, hmn⟩ := sum_sq_unique hp ha1 hb1 ha2 hb2
      have hcp' : c p = jacobiSym n p * (2 * (-1) ^ m.natAbs * a) := by
        rw [hcp, hmn]
      apply seq_eq _ _ (jacobiSym n p * (2 * (-1) ^ m.natAbs * a)) (-(p : ℤ))
      · simp [hq.1, hc1]
      · simp [hq.2.1, hcp']
      · intro k; rw [hq.2.2 k]; ring
      · intro k; rw [(h1 p hp h4 hpn).2 k, hcp']; ring
    · have hpoly := ECN_localPolynomial_of_three_mod_four v n (hv ▸ h4) (hv ▸ hpn)
      rw [hv] at hpoly
      have hpoly' : (1 + Polynomial.C ((p : ℕ) : ℤ) * Polynomial.X ^ 2 : Polynomial ℤ) =
          1 - Polynomial.C 0 * Polynomial.X + Polynomial.C ((p : ℕ) : ℤ) * Polynomial.X ^ 2 := by
        simp
      have hq := coeff_inv_quadratic 0 (p : ℤ)
      rw [← hpoly', ← hpoly, ← psW_eq] at hq
      apply seq_eq _ _ 0 (-(p : ℤ))
      · simp [hq.1, hc1]
      · simp [hq.2.1, (h3 p hp h4 hpn).1]
      · intro k; rw [hq.2.2 k]; ring
      · intro k; rw [(h3 p hp h4 hpn).2 k]; ring
  intro k
  induction k using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp _ => exact fun _ ↦ hpp p hp k
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | one => intro _; rw [(isMultiplicative_LFunction (ECN n)).map_one, hc1]
  | coprime a b ha hb hab iha ihb =>
    intro _
    rw [(isMultiplicative_LFunction (ECN n)).map_mul_of_coprime hab, hcmul a b hab,
      iha (by omega), ihb (by omega)]

end BsdB
