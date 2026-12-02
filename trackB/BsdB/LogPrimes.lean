import Mathlib

/-!
# The arithmetic core of lemma U1: `log` of the primes is linearly independent (L-24)

Campaign L-24 (ticket `bsd-research/review/S-53-tickets.md` §6 (1), project files), formalising the
arithmetic step of lemma U1 of H-30 (`bsd-research/review/H-30-weight-source.md` §1.3).

Lemma U1 says that `L(E,s) = ∑ a_n n^{-s}` is not a general Dirichlet series
`∑_{λ ∈ Λ} b_λ e^{-λ s}` with exponents in a finitely generated subgroup `Λ ⊂ ℝ`; in particular
`L(E,s) ≠ det(1 - Φ N^{-s} | H)` for a finite-dimensional `H`. Its proof has three steps:
(a) uniqueness of the coefficients of a general Dirichlet series (`a_n ≠ 0 ⇒ log n ∈ Λ`);
(b) `a_p ≠ 0` for infinitely many primes `p` (Serre for non-CM, density `1/2` for CM);
(c) the numbers `log p` (`p` prime) are linearly independent over `ℚ`, so a finitely generated
`Λ` contains only finitely many of them.

This file proves (c), which is unique factorisation in disguise. Steps (a) and (b) are not
formalised (the ticket excludes (a); (b) is not in Mathlib).

Main results (Mathlib only, no hypotheses):
* `linearIndependent_int_logPrime`: `p ↦ log p` is `ℤ`-linearly independent on the primes
  (if `∑ n_p log p = 0` then `∏ p^{n_p} = 1` in `ℚ`, and the `q`-adic valuation gives `n_q = 0`).
* `linearIndependent_logPrime`: the same over `ℚ` (clearing denominators,
  `LinearIndependent.iff_fractionRing`).
* `finite_setOf_logPrime_mem`: for a finitely generated `ℤ`-submodule (= subgroup) `Λ ⊂ ℝ`, the set
  of primes `p` with `log p ∈ Λ` is finite;
* `card_setOf_logPrime_mem_le`: and has at most `rank Λ` elements;
* `not_fg_of_infinite`: a subgroup of `ℝ` containing `log p` for infinitely many primes `p` is not
  finitely generated (the form used in lemma U1 with (a) and (b)).

This is a statement about real numbers, not about `L(E,s)`: the conclusion of lemma U1 also needs
(a) and (b). It fixes in Lean the arithmetic reason why the Euler product of `L(E,s)` cannot be
the characteristic polynomial of one Frobenius on a finite-dimensional space (procedure 24, the
group of lengths).
-/

open Finset

namespace BsdB.LogPrimes

/-- `log p` for a prime `p`, as a real number. -/
noncomputable def logPrime (p : Nat.Primes) : ℝ := Real.log ((p : ℕ) : ℝ)

/-- The `q`-adic valuation of a prime `p` is `1` if `p = q` and `0` otherwise. -/
theorem padicValRat_prime (q p : Nat.Primes) :
    padicValRat (q : ℕ) ((p : ℕ) : ℚ) = if p = q then 1 else 0 := by
  split_ifs with h
  · subst h
    exact padicValRat.self p.2.one_lt
  · rw [padicValRat.of_nat]
    have hnd : ¬ (q : ℕ) ∣ (p : ℕ) := fun hd =>
      h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.2 p.2).1 hd).symm)
    rw [multiplicity_eq_zero_of_not_dvd hnd, Nat.cast_zero]

/-- `p^{n} ≠ 0` in `ℚ` for a prime `p` and `n ∈ ℤ`. -/
theorem prime_zpow_ne_zero (p : Nat.Primes) (n : ℤ) : ((p : ℕ) : ℚ) ^ n ≠ 0 :=
  zpow_ne_zero _ (Nat.cast_ne_zero.2 p.2.ne_zero)

/-- The `q`-adic valuation of `∏_{p ∈ s} p^{n_p}` is `∑_{p ∈ s} n_p v_q(p)`. -/
theorem padicValRat_prod_zpow (q : Nat.Primes) (s : Finset Nat.Primes) (n : Nat.Primes → ℤ) :
    padicValRat (q : ℕ) (∏ i ∈ s, ((i : ℕ) : ℚ) ^ n i) =
      ∑ i ∈ s, n i * padicValRat (q : ℕ) ((i : ℕ) : ℚ) := by
  haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValRat.mul (prime_zpow_ne_zero a (n a))
        (Finset.prod_ne_zero_iff.2 fun i _ => prime_zpow_ne_zero i (n i)),
      padicValRat.zpow, ih]

/-- **`log p` is `ℤ`-linearly independent on the primes** (unique factorisation). -/
theorem linearIndependent_int_logPrime : LinearIndependent ℤ logPrime := by
  rw [linearIndependent_iff']
  intro s n hs q hq
  have hne : ∀ i ∈ s, ((i : ℕ) : ℝ) ^ n i ≠ 0 := fun i _ =>
    zpow_ne_zero _ (Nat.cast_ne_zero.2 i.2.ne_zero)
  have hlog : Real.log (∏ i ∈ s, ((i : ℕ) : ℝ) ^ n i) = 0 := by
    rw [Real.log_prod hne]
    simpa [logPrime, Real.log_zpow, zsmul_eq_mul] using hs
  have hpos : 0 < ∏ i ∈ s, ((i : ℕ) : ℝ) ^ n i :=
    Finset.prod_pos fun i _ => zpow_pos (Nat.cast_pos.2 i.2.pos) _
  have h1 : ∏ i ∈ s, ((i : ℕ) : ℝ) ^ n i = 1 := Real.eq_one_of_pos_of_log_eq_zero hpos hlog
  have h1' : ∏ i ∈ s, ((i : ℕ) : ℚ) ^ n i = 1 := by
    have h : ((∏ i ∈ s, ((i : ℕ) : ℚ) ^ n i : ℚ) : ℝ) = ((1 : ℚ) : ℝ) := by
      push_cast
      exact h1
    exact Rat.cast_injective h
  have hv := congrArg (padicValRat (q : ℕ)) h1'
  rw [padicValRat_prod_zpow, padicValRat.one] at hv
  simp only [padicValRat_prime, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.sum_ite_eq, if_pos hq] at hv
  exact hv

/-- **`log p` is `ℚ`-linearly independent on the primes.** -/
theorem linearIndependent_logPrime : LinearIndependent ℚ logPrime :=
  (LinearIndependent.iff_fractionRing ℤ ℚ).1 linearIndependent_int_logPrime

/-- The primes `p` with `log p ∈ Λ`, as an `ℤ`-linearly independent family in `Λ`. -/
theorem linearIndependent_logPrime_mem (Λ : Submodule ℤ ℝ) :
    LinearIndependent ℤ
      (fun p : {p : Nat.Primes | logPrime p ∈ Λ} => (⟨logPrime p, p.2⟩ : Λ)) := by
  apply LinearIndependent.of_comp Λ.subtype
  exact linearIndependent_int_logPrime.comp _ Subtype.val_injective

/-- **A finitely generated subgroup `Λ ⊂ ℝ` contains `log p` for only finitely many primes `p`.**
(A subgroup of `ℝ` is the same as a `ℤ`-submodule.) -/
theorem finite_setOf_logPrime_mem (Λ : Submodule ℤ ℝ) (hΛ : Λ.FG) :
    {p : Nat.Primes | logPrime p ∈ Λ}.Finite := by
  haveI : Module.Finite ℤ Λ := Module.Finite.iff_fg.2 hΛ
  exact Set.finite_coe_iff.1 (linearIndependent_logPrime_mem Λ).finite

/-- **At most `rank Λ` primes have `log p ∈ Λ`**, for a finitely generated `Λ ⊂ ℝ`. -/
theorem card_setOf_logPrime_mem_le (Λ : Submodule ℤ ℝ) (hΛ : Λ.FG) :
    Nat.card {p : Nat.Primes | logPrime p ∈ Λ} ≤ Module.finrank ℤ Λ := by
  haveI : Module.Finite ℤ Λ := Module.Finite.iff_fg.2 hΛ
  haveI : Finite {p : Nat.Primes | logPrime p ∈ Λ} := (linearIndependent_logPrime_mem Λ).finite
  haveI := Fintype.ofFinite {p : Nat.Primes | logPrime p ∈ Λ}
  rw [Nat.card_eq_fintype_card]
  exact (linearIndependent_logPrime_mem Λ).fintype_card_le_finrank

/-- **Lemma U1, arithmetic core.** If `log p ∈ Λ` for every `p` in an infinite set `S` of primes
(for `L(E,s)`: the primes with `a_p ≠ 0`, step (b), and `log p ∈ Λ` by step (a)), then the
subgroup `Λ ⊂ ℝ` is not finitely generated. -/
theorem not_fg_of_infinite (Λ : Submodule ℤ ℝ) {S : Set Nat.Primes} (hS : S.Infinite)
    (hmem : ∀ p ∈ S, logPrime p ∈ Λ) : ¬ Λ.FG := fun hΛ =>
  hS ((finite_setOf_logPrime_mem Λ hΛ).subset fun p hp => hmem p hp)

end BsdB.LogPrimes
