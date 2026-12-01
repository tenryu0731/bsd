import Mathlib

/-!
# Forced zeros: a functional equation fixes only the parity of the central order (B-18)

Model of a completed L-function near its centre: a polynomial `P` in the shifted variable
`s` (centre `s = 0`) with the functional equation `P(-s) = ε · P(s)`, the analogue of
`Λ(E, 1 + s) = ε · Λ(E, 1 - s)` with root number `ε`.

* `sign_eq_neg_one_pow_rootMultiplicity`: the sign is `(-1) ^ ord_{s=0} P`.
  So `ε = -1` forces an odd order (a *forced* zero), `ε = 1` forces an even order.
* `sign_determines_only_parity`: conversely, for any two orders `m, m'` of the same parity
  there are polynomials with the *same* sign and these orders.

Together: the symmetry data `ε` determines the central order exactly modulo 2 and carries no
further information. Any reader of the central order that only sees the functional equation
(or any deformation invariant of it: index, spectral flow, K-class, Euler characteristic)
sees the forced part only. An order-2 zero with `ε = 1` (rank 2) or a zero of a
non-self-dual `L(E, χ, s)` is *unforced* (A-22, principle candidate "forced zero"; B-18,
bsd-research/log/B.md B246–B251). This is algebra only; no arithmetic input.
-/

open Polynomial

namespace BsdB.ForcedZero

variable {R : Type*} [CommRing R] [IsDomain R]

/-- If `P ≠ 0` and `P(-s) = ε P(s)`, then `ε = (-1) ^ ord_{s=0} P`. -/
theorem sign_eq_neg_one_pow_rootMultiplicity {P : R[X]} (hP : P ≠ 0) {ε : R}
    (hfe : P.comp (-X) = C ε * P) : ε = (-1) ^ P.rootMultiplicity 0 := by
  obtain ⟨Q, hPQ, hQ⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP 0
  set m := P.rootMultiplicity 0 with hm
  have hX : (X - C (0 : R)) = X := by simp
  rw [hX] at hPQ hQ
  have hQ0 : Q.eval 0 ≠ 0 := by
    intro h
    apply hQ
    have h' : X - C (0 : R) ∣ Q := (dvd_iff_isRoot (a := (0 : R)) (p := Q)).2 h
    rwa [hX] at h'
  have h1 : P.comp (-X) = (-1 : R[X]) ^ m * X ^ m * Q.comp (-X) := by
    rw [hPQ, mul_comp, pow_comp, X_comp, neg_pow]
  rw [h1, hPQ] at hfe
  have hXm : (X : R[X]) ^ m ≠ 0 := pow_ne_zero _ X_ne_zero
  have h2 : (-1 : R[X]) ^ m * Q.comp (-X) = C ε * Q := by
    apply mul_left_cancel₀ hXm
    calc X ^ m * ((-1 : R[X]) ^ m * Q.comp (-X))
        = (-1 : R[X]) ^ m * X ^ m * Q.comp (-X) := by ring
      _ = C ε * (X ^ m * Q) := hfe
      _ = X ^ m * (C ε * Q) := by ring
  have h3 := congrArg (eval 0) h2
  simp only [eval_mul, eval_pow, eval_neg, eval_one, eval_comp, eval_X, neg_zero,
    eval_C] at h3
  exact (mul_right_cancel₀ hQ0 h3).symm

/-- In characteristic `≠ 2`: the central order is odd iff the sign is `-1`. -/
theorem odd_rootMultiplicity_iff {P : R[X]} (hP : P ≠ 0) {ε : R}
    (hfe : P.comp (-X) = C ε * P) (h2 : (-1 : R) ≠ 1) :
    Odd (P.rootMultiplicity 0) ↔ ε = -1 := by
  rw [sign_eq_neg_one_pow_rootMultiplicity hP hfe]
  constructor
  · intro h
    exact h.neg_one_pow
  · intro h
    rcases Nat.even_or_odd (P.rootMultiplicity 0) with he | ho
    · rw [he.neg_one_pow] at h
      exact absurd h.symm h2
    · exact ho

/-- `s ^ m` has sign `(-1) ^ m` and central order exactly `m`. -/
theorem realize (m : ℕ) :
    ((X : R[X]) ^ m).comp (-X) = C ((-1) ^ m) * X ^ m ∧
      ((X : R[X]) ^ m).rootMultiplicity 0 = m := by
  constructor
  · rw [pow_comp, X_comp, neg_pow]
    simp
  · simpa using rootMultiplicity_X_sub_C_pow (0 : R) m

/-- The functional equation determines the central order only modulo 2: any two orders of
the same parity occur with the same sign. -/
theorem sign_determines_only_parity (m m' : ℕ) (h : (-1 : R) ^ m = (-1) ^ m') :
    ∃ P P' : R[X], P ≠ 0 ∧ P' ≠ 0 ∧ P.comp (-X) = C ((-1) ^ m) * P ∧
      P'.comp (-X) = C ((-1) ^ m) * P' ∧
      P.rootMultiplicity 0 = m ∧ P'.rootMultiplicity 0 = m' := by
  refine ⟨X ^ m, X ^ m', pow_ne_zero _ X_ne_zero, pow_ne_zero _ X_ne_zero,
    (realize m).1, ?_, (realize m).2, (realize m').2⟩
  rw [h]
  exact (realize m').1

/-! ## Lemma F (A-23): forcing for a product of components (model, L-07)

A *model* of a completed `L`-function that factors into components (A-23, Lemma F;
`bsd-research/log/A.md` A260–A264, `review/A-23-forcing-sources.md`):

  `F = (∏ i, P i ^ m i) * ∏ j, (Q j * Q' j) ^ n j`

* self-dual components `P i` with multiplicity `m i` and their own functional equation
  `P i (-s) = ε i · P i (s)`;
* non-self-dual pairs: a component `Q j` and its dual partner `Q' j = η j · Q j (-s)`
  (`η j ≠ 0`, e.g. `±1`), appearing with the same multiplicity `n j`.

`lemmaF`: the functional equations of the components force at least
`forcedOrder m ε = Σ_i m_i [ε_i = -1]` zeros at the centre, and the order is that number plus an
**even** number. `lemmaF_sharp`: nothing more is forced; for every choice of signs, multiplicities
and pair multiplicities, and every `k`, a model with the same data has order exactly
`forcedOrder + 2 Σ m_i k_i` (with `k = 0`: equality), its pair components being genuinely
non-self-dual. So the symmetry data of the components (signs and pairing) determine the central
order exactly up to an arbitrary even excess above `Σ m_i [ε_i = -1]`.

**Scope.** This is a statement about polynomials (a model of the local behaviour at the centre),
**not** a theorem about `L(E, s)` or any arithmetic `L`-function: no analytic continuation,
Euler product or arithmetic input appears, and the factorization `L = ∏ L_i ^ m_i` is an input,
not a result. Its use is the bookkeeping in principle 37 (9): a zero not counted by
`Σ m_i [ε_i = -1]` (e.g. rank 2 with `ε = +1`, or `L(E, χ, 1) = 0` for non-self-dual `χ`) is
not forced by any functional equation of the factors.
-/

section LemmaF

/-- `ord_{s=0}` of a power. -/
theorem rootMultiplicity_pow_zero {P : R[X]} (hP : P ≠ 0) (k : ℕ) :
    (P ^ k).rootMultiplicity 0 = k * P.rootMultiplicity 0 := by
  induction k with
  | zero =>
    simp only [pow_zero, zero_mul]
    exact rootMultiplicity_eq_zero (by rw [IsRoot.def, eval_one]; exact one_ne_zero)
  | succ k ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hP) hP), ih]
    ring

/-- `ord_{s=0}` of a finite product of powers is the weighted sum of the orders. -/
theorem rootMultiplicity_prod_pow_zero {ι : Type*} (s : Finset ι) (f : ι → R[X]) (k : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i ^ k i).rootMultiplicity 0 = ∑ i ∈ s, k i * (f i).rootMultiplicity 0 := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact rootMultiplicity_eq_zero (by rw [IsRoot.def, eval_one]; exact one_ne_zero)
  · intro a s ha ih hf
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod : ∏ i ∈ s, f i ^ k i ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i hi => pow_ne_zero _ (hfs i hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hfa) hprod),
      rootMultiplicity_pow_zero hfa, ih hfs]

/-- `s ↦ -s` is an involution. -/
theorem comp_neg_X_comp_neg_X (Q : R[X]) : (Q.comp (-X)).comp (-X) = Q := by
  rw [comp_assoc, neg_comp, X_comp, neg_neg, comp_X]

/-- The dual `Q(-s)` has the same central order as `Q(s)`. -/
theorem rootMultiplicity_comp_neg (Q : R[X]) :
    (Q.comp (-X)).rootMultiplicity 0 = Q.rootMultiplicity 0 := by
  by_cases hQ : Q = 0
  · simp [hQ]
  obtain ⟨U, hQU, hU⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q hQ 0
  set k := Q.rootMultiplicity 0 with hk
  have hX : (X - C (0 : R)) = X := by simp
  rw [hX] at hQU hU
  have hU0 : U.eval 0 ≠ 0 := by
    intro h
    apply hU
    have h' : X - C (0 : R) ∣ U := (dvd_iff_isRoot (a := (0 : R)) (p := U)).2 h
    rwa [hX] at h'
  have hcomp : Q.comp (-X) = ((-1 : R[X]) ^ k * U.comp (-X)) * X ^ k := by
    rw [hQU, mul_comp, pow_comp, X_comp, neg_pow]
    ring
  have hA : ¬ ((-1 : R[X]) ^ k * U.comp (-X)).IsRoot 0 := by
    simp only [IsRoot.def, eval_mul, eval_pow, eval_neg, eval_one, eval_comp, eval_X, neg_zero]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hU0
  have hA0 : (-1 : R[X]) ^ k * U.comp (-X) ≠ 0 := fun h => hA (by rw [h, IsRoot.def, eval_zero])
  rw [hcomp, rootMultiplicity_mul (mul_ne_zero hA0 (pow_ne_zero _ X_ne_zero)),
    rootMultiplicity_eq_zero hA, zero_add]
  exact (realize k).2

variable [DecidableEq R]

/-- For one self-dual component (characteristic `≠ 2`): `ord_{s=0} P = [ε = -1] + 2e`. -/
theorem exists_rootMultiplicity_eq_forced {P : R[X]} (hP : P ≠ 0) {ε : R}
    (hfe : P.comp (-X) = C ε * P) (h2 : (-1 : R) ≠ 1) :
    ∃ e : ℕ, P.rootMultiplicity 0 = (if ε = -1 then 1 else 0) + 2 * e := by
  have hs := sign_eq_neg_one_pow_rootMultiplicity hP hfe
  rcases Nat.even_or_odd (P.rootMultiplicity 0) with ⟨e, he⟩ | ⟨e, he⟩
  · refine ⟨e, ?_⟩
    have hne : ε ≠ -1 := by
      rw [hs, Even.neg_one_pow ⟨e, he⟩]
      exact h2.symm
    rw [if_neg hne]
    omega
  · refine ⟨e, ?_⟩
    have heq : ε = -1 := by
      rw [hs, Odd.neg_one_pow ⟨e, he⟩]
    rw [if_pos heq]
    omega

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The order forced by the functional equations of the self-dual components:
`Σ_i m_i [ε_i = -1]`. -/
def forcedOrder (m : ι → ℕ) (ε : ι → R) : ℕ :=
  ∑ i, if ε i = -1 then m i else 0

/-- The model `F = (∏ i, P i ^ m i) * ∏ j, (Q j * Q' j) ^ n j`: self-dual components `P i` with
multiplicities `m i` and pairs `(Q j, Q' j)` of mutually dual components with multiplicities
`n j`. A polynomial model only (see the section docstring). -/
noncomputable def model (P : ι → R[X]) (m : ι → ℕ) (Q Q' : κ → R[X]) (n : κ → ℕ) : R[X] :=
  (∏ i, P i ^ m i) * ∏ j, (Q j * Q' j) ^ n j

/-- **Lemma F (model).** If every self-dual component satisfies `P i (-s) = ε i · P i (s)` and
every pair is `(Q j, η j · Q j (-s))`, then (characteristic `≠ 2`) the model is nonzero and its
central order is `Σ_i m_i [ε_i = -1]` plus an even number. -/
theorem lemmaF {P : ι → R[X]} {m : ι → ℕ} {ε : ι → R} {Q Q' : κ → R[X]} {n : κ → ℕ}
    {η : κ → R} (h2 : (-1 : R) ≠ 1) (hP : ∀ i, P i ≠ 0)
    (hfe : ∀ i, (P i).comp (-X) = C (ε i) * P i) (hQ : ∀ j, Q j ≠ 0) (hη : ∀ j, η j ≠ 0)
    (hpair : ∀ j, Q' j = C (η j) * (Q j).comp (-X)) :
    model P m Q Q' n ≠ 0 ∧
      ∃ e : ℕ, (model P m Q Q' n).rootMultiplicity 0 = forcedOrder m ε + 2 * e := by
  have hQc : ∀ j, (Q j).comp (-X) ≠ 0 := fun j h =>
    hQ j (by rw [← comp_neg_X_comp_neg_X (Q j), h, zero_comp])
  have hCη : ∀ j, ¬ (C (η j)).IsRoot 0 := fun j => by
    simp only [IsRoot.def, eval_C]
    exact hη j
  have hQ'0 : ∀ j, Q' j ≠ 0 := fun j => by
    rw [hpair j]
    exact mul_ne_zero (C_ne_zero.2 (hη j)) (hQc j)
  have hord' : ∀ j, (Q' j).rootMultiplicity 0 = (Q j).rootMultiplicity 0 := fun j => by
    rw [hpair j, rootMultiplicity_mul (mul_ne_zero (C_ne_zero.2 (hη j)) (hQc j)),
      rootMultiplicity_eq_zero (hCη j), zero_add, rootMultiplicity_comp_neg]
  have hpair0 : ∀ j, Q j * Q' j ≠ 0 := fun j => mul_ne_zero (hQ j) (hQ'0 j)
  have hpo : ∀ j, (Q j * Q' j).rootMultiplicity 0 = 2 * (Q j).rootMultiplicity 0 := fun j => by
    rw [rootMultiplicity_mul (hpair0 j), hord']
    ring
  have hA : ∏ i, P i ^ m i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hP i)
  have hB : ∏ j, (Q j * Q' j) ^ n j ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hpair0 j)
  refine ⟨mul_ne_zero hA hB, ?_⟩
  choose e he using fun i => exists_rootMultiplicity_eq_forced (hP i) (hfe i) h2
  refine ⟨∑ i, m i * e i + ∑ j, n j * (Q j).rootMultiplicity 0, ?_⟩
  unfold model forcedOrder
  rw [rootMultiplicity_mul (mul_ne_zero hA hB),
    rootMultiplicity_prod_pow_zero _ _ _ (fun i _ => hP i),
    rootMultiplicity_prod_pow_zero _ _ _ (fun j _ => hpair0 j)]
  simp only [he, hpo]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  · exact Finset.sum_congr rfl fun j _ => by ring

/-- Corollary: the forced order is a lower bound. -/
theorem forcedOrder_le {P : ι → R[X]} {m : ι → ℕ} {ε : ι → R} {Q Q' : κ → R[X]} {n : κ → ℕ}
    {η : κ → R} (h2 : (-1 : R) ≠ 1) (hP : ∀ i, P i ≠ 0)
    (hfe : ∀ i, (P i).comp (-X) = C (ε i) * P i) (hQ : ∀ j, Q j ≠ 0) (hη : ∀ j, η j ≠ 0)
    (hpair : ∀ j, Q' j = C (η j) * (Q j).comp (-X)) :
    forcedOrder m ε ≤ (model P m Q Q' n).rootMultiplicity 0 := by
  obtain ⟨_, e, he⟩ := lemmaF (m := m) (n := n) h2 hP hfe hQ hη hpair
  omega

/-- The sign `(-1) ^ [neg i]` attached to a choice `neg : ι → Bool`. -/
def signOf (neg : ι → Bool) (i : ι) : R := (-1) ^ (neg i).toNat

/-- The realizing self-dual component `s ^ ([neg i] + 2 k i)`. -/
noncomputable def realP (neg : ι → Bool) (k : ι → ℕ) (i : ι) : R[X] := X ^ ((neg i).toNat + 2 * k i)

/-- `s + 1` is not self-dual: `1 - s` is not a constant multiple of `s + 1`
(characteristic `≠ 2`). -/
theorem not_selfDual_X_add_one (h2 : (-1 : R) ≠ 1) :
    ¬ ∃ c : R, (X + 1 : R[X]).comp (-X) = C c * (X + 1) := by
  rintro ⟨c, hc⟩
  rw [add_comp, X_comp, one_comp] at hc
  have h0 := congrArg (fun p : R[X] => p.coeff 0) hc
  have h1 := congrArg (fun p : R[X] => p.coeff 1) hc
  simp only [coeff_add, coeff_neg, coeff_X_zero, coeff_X_one, coeff_one_zero, coeff_C_mul,
    coeff_one, neg_zero, zero_add, add_zero, mul_one, one_ne_zero, if_false, ↓reduceIte] at h0 h1
  apply h2
  first
  | linear_combination h1 - h0
  | linear_combination h0 - h1
  | linear_combination h0 + h1
  | linear_combination -h0 - h1

/-- **Lemma F is sharp (model).** For any signs `neg`, multiplicities `m`, pair multiplicities
`n` and excesses `k`, the model with self-dual components `s ^ ([neg i] + 2 k i)` (sign
`(-1) ^ [neg i]`) and non-self-dual pairs `(s + 1, 1 - s)` satisfies the hypotheses of `lemmaF`
and has central order exactly `forcedOrder + 2 Σ m_i k_i`. With `k = 0` the bound of `lemmaF` is
attained; with `k ≠ 0` any even excess occurs for the same symmetry data. -/
theorem lemmaF_sharp (h2 : (-1 : R) ≠ 1) (neg : ι → Bool) (m : ι → ℕ) (n : κ → ℕ)
    (k : ι → ℕ) :
    (∀ i, realP (R := R) neg k i ≠ 0) ∧
    (∀ i, (realP (R := R) neg k i).comp (-X) = C (signOf neg i) * realP neg k i) ∧
    (¬ ∃ c : R, (X + 1 : R[X]).comp (-X) = C c * (X + 1)) ∧
    (model (realP neg k) m (fun _ : κ => (X + 1 : R[X])) (fun _ => C 1 * (X + 1 : R[X]).comp (-X))
        n).rootMultiplicity 0 = forcedOrder m (signOf (R := R) neg) + 2 * ∑ i, m i * k i := by
  have hP : ∀ i, realP (R := R) neg k i ≠ 0 := fun i => pow_ne_zero _ X_ne_zero
  refine ⟨hP, fun i => ?_, not_selfDual_X_add_one h2, ?_⟩
  · unfold realP signOf
    rw [(realize _).1]
    congr 2
    rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  have hq : ¬ (X + 1 : R[X]).IsRoot 0 := by
    simp only [IsRoot.def, eval_add, eval_X, eval_one, zero_add]
    exact one_ne_zero
  have hq' : ¬ (C 1 * (X + 1 : R[X]).comp (-X)).IsRoot 0 := by
    simp only [IsRoot.def, eval_mul, eval_C, eval_comp, eval_add, eval_neg, eval_X, eval_one,
      neg_zero, zero_add, one_mul]
    exact one_ne_zero
  have hqq : ¬ ((X + 1 : R[X]) * (C 1 * (X + 1 : R[X]).comp (-X))).IsRoot 0 := by
    rw [IsRoot.def, eval_mul]
    exact mul_ne_zero hq hq'
  have hqq0 : (X + 1 : R[X]) * (C 1 * (X + 1 : R[X]).comp (-X)) ≠ 0 := fun h =>
    hqq (by rw [h, IsRoot.def, eval_zero])
  have hA : ∏ i, realP (R := R) neg k i ^ m i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hP i)
  have hB : ∏ j : κ, ((X + 1 : R[X]) * (C 1 * (X + 1 : R[X]).comp (-X))) ^ n j ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ hqq0
  have hPi : ∀ i, (realP (R := R) neg k i).rootMultiplicity 0 = (neg i).toNat + 2 * k i :=
    fun i => (realize _).2
  have hF : ∀ i, (if signOf (R := R) neg i = -1 then m i else 0) = m i * (neg i).toNat :=
    fun i => by
      unfold signOf
      cases neg i
      · have h1 : (-1 : R) ^ (false.toNat) ≠ -1 := by
          rw [Bool.toNat_false, pow_zero]
          exact h2.symm
        rw [if_neg h1, Bool.toNat_false, mul_zero]
      · have h1 : (-1 : R) ^ (true.toNat) = -1 := by
          rw [Bool.toNat_true, pow_one]
        rw [if_pos h1, Bool.toNat_true, mul_one]
  unfold model forcedOrder
  rw [rootMultiplicity_mul (mul_ne_zero hA hB),
    rootMultiplicity_prod_pow_zero _ _ _ (fun i _ => hP i),
    rootMultiplicity_prod_pow_zero _ _ _ (fun j _ => hqq0), rootMultiplicity_eq_zero hqq]
  simp only [hPi, hF, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end LemmaF

end BsdB.ForcedZero
