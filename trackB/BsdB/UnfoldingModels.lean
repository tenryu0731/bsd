import Mathlib

/-!
# Models for principles 33 (unfolding) and 35 (Euler class) (B-22, unconditional)

Campaign B-22 (`bsd-research/review/S-22-tickets.md` §2) rewrites principles 30, 33 and 35 of
`bsd-research/walls-map.md` as "premise P ⇒ conclusion C" and looks for models satisfying P and
violating C (log `bsd-research/log/B.md` B340〜).

Principle 33 (unfolding). For a two-variable family `G(t, u)` through the central zero of order
`r`, `j_k := ord_{u = 0} [t^k] G`. The finite-dimensional model is
`G(t, u) = det (u • 1 - A - t • B)` with `A` having a zero eigenvalue. In the model:
1. `X_pow_dvd_det_of_cols`: if the columns in `S` of a polynomial matrix are divisible by `X`,
   then `X ^ card S` divides its determinant.
2. `X_pow_dvd_det_line`: if `A` has `card S` zero columns (after a change of basis: the kernel of
   `A` has dimension `≥ card S`), then on every line `(u, t) = (λ c, λ d)` the determinant
   `det (λ • C' - A)` (with `C' = c • 1 - d • B`) is divisible by `λ ^ card S`. So the
   two-variable germ has order `≥ dim ker A` at the origin, i.e. `j_k ≥ r - k` (geometric
   multiplicity bounds the order of the germ; the lower convex hull starts on the line
   `j + k = r`). Which of the `j_k` equal `r - k` is read by the compression `B₀₀` of `B` to
   `ker A` (coefficient `(-1)^k e_k(B₀₀) det(-D)`, checked exactly with sympy in
   `trackB/b22/lidskii.py`): this is the counter-model to principle 33 (j_k reads the number of
   nonzero eigenvalues of `B₀₀`), and it needs an operator `A` with `Λ` as characteristic
   determinant (O2, premise P20-2 of X-10) whose central eigenspace is semisimple (point side).
3. `det_add_smul_eq_zero_of_common_kernel`: a common kernel vector of `A` and `B` is a zero that
   no member of the family loses (`j_k ≥ 1` for all `k`): the protected zero of principle 37,
   which is the pattern of the unipotent (Hardy) family and of families with root number `-1`.

Principle 35 (Euler class). The order at `u = 0` of the equivariant Euler class of
`V = ⊕ L_{μ_i}` counts the massless summands in characteristic `0`, but not in characteristic
`p` (Morava K-theory):
4. `rootMultiplicity_zero_prod_X_sub_C`: the order at `0` of `∏ (X - a_i)` is the number of
   `a_i = 0` (cohomological type, any field).
5. `rootMultiplicity_multiplicative_char_zero`: for the multiplicative formal group
   (`[m](u) = (1 + u)^m - 1`, K-theoretic type) the order is `1` for every charge `m ≠ 0` in
   characteristic `0`.
6. `rootMultiplicity_multiplicative_char_p`: in characteristic `p` (height-one Morava K-theory)
   the order of `[p^k](u) = (1 + u)^{p^k} - 1 = ω_k(u)` is `p ^ k`, the order of the cyclotomic
   Iwasawa polynomial `ω_k` mod `p`. So the characteristic-`p` Euler classes count `p`-adic
   valuations of charges and belong to the `p`-adic type (d′) of principle 35 (W2, `p` side).

No arithmetic input, no extra axioms.
-/

namespace BsdB.UnfoldingModels

open Polynomial

section Unfolding

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- If every entry of the columns in `S` of a polynomial matrix is divisible by `X`, then
`X ^ card S` divides the determinant. -/
theorem X_pow_dvd_det_of_cols (M : Matrix n n R[X]) (S : Finset n)
    (h : ∀ j ∈ S, ∀ i, (X : R[X]) ∣ M i j) :
    (X : R[X]) ^ S.card ∣ M.det := by
  classical
  have h' : ∀ i j, ∃ c : R[X], M i j = (if j ∈ S then (X : R[X]) else 1) * c := by
    intro i j
    by_cases hj : j ∈ S
    · obtain ⟨c, hc⟩ := h j hj i
      exact ⟨c, by rw [if_pos hj, hc]⟩
    · exact ⟨M i j, by rw [if_neg hj, one_mul]⟩
  choose N hN using h'
  have hM : M = Matrix.of N * Matrix.diagonal (fun j => if j ∈ S then (X : R[X]) else 1) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.of_apply, hN i j, mul_comm]
  have hprod : (∏ j, (if j ∈ S then (X : R[X]) else 1)) = (X : R[X]) ^ S.card := by
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [hM, Matrix.det_mul, Matrix.det_diagonal, hprod]
  exact dvd_mul_left _ _

/-- The finite-dimensional unfolding model on a line through the origin: if `A` has `card S`
zero columns, then `det (X • C' - A)` is divisible by `X ^ card S` for every `C'`
(take `C' = c • 1 - d • B` for the line `(u, t) = (X c, X d)` in `det (u • 1 - A - t • B)`). -/
theorem X_pow_dvd_det_line (A C' : Matrix n n R) (S : Finset n)
    (hA : ∀ j ∈ S, ∀ i, A i j = 0) :
    (X : R[X]) ^ S.card ∣ ((X : R[X]) • C'.map Polynomial.C - A.map Polynomial.C).det := by
  apply X_pow_dvd_det_of_cols
  intro j hj i
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply, hA j hj i,
    map_zero, sub_zero, smul_eq_mul]
  exact dvd_mul_right _ _

end Unfolding

open Matrix in
/-- Protected zero: a common kernel vector of `A` and `B` makes every member `A + t • B` of the
family singular. -/
theorem det_add_smul_eq_zero_of_common_kernel {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] (A B : Matrix n n K) (v : n → K) (hv : v ≠ 0) (hA : A *ᵥ v = 0)
    (hB : B *ᵥ v = 0) (t : K) : (A + t • B).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨v, hv, ?_⟩
  first
    | simp [Matrix.add_mulVec, Matrix.smul_mulVec, hA, hB]
    | simp [Matrix.add_mulVec, Matrix.smul_mulVec_assoc, hA, hB]
    | simp [Matrix.add_mulVec, hA, hB]

section EulerClass

/-- Cohomological Euler class: the order at `0` of `∏ (X - a_i)` is the number of `a_i` equal to
`0` (massless summands). -/
theorem rootMultiplicity_zero_prod_X_sub_C {K : Type*} [Field K] [DecidableEq K]
    (s : Multiset K) :
    ((s.map fun a => X - C a).prod).rootMultiplicity 0 = s.count 0 := by
  rw [← Polynomial.count_roots, Polynomial.roots_multiset_prod_X_sub_C]

/-- Multiplicative formal group in characteristic `0`: `(1 + u)^m - 1` has a simple zero at `0`
for every charge `m ≠ 0`. -/
theorem rootMultiplicity_multiplicative_char_zero {K : Type*} [Field K] [CharZero K]
    (m : ℕ) (hm : m ≠ 0) :
    (((X : K[X]) + 1) ^ m - 1).rootMultiplicity 0 = 1 := by
  have hc : ((X : K[X]) + 1) ^ m - 1 = X * (∑ i ∈ Finset.range m, (X + 1) ^ i) := by
    have := geom_sum_mul ((X : K[X]) + 1) m
    rw [add_sub_cancel_right] at this
    rw [← this, mul_comm]
  have hg : ¬ (∑ i ∈ Finset.range m, ((X : K[X]) + 1) ^ i).IsRoot 0 := by
    first
      | simp [Polynomial.IsRoot, Polynomial.eval_finsetSum, Nat.cast_ne_zero, hm]
      | simp [Polynomial.IsRoot, Polynomial.eval_finset_sum, Nat.cast_ne_zero, hm]
      | simp [Polynomial.IsRoot, Nat.cast_ne_zero, hm]
  have hg0 : (∑ i ∈ Finset.range m, ((X : K[X]) + 1) ^ i) ≠ 0 := by
    intro h
    exact hg (by rw [h]; simp [Polynomial.IsRoot])
  rw [hc, Polynomial.rootMultiplicity_mul (mul_ne_zero Polynomial.X_ne_zero hg0),
    Polynomial.rootMultiplicity_eq_zero hg]
  simpa using (Polynomial.rootMultiplicity_X_sub_C_self :
    Polynomial.rootMultiplicity (0 : K) (X - C 0) = 1)

/-- Height-one Morava K-theory: in characteristic `p` the `p ^ k`-series of the multiplicative
formal group, `(1 + u)^{p^k} - 1 = ω_k(u)`, has order `p ^ k` at `0`. -/
theorem rootMultiplicity_multiplicative_char_p {K : Type*} [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] (k : ℕ) :
    (((X : K[X]) + 1) ^ (p ^ k) - 1).rootMultiplicity 0 = p ^ k := by
  have h : ((X : K[X]) + 1) ^ (p ^ k) = X ^ (p ^ k) + 1 := by
    rw [add_pow_char_pow, one_pow]
  rw [h, add_sub_cancel_right]
  simpa using Polynomial.rootMultiplicity_X_sub_C_pow (0 : K) (p ^ k)

end EulerClass

end BsdB.UnfoldingModels
