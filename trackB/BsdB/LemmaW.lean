import Mathlib

/-!
# Lemma W: a local factor `det(1 - N^{-s} A)` has no zero right of its weight line (L-23)

Campaign L-23 (ticket `bsd-research/review/S-52-tickets.md` §6 (1), project files), formalising
the elementary lemma of B-45 (`bsd-research/review/B-45-pi-last-hole.md`, "lemma W").

B-45 asked whether a product formula `L(E,s) = ∏_i F_i(s)` could read the order of vanishing at the
centre through one of its factors. A factor of local-polynomial type is
`F(s) = det(1 - N^{-s} A)` for a finite square matrix `A` (the Frobenius on a finite-dimensional
space) and an integer `N > 1`. Lemma W says that if every eigenvalue `α` of `A` has
`|α| ≤ N^{w/2}` ("pure of weight `≤ w`"), then `F(s) ≠ 0` for `Re s > w/2`, **whatever the indexing
of the product**. So a factor vanishing at the centre `s` needs an eigenvalue of norm `N^{Re s}`;
for `L(E,s)` (`w = 1`, centre `s = 1`) an eigenvalue of weight `2 = w + 1` (B-45: a Tate class,
i.e. a point, or the `H¹` of a base curve, O2).

Main results (no hypotheses beyond the stated ones; Mathlib only):
* `det_one_sub_eq_zero_iff`: `det(1 - A) = 0 ↔ 1` is an eigenvalue of `A` (any field).
* `det_one_sub_ne_zero`: if every eigenvalue has norm `< 1`, then `det(1 - A) ≠ 0`
  (any normed field).
* `det_one_sub_smul_eq_zero_iff`: `det(1 - c • A) = 0 ↔ c ≠ 0 ∧ c⁻¹` is an eigenvalue of `A`.
* `det_one_sub_cpow_smul_eq_zero_iff`: `det(1 - N^{-s} A) = 0 ↔ N^s` is an eigenvalue of `A`.
* **`det_one_sub_cpow_smul_ne_zero` (lemma W)**: eigenvalues of norm `≤ N^{w/2}` and
  `w/2 < Re s` give `det(1 - N^{-s} A) ≠ 0`.
* `exists_eigenvalue_norm_eq_of_det_eq_zero`: a zero at `s` forces an eigenvalue of norm
  `N^{Re s}` (the "weight `w + 1`" reading at the centre).
* `prod_det_one_sub_cpow_smul_ne_zero`: the same for a finite product of such factors, with
  arbitrary matrix sizes, bases `N_i` and weights `w_i ≤ w` (independence of the indexing).
* `det_one_sub_smul_companion`: the `2 × 2` case `det(1 - c • [[a, -q], [1, 0]]) = 1 - a c + q c²`,
  the shape of the good local factor `1 - a_ℓ ℓ^{-s} + ℓ^{1-2s}` of an elliptic curve
  (`c = ℓ^{-s}`, `q = ℓ`), as a check that the determinant form matches the usual one.

This is a statement about finite matrices, not about `L(E,s)`. For the good local factors of
`L(E,s)` the input `w = 1` is Hasse's bound `|a_ℓ| ≤ 2√ℓ` (the eigenvalues of the companion matrix
have norm `√ℓ`); the lemma then says that no local factor vanishes at the centre, since
`Re s = 1 > w/2 = 1/2`. It moves no wall: it records why a product of local polynomials of
weight `≤ 1` cannot carry the order at the centre (B-45 type (a)).
-/

open Matrix

namespace BsdB.LemmaW

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `det(1 - A) = 0` iff `1` is an eigenvalue of `A`. -/
theorem det_one_sub_eq_zero_iff {K : Type*} [Field K] (A : Matrix n n K) :
    (1 - A).det = 0 ↔ ∃ v : n → K, v ≠ 0 ∧ A *ᵥ v = v := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v, hv, h⟩
    refine ⟨v, hv, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h
    exact h.symm
  · rintro ⟨v, hv, h⟩
    exact ⟨v, hv, by rw [Matrix.sub_mulVec, Matrix.one_mulVec, h, sub_self]⟩

/-- If every eigenvalue of `A` has norm `< 1`, then `det(1 - A) ≠ 0`. -/
theorem det_one_sub_ne_zero {K : Type*} [NormedField K] (A : Matrix n n K)
    (hA : ∀ (α : K) (v : n → K), v ≠ 0 → A *ᵥ v = α • v → ‖α‖ < 1) : (1 - A).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hAv⟩ := (det_one_sub_eq_zero_iff A).1 h
  have h1 := hA 1 v hv (by rw [one_smul]; exact hAv)
  rw [norm_one] at h1
  exact lt_irrefl _ h1

/-- `det(1 - c • A) = 0` iff `c ≠ 0` and `c⁻¹` is an eigenvalue of `A`. -/
theorem det_one_sub_smul_eq_zero_iff {K : Type*} [Field K] (A : Matrix n n K) (c : K) :
    (1 - c • A).det = 0 ↔ c ≠ 0 ∧ ∃ v : n → K, v ≠ 0 ∧ A *ᵥ v = c⁻¹ • v := by
  rw [det_one_sub_eq_zero_iff]
  constructor
  · rintro ⟨v, hv, h⟩
    have hc : c ≠ 0 := by
      rintro rfl
      rw [zero_smul, Matrix.zero_mulVec] at h
      exact hv h.symm
    refine ⟨hc, v, hv, ?_⟩
    rw [Matrix.smul_mulVec] at h
    calc A *ᵥ v = c⁻¹ • (c • A *ᵥ v) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = c⁻¹ • v := by rw [h]
  · rintro ⟨hc, v, hv, h⟩
    refine ⟨v, hv, ?_⟩
    rw [Matrix.smul_mulVec, h, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- `det(1 - N^{-s} A) = 0` iff `N^s` is an eigenvalue of `A` (`N > 0`). -/
theorem det_one_sub_cpow_smul_eq_zero_iff (A : Matrix n n ℂ) {N : ℕ} (hN : 0 < N) (s : ℂ) :
    (1 - (N : ℂ) ^ (-s) • A).det = 0 ↔ ∃ v : n → ℂ, v ≠ 0 ∧ A *ᵥ v = (N : ℂ) ^ s • v := by
  have hc : (N : ℂ) ^ (-s) ≠ 0 := norm_pos_iff.1 (Complex.norm_natCast_cpow_pos_of_pos hN _)
  rw [det_one_sub_smul_eq_zero_iff, and_iff_right hc, Complex.cpow_neg, inv_inv]

/-- A zero of `det(1 - N^{-s} A)` at `s` forces an eigenvalue of `A` of norm `N^{Re s}`. At the
centre `s = 1` of `L(E,s)` this is an eigenvalue of weight `2`, one more than the weight `1` of the
local factors of `E` (B-45). -/
theorem exists_eigenvalue_norm_eq_of_det_eq_zero (A : Matrix n n ℂ) {N : ℕ} (hN : 0 < N)
    {s : ℂ} (h : (1 - (N : ℂ) ^ (-s) • A).det = 0) :
    ∃ (α : ℂ) (v : n → ℂ), v ≠ 0 ∧ A *ᵥ v = α • v ∧ ‖α‖ = (N : ℝ) ^ s.re := by
  obtain ⟨v, hv, hAv⟩ := (det_one_sub_cpow_smul_eq_zero_iff A hN s).1 h
  exact ⟨_, v, hv, hAv, Complex.norm_natCast_cpow_of_pos hN s⟩

/-- **Lemma W** (B-45). If every eigenvalue of `A` has norm `≤ N^{w/2}` (`N > 1`), then the factor
`det(1 - N^{-s} A)` does not vanish for `Re s > w/2`. -/
theorem det_one_sub_cpow_smul_ne_zero (A : Matrix n n ℂ) {N : ℕ} (hN : 1 < N) {w : ℝ}
    (hA : ∀ (α : ℂ) (v : n → ℂ), v ≠ 0 → A *ᵥ v = α • v → ‖α‖ ≤ (N : ℝ) ^ (w / 2))
    {s : ℂ} (hs : w / 2 < s.re) : (1 - (N : ℂ) ^ (-s) • A).det ≠ 0 := by
  intro h
  obtain ⟨α, v, hv, hAv, hα⟩ := exists_eigenvalue_norm_eq_of_det_eq_zero A (by omega) h
  have h1 := hA α v hv hAv
  have h2 : (N : ℝ) ^ (w / 2) < (N : ℝ) ^ s.re :=
    Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hN) hs
  linarith

/-- **Lemma W for a finite product**, independent of the indexing: factors of arbitrary sizes,
bases `N_i > 1` and weights `w_i ≤ w`. -/
theorem prod_det_one_sub_cpow_smul_ne_zero {ι : Type*} (S : Finset ι) {d : ι → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] (A : ∀ i, Matrix (d i) (d i) ℂ) (N : ι → ℕ)
    (hN : ∀ i ∈ S, 1 < N i) {w : ℝ}
    (hA : ∀ i ∈ S, ∀ (α : ℂ) (v : d i → ℂ), v ≠ 0 → A i *ᵥ v = α • v →
      ‖α‖ ≤ (N i : ℝ) ^ (w / 2))
    {s : ℂ} (hs : w / 2 < s.re) : ∏ i ∈ S, (1 - (N i : ℂ) ^ (-s) • A i).det ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i hi => det_one_sub_cpow_smul_ne_zero (A i) (hN i hi) (hA i hi) hs

/-- The `2 × 2` companion form of a good local factor: `det(1 - c • [[a, -q], [1, 0]]) =
1 - a c + q c²`. With `c = ℓ^{-s}`, `a = a_ℓ`, `q = ℓ` this is `1 - a_ℓ ℓ^{-s} + ℓ^{1-2s}`. -/
theorem det_one_sub_smul_companion {R : Type*} [CommRing R] (a q c : R) :
    (1 - c • !![a, -q; 1, 0]).det = 1 - a * c + q * c ^ 2 := by
  have hM : (1 - c • !![a, -q; 1, 0] : Matrix (Fin 2) (Fin 2) R) =
      !![1 - c * a, c * q; -c, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply] <;> ring
  rw [hM, Matrix.det_fin_two_of]
  ring

end BsdB.LemmaW
