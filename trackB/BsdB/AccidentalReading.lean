import Mathlib

/-!
# Reading accidental zeros with Gram formulas: positivity models for principle 37 (B-23, unconditional)

Campaign B-23 (`bsd-research/review/S-23-tickets.md` §1, log `bsd-research/log/B.md` B350〜)
rewrites principle 37 of `bsd-research/walls-map.md` ("∞-side central derivative formulas only
read zeros forced by an incoherent root number") as "premise P ⇒ conclusion C". The ∞-side
formulas have the shape `L^{(k)}(centre) = C · det ⟨z_i, z_j⟩` (a Gram determinant of `k` global
objects for a global height pairing). An accidental zero at the forced level (`L^{(k)} = 0`) can
be read by such a formula in exactly three ways (B351):

* (α) the objects `z_i` are linearly dependent (torsion Heegner point, vanishing toric period);
* (β) the objects are independent but the pairing degenerates on their span;
* (γ) there are more objects than the forced order (accidental objects).

The premise that the principle leaves unwritten is positivity of the pairing (Néron–Tate,
Hodge index). This file proves the finite-dimensional content of that premise and of the models
of B352. Nothing here is a statement about `L(E, s)`.

1. `det_gram_pos`, `not_injective_of_det_gram_eq_zero`: for a positive definite pairing a Gram
   determinant of independent objects is positive, so a vanishing Gram determinant means (α).
   Mechanism (β) is impossible under positivity.
2. `det_ne_zero_of_posDef_add_conjTranspose`, `det_gram_diagonal_ne_zero_of_re_pos`: the same for
   accretive matrices (positive definite Hermitian part). In the metric-graph model
   `det (I - B e^{-sL})` (H-22) the first Taylor coefficient is proportional to
   `det (Zᴴ diag(ℓ) Z)` (`Z` a basis of `H₁`); complex lengths with `Re ℓ_e > 0` never make it
   vanish.
3. `theta_gram_det_eq_zero`, `theta_cycles_injective`: positivity is necessary. On the theta
   graph with lengths `(1, 1, -1/2)` the `H₁` Gram determinant `ab + bc + ca` vanishes on
   independent cycles; there the order jumps from `b₁ = 2` to `3` (log B352, `trackB/b23/`).
4. `det_two_diag_zero_add_smul`: the jump coefficient in the smallest operator model
   `det (diag(0, d) + t • B)`: the `t` coefficient is the compression `B 0 0` times `d`; when it
   vanishes, the next coefficient is the full `det B` (it involves the off-kernel block). In
   general the next coefficient needs the resolvent off the kernel (B352: checked exactly with
   sympy and mpmath, `trackB/b23/schur.py`), i.e. an operator (quadrant (1) of walls-map step 25).
5. `det_sub_smul_even_of_skew`: if `A` is symmetric and `B` skew, `det (u • 1 - A - t • B)` is even
   in `t`, so its odd `t`-coefficients vanish identically: a forced zero coming from a functional
   equation in the parameter (root-number type), not an accidental one.

No arithmetic input, no extra axioms.
-/

namespace BsdB.AccidentalReading

open Matrix

section Positivity

variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]

/-- Gram determinant of independent objects for a positive definite real pairing is positive. -/
theorem det_gram_pos {Q : Matrix m m ℝ} (hQ : Q.PosDef) {Z : Matrix m k ℝ}
    (hZ : Function.Injective Z.mulVec) : 0 < (Zᴴ * Q * Z).det :=
  (hQ.conjTranspose_mul_mul_same hZ).det_pos

/-- (α) is the only way a Gram formula with a positive definite pairing can vanish: the objects
are linearly dependent (the map `Z` is not injective). -/
theorem not_injective_of_det_gram_eq_zero {Q : Matrix m m ℝ} (hQ : Q.PosDef) {Z : Matrix m k ℝ}
    (h : (Zᴴ * Q * Z).det = 0) : ¬ Function.Injective Z.mulVec := fun hZ =>
  (det_gram_pos hQ hZ).ne' h

end Positivity

section Accretive

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {K : Type*} [Field K] [PartialOrder K] [StarRing K]

/-- A matrix whose Hermitian part `M + Mᴴ` is positive definite is invertible. -/
theorem det_ne_zero_of_posDef_add_conjTranspose {M : Matrix n n K} (hM : (M + Mᴴ).PosDef) :
    M.det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hpos := hM.dotProduct_mulVec_pos hv
  have hstar : star v ᵥ* Mᴴ = 0 := by
    rw [← Matrix.star_mulVec, hMv, star_zero]
  rw [Matrix.add_mulVec, hMv, zero_add, Matrix.dotProduct_mulVec, hstar, zero_dotProduct] at hpos
  exact lt_irrefl _ hpos

open scoped ComplexOrder in
/-- Complex lengths with positive real parts never make the cycle Gram determinant vanish: the
Hermitian part of `Zᴴ diag(ℓ) Z` is `Zᴴ diag(2 Re ℓ) Z`, positive definite when `Z` is
injective. -/
theorem det_gram_diagonal_ne_zero_of_re_pos {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k] {Z : Matrix m k ℂ} (hZ : Function.Injective Z.mulVec)
    {ℓ : m → ℂ} (hℓ : ∀ e, 0 < (ℓ e).re) : (Zᴴ * diagonal ℓ * Z).det ≠ 0 := by
  apply det_ne_zero_of_posDef_add_conjTranspose
  have h1 : (Zᴴ * diagonal ℓ * Z)ᴴ = Zᴴ * (diagonal ℓ)ᴴ * Z := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have h2 : diagonal ℓ + (diagonal ℓ)ᴴ = diagonal (fun e => ℓ e + star (ℓ e)) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_add]
    rfl
  rw [h1, ← Matrix.add_mul, ← Matrix.mul_add, h2]
  refine Matrix.PosDef.conjTranspose_mul_mul_same (Matrix.PosDef.diagonal fun e => ?_) hZ
  change 0 < ℓ e + (starRingEnd ℂ) (ℓ e)
  rw [Complex.add_conj, Complex.zero_lt_real]
  linarith [hℓ e]

end Accretive

section Theta

/-- A basis of `H₁` of the theta graph (three parallel edges): cycles `e₀ - e₁` and `e₁ - e₂`. -/
def thetaCycles : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; -1, 1; 0, -1]

/-- Indefinite lengths `(1, 1, -1/2)`: `ab + bc + ca = 0`. -/
noncomputable def thetaLengths : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 1, -1 / 2]

theorem theta_cycles_injective : Function.Injective thetaCycles.mulVec := by
  intro v w h
  have h0 := congrFun h 0
  have h2 := congrFun h 2
  simp [thetaCycles, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h2
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h2

/-- Positivity is necessary: with one negative length the `H₁` Gram determinant of the theta
graph vanishes on independent cycles (mechanism (β); the order of `det (I - B e^{-sL})` at
`s = 0` jumps from `2` to `3`, log B352). -/
theorem theta_gram_det_eq_zero : (thetaCyclesᴴ * thetaLengths * thetaCycles).det = 0 := by
  rw [Matrix.det_fin_two]
  simp [thetaCycles, thetaLengths, Matrix.mul_apply, Matrix.mul_diagonal, Fin.sum_univ_three,
    Matrix.conjTranspose_apply]
  norm_num

end Theta

section Jump

variable {R : Type*} [CommRing R]

/-- The smallest operator model of a jump: in `det (diag(0, d) + t • B)` the coefficient of `t`
is the compression `B 0 0` times `d`, and the coefficient of `t ^ 2` is `det B`. -/
theorem det_two_diag_zero_add_smul (d t : R) (B : Matrix (Fin 2) (Fin 2) R) :
    (diagonal ![0, d] + t • B).det = t * (B 0 0 * d) + t ^ 2 * B.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp [Matrix.diagonal_apply]
  ring

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Protection by a functional equation in the parameter: if `A` is symmetric and `B` is skew,
`det (u • 1 - A - t • B)` is even in `t`. -/
theorem det_sub_smul_even_of_skew (A B : Matrix n n R) (hA : Aᵀ = A) (hB : Bᵀ = -B) (u t : R) :
    (u • (1 : Matrix n n R) - A - t • B).det = (u • (1 : Matrix n n R) - A - (-t) • B).det := by
  rw [← Matrix.det_transpose]
  congr 1
  rw [Matrix.transpose_sub, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_one, hA, hB, smul_neg, neg_smul]

end Jump

end BsdB.AccidentalReading
