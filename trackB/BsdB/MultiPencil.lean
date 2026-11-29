import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div

/-!
# Multi-leg pencils: order `r` as a product of `r` first-order vanishings

Track B, B108 (spec: `bsd-research/trackB/multileg-spec.md`, §2).

On the kernel block, suppose the Bockstein of a multi-parameter pencil `A₀ + Σᵢ Xᵢ Bᵢ`
splits into rank-one contributions, one for each "leg": `Σᵢ Xᵢ uᵢ vᵢᵀ = U · diag(X) · Vᵀ`.
Then its determinant is `det U · det V · ∏ Xᵢ` (Cauchy–Binet in the square case). So each
variable vanishes to order exactly one, and on the diagonal `Xᵢ = X` the order is exactly `r`
with leading coefficient `det U · det V`.

This is the linear-algebra shadow of the mechanism by which `r` legs in Yun–Zhang turn
`r` first-order phenomena into an order-`r` one. Nothing here constructs the legs over a
number field: the spec records that the missing input is a global Drinfeld lemma.
-/

namespace BsdB.MultiPencil

open Matrix MvPolynomial

variable {R : Type*} [CommRing R] {r : ℕ}

/-- The multi-leg Bockstein `U · diag(X₁,…,X_r) · Vᵀ` over `R[X₁,…,X_r]`. -/
noncomputable def legs (U V : Matrix (Fin r) (Fin r) R) :
    Matrix (Fin r) (Fin r) (MvPolynomial (Fin r) R) :=
  U.map C * diagonal (fun i => X i) * (V.map C)ᵀ

theorem det_legs (U V : Matrix (Fin r) (Fin r) R) :
    (legs U V).det = C (U.det * V.det) * ∏ i, X i := by
  rw [legs, det_mul, det_mul, det_diagonal, det_transpose, map_mul,
    RingHom.map_det, RingHom.map_det]
  simp only [RingHom.mapMatrix_apply]
  ring

/-- Restricting to the diagonal `Xᵢ = X` gives `det U · det V · X^r`. -/
theorem diag_det_legs (U V : Matrix (Fin r) (Fin r) R) :
    aeval (fun _ => Polynomial.X) (legs U V).det =
      Polynomial.C (U.det * V.det) * Polynomial.X ^ r := by
  rw [det_legs, map_mul, aeval_C, map_prod]
  simp only [aeval_X, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

/-- If `det U · det V ≠ 0`, the diagonal vanishes to order exactly `r`. -/
theorem diag_order_eq (U V : Matrix (Fin r) (Fin r) R) (h : U.det * V.det ≠ 0) :
    (Polynomial.X : Polynomial R) ^ r ∣ aeval (fun _ => Polynomial.X) (legs U V).det ∧
      ¬ (Polynomial.X : Polynomial R) ^ (r + 1) ∣ aeval (fun _ => Polynomial.X) (legs U V).det := by
  rw [diag_det_legs]
  refine ⟨dvd_mul_left _ _, fun hd => h ?_⟩
  have := (Polynomial.X_pow_dvd_iff.1 hd) r (Nat.lt_succ_self r)
  rwa [Polynomial.coeff_C_mul_X_pow, ite_eq_left_of_eq_true _ _ (eq_self r)] at this

end BsdB.MultiPencil
