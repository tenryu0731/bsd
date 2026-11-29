import BsdB.OrdRank
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# B145: spectral realizations are free — P1 and P3 cost nothing

Every polynomial that splits as `∏ (X - d i)` is the characteristic polynomial of the diagonal
(semisimple, self-adjoint) endomorphism `diag d`, whose `μ`-eigenspace has dimension equal to the
multiplicity of `μ`.  Thus, assuming GRH (all zeros on the critical line, so a real-rooted local
model of `Λ(E, s)` near the centre), a Hilbert–Pólya-type realization with `ord = dim ker` exists
trivially.  For BSD the whole content is therefore the comparison of that eigenspace with
`E(ℚ) ⊗ ℝ` (condition P2 of `trackB/polarized-candidates.md`).  (Methods log B144–B145.)
-/

namespace BsdB.DiagRealization

open Module Polynomial

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

theorem charpoly_diag (d : n → K) :
    (Matrix.toLin' (Matrix.diagonal d)).charpoly = ∏ i, (X - C (d i)) := by
  rw [Matrix.charpoly_toLin', Matrix.charpoly_diagonal]

/-- The diagonal realization has no Jordan blocks. -/
theorem diag_no_jordan (d : n → K) (μ : K) (x : n → K)
    (hx : (Matrix.toLin' (Matrix.diagonal d) - μ • (1 : Module.End K (n → K)))
      ((Matrix.toLin' (Matrix.diagonal d) - μ • (1 : Module.End K (n → K))) x) = 0) :
    (Matrix.toLin' (Matrix.diagonal d) - μ • (1 : Module.End K (n → K))) x = 0 := by
  have key : ∀ y : n → K, (Matrix.toLin' (Matrix.diagonal d) - μ • (1 : Module.End K (n → K))) y
      = fun i => (d i - μ) * y i := by
    intro y; funext i
    simp [Matrix.toLin'_apply, Matrix.mulVec_diagonal, sub_mul]
  rw [key] at hx ⊢
  rw [key] at hx
  funext i
  have := congrFun hx i
  simp only [Pi.zero_apply] at this ⊢
  rcases mul_eq_zero.mp this with h | h
  · simp [sub_eq_zero.mp h]
  · exact h

/-- **P1 + P3 are free**: for a split polynomial `∏ (X - d i)`, the diagonal realization has
`dim ker (φ - μ) = rootMultiplicity μ`. -/
theorem diag_rank_eq_ord (d : n → K) (μ : K) :
    finrank K (Module.End.eigenspace (Matrix.toLin' (Matrix.diagonal d)) μ) =
      (∏ i, (X - C (d i))).rootMultiplicity μ := by
  rw [← charpoly_diag d]
  exact (BsdB.OrdRank.geom_eq_alg_iff_semisimple _ μ).mpr (diag_no_jordan d μ)

end BsdB.DiagRealization
