import Mathlib
import BsdExp.Conjectures

/-!
# A-46 theorem 1, the direct part: only the forced relation ⇒ `det X ≠ 0` (L-17)

Campaign L-17 item (3) (review `bsd-research/review/L-17-barrier-lemmas.md`, log `L85`–).

A-46 §1 proves on paper that `MCC_G(4)` `[AS-36]` holds for a `4 × 4` matrix `X` whose
`ℚ`-polynomial relations are exactly the multiples of `Pf(X - Xᵀ)` (`[AS-43]`). The full proof uses
that `ℚ[X]/(Pf)` is a UFD (Klein quadric), the Flanders / Dasgupta–Kakde theorem 2.2 on spaces of
bounded rank and the Koszul syzygies; none of these is in Mathlib `2a7a1fb`, so it is not
formalised (L-17's estimate is in the review). A-46 §1, note (1), observes that the same
hypothesis gives the conclusion that matters (Leopoldt_G-type non-degeneracy `det X ≠ 0`)
directly, and this is what is formalised here.

* `det_ne_zero_of_relations_vanish_at_one` (no hypothesis): if every rational polynomial relation
  of the entries of `X` vanishes at the identity matrix, then `det X ≠ 0` (apply it to the
  generic determinant, which is `1` at the identity).
* `det_ne_zero_of_forcedRelationsPf4` (assumes `[AS-43]`): `Pf(X - Xᵀ)` vanishes at every
  symmetric matrix, in particular at `1`, so only-the-forced-relation implies `det X ≠ 0`.

These are statements about matrices, not about a curve; `[AS-43]` is our working hypothesis.
-/

open Matrix

namespace BsdExp.MCCG4Direct

/-- The generic `4 × 4` determinant evaluates to `1` at the identity matrix. -/
theorem eval_one_det_generic :
    MvPolynomial.eval (fun p : Fin 4 × Fin 4 => (1 : Matrix (Fin 4) (Fin 4) ℚ) p.1 p.2)
      (mvPolynomialX (Fin 4) (Fin 4) ℚ).det = 1 := by
  have h := congrArg Matrix.det (mvPolynomialX_mapMatrix_eval (1 : Matrix (Fin 4) (Fin 4) ℚ))
  rw [Matrix.det_one, ← RingHom.map_det] at h
  exact h

/-- The generic determinant evaluated at the entries of `X` is `det X`. -/
theorem aeval_det_generic {K : Type*} [Field K] [CharZero K] (X : Matrix (Fin 4) (Fin 4) K) :
    MvPolynomial.aeval (fun p : Fin 4 × Fin 4 => X p.1 p.2)
      (mvPolynomialX (Fin 4) (Fin 4) ℚ).det = X.det := by
  have h := congrArg Matrix.det (mvPolynomialX_mapMatrix_aeval (R := ℚ) X)
  rw [← AlgHom.map_det] at h
  exact h

/-- **No hypothesis.** If every `ℚ`-polynomial relation among the entries of `X` vanishes at the
identity matrix, then `det X ≠ 0`. -/
theorem det_ne_zero_of_relations_vanish_at_one {K : Type*} [Field K] [CharZero K]
    {X : Matrix (Fin 4) (Fin 4) K}
    (h : ∀ P : MvPolynomial (Fin 4 × Fin 4) ℚ,
      MvPolynomial.aeval (fun p : Fin 4 × Fin 4 => X p.1 p.2) P = 0 →
        MvPolynomial.eval (fun p : Fin 4 × Fin 4 => (1 : Matrix (Fin 4) (Fin 4) ℚ) p.1 p.2) P
          = 0) :
    X.det ≠ 0 := by
  intro hdet
  have h0 := h _ ((aeval_det_generic X).trans hdet)
  rw [eval_one_det_generic] at h0
  exact one_ne_zero h0

/-- `Pf(X - Xᵀ)` vanishes at the identity matrix (indeed at every symmetric matrix). -/
theorem eval_one_pfAntisymm4 :
    MvPolynomial.eval (fun p : Fin 4 × Fin 4 => (1 : Matrix (Fin 4) (Fin 4) ℚ) p.1 p.2)
      Conj.pfAntisymm4 = 0 := by
  first
  | simp [Conj.pfAntisymm4, Matrix.one_apply]
  | norm_num [Conj.pfAntisymm4, Matrix.one_apply]

/-- **A-46 theorem 1, direct part** (experimental): if the only `ℚ`-polynomial relations among
the 16 entries of `X` are the multiples of `Pf(X - Xᵀ)` (`[AS-43]`), then `det X ≠ 0`. Only the
direction "relation ⇒ multiple of `Pf`" of `[AS-43]` is used. -/
theorem det_ne_zero_of_forcedRelationsPf4 {K : Type*} [Field K] [CharZero K]
    {X : Matrix (Fin 4) (Fin 4) K} (hX : Conj.ForcedRelationsPf4 X) : X.det ≠ 0 := by
  refine det_ne_zero_of_relations_vanish_at_one fun P hP => ?_
  obtain ⟨q, rfl⟩ := (hX P).1 hP
  rw [map_mul, eval_one_pfAntisymm4, zero_mul]

end BsdExp.MCCG4Direct
