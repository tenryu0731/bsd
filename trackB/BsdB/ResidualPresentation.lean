import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Residual presentations of families over local rings (B-72)

Campaign B-72 (ticket `bsd-research/review/S-80-tickets.md` §3b, project files; report
`bsd-research/review/B-72-presentation.md`). The question was whether an arithmetic family
(e.g. the horizontal Iwasawa algebra `Λ^hor` of Kriz–Nordentoft, a non-Noetherian inverse
limit of finite group rings) can carry a family object without a presentation (perfect complex).
The report's lemma "residual Betti numbers" says: over an inverse limit of local rings with
surjective transitions, a base-change compatible system of perfect complexes has a perfect
limit whose minimal free ranks are the residual Betti numbers; Noetherianity plays no role.
This file proves the two pieces of linear algebra it rests on.

* `exists_isUnit_lift`: along a surjective local ring homomorphism every invertible matrix
  lifts to an invertible matrix (so isomorphisms of minimal complexes lift stage by stage).
* `isUnit_iff_residue_det_ne_zero`: over a local ring a square matrix (a two-term complex
  `R^n → R^n`) is invertible, i.e. the complex is acyclic, iff its determinant is non-zero in
  the residue field. With `det` the local Euler factor this is lemma "Euler factor": the local
  complex at an auxiliary prime is acyclic iff the Euler factor is a unit
  (orderly primes in Kriz–Nordentoft), otherwise the residual Betti numbers jump.

No new axioms; mainline (no `BsdExp` import).
-/

namespace BsdB.ResidualPresentation

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Lifting invertible matrices along a surjective local ring homomorphism. -/
theorem exists_isUnit_lift {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    [IsLocalHom f] (hf : Function.Surjective f) (M : Matrix n n S) (hM : IsUnit M) :
    ∃ L : Matrix n n R, IsUnit L ∧ f.mapMatrix L = M := by
  choose g hg using hf
  have hmap : f.mapMatrix (M.map g) = M := by
    ext i j
    simp [hg]
  refine ⟨M.map g, ?_, hmap⟩
  rw [Matrix.isUnit_iff_isUnit_det]
  apply isUnit_of_map_unit f
  rw [RingHom.map_det, hmap]
  exact (Matrix.isUnit_iff_isUnit_det M).mp hM

/-- A two-term complex `R^n → R^n` over a local ring is acyclic iff the residue of its
determinant is non-zero. -/
theorem isUnit_iff_residue_det_ne_zero {R : Type*} [CommRing R] [IsLocalRing R]
    (A : Matrix n n R) : IsUnit A ↔ IsLocalRing.residue R A.det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, Ne, IsLocalRing.residue_eq_zero_iff,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]

end BsdB.ResidualPresentation
