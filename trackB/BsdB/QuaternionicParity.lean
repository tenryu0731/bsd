import Mathlib
import BsdB.FunctorialModel

/-!
# Quaternionic parity of an antilinear `J` with `J² = -1` (X-36, Lemma C)

Campaign X-36 (ticket `bsd-research/review/S-72-tickets.md` §4, project files; report
`bsd-research/review/X-36-noncompact-kernel.md`). Principle 16 says the continuous `H¹` of a
locally compact group whose kernel to `C_ℚ` is compact vanishes on irreducible `ρ ≠ 1`. X-36 drops
compactness of the kernel. The new piece of `H¹(G, ρ_E)` is `Hom_Q(N^ab, ρ_E)` (Lemma A, on paper),
and it carries a quaternionic structure (Lemma C): the parameter `ρ_E` of a tempered `π_E` has
bounded image and determinant `1`, hence lies in `SU(2) = Sp(1)`, so there is a continuous,
`G`-equivariant, antilinear `J` on `ρ_E` with `J² = -1`. Acting value-wise on cochains, `J`
commutes with the differential and induces on every `H^n_cont(G, ρ_E)` (any topological group `G`)
an antilinear map with square `-1`. (This translation is on paper; Mathlib has no continuous group
cohomology.)

This file proves the finite-dimensional linear algebra that turns that structure into parity:

* `even_finrank_of_antilinear_sq_neg_one`: a finite-dimensional complex vector space with a
  `starRingEnd ℂ`-semilinear `J` such that `J (J v) = -v` has even dimension.

Consequence (paper): `dim_ℂ H¹(G, ρ_E ⊗ |·|^t)` (`t` real) is even for every `G`, so
`dim_ℂ H¹(G, ρ_E) = rank E(ℚ)` is impossible whenever the rank is odd; the right count is the
quaternionic dimension. The proof reduces to the coordinate matrix `A` of `J`, which satisfies
`A * Ā = -1`, and to `BsdB.FunctorialModel.even_card_of_mul_conj_eq_neg_one` (X-25).

No new axioms; mainline (no `BsdExp` import).
-/

namespace BsdB.QuaternionicParity

open Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The coordinate matrix of a semilinear `J` in the basis `Module.finBasis ℂ V`:
column `j` holds the coordinates of `J (b j)`. -/
noncomputable def coordMatrix (J : V →ₛₗ[starRingEnd ℂ] V) :
    Matrix (Fin (finrank ℂ V)) (Fin (finrank ℂ V)) ℂ :=
  fun i j => (Module.finBasis ℂ V).repr (J ((Module.finBasis ℂ V) j)) i

/-- In coordinates, an antilinear map is `x ↦ A x̄`. -/
theorem repr_apply (J : V →ₛₗ[starRingEnd ℂ] V) (v : V) (i : Fin (finrank ℂ V)) :
    (Module.finBasis ℂ V).repr (J v) i =
      ∑ j, coordMatrix J i j * starRingEnd ℂ ((Module.finBasis ℂ V).repr v j) := by
  set b := Module.finBasis ℂ V with hb
  have hv : v = ∑ j, b.repr v j • b j := (b.sum_repr v).symm
  conv_lhs => rw [hv]
  rw [map_sum, map_sum, Finsupp.coe_finset_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smulₛₗ, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- The coordinate matrix of `J` with `J² = -1` satisfies `A * Ā = -1`. -/
theorem coordMatrix_mul_conj (J : V →ₛₗ[starRingEnd ℂ] V) (hJ : ∀ v, J (J v) = -v) :
    coordMatrix J * (coordMatrix J).map (starRingEnd ℂ) = -1 := by
  ext i k
  have h := repr_apply J (J ((Module.finBasis ℂ V) k)) i
  rw [hJ, map_neg, Finsupp.neg_apply, Basis.repr_self, Finsupp.single_apply] at h
  rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply]
  simp only [Matrix.map_apply]
  have e : ∀ j, coordMatrix J j k = (Module.finBasis ℂ V).repr (J ((Module.finBasis ℂ V) k)) j :=
    fun j => rfl
  simp only [e]
  rw [← h]
  by_cases hik : i = k
  · subst hik; simp
  · simp [hik, Ne.symm hik]

/-- **Lemma C (linear algebra core).** A finite-dimensional complex vector space with an
antilinear `J`, `J² = -1` (a quaternionic structure) has even complex dimension. -/
theorem even_finrank_of_antilinear_sq_neg_one (J : V →ₛₗ[starRingEnd ℂ] V)
    (hJ : ∀ v, J (J v) = -v) : Even (finrank ℂ V) := by
  have h := BsdB.FunctorialModel.even_card_of_mul_conj_eq_neg_one _ (coordMatrix_mul_conj J hJ)
  simpa using h

end BsdB.QuaternionicParity
