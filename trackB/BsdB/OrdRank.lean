import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# B125: "order ≥ rank, with equality iff semisimple" (characteristic-polynomial shape)

Over function fields, `L(E, s)` is (up to trivial factors) the characteristic polynomial of
Frobenius on one cohomology group, so its order at `s = 1` is the *algebraic* multiplicity of
the eigenvalue `q`, while the rank (via the Tate conjecture) is the *geometric* multiplicity.
This file records the rank-general linear-algebra core of that mechanism:

* `geom_le_alg`  : geometric multiplicity ≤ algebraic multiplicity  ("rank ≤ ord");
* `geom_eq_alg_iff` : equality holds iff the eigenspace is the whole generalized eigenspace
  (no Jordan block at `μ`, i.e. Frobenius is semisimple at `μ`).

No splitting of the multiplicity space is needed (methods log B124 addendum).
-/

namespace BsdB.OrdRank

open Module

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] [Module.Finite K M]

theorem geom_le_alg (φ : Module.End K M) (μ : K) :
    finrank K (φ.eigenspace μ) ≤ φ.charpoly.rootMultiplicity μ :=
  LinearMap.finrank_eigenspace_le φ μ

theorem geom_eq_alg_iff (φ : Module.End K M) (μ : K) :
    finrank K (φ.eigenspace μ) = φ.charpoly.rootMultiplicity μ ↔
      φ.eigenspace μ = φ.maxGenEigenspace μ := by
  rw [← LinearMap.finrank_maxGenEigenspace_eq]
  refine ⟨fun h => Submodule.eq_of_le_of_finrank_eq (φ.genEigenspace_le_maximal μ 1) h,
    fun h => by rw [h]⟩


omit [Module.Finite K M] in
lemma mem_eigenspace_iff_sub (φ : Module.End K M) (μ : K) (x : M) :
    x ∈ φ.eigenspace μ ↔ (φ - μ • (1 : Module.End K M)) x = 0 := by
  rw [Module.End.mem_eigenspace_iff, LinearMap.sub_apply, LinearMap.smul_apply,
    one_apply_eq_self, sub_eq_zero]

omit [Module.Finite K M] in
/-- No Jordan block of size `≥ 2` at `μ`: `ker N² ⊆ ker N` for `N = φ - μ`. -/
theorem eigenspace_eq_max_iff (φ : Module.End K M) (μ : K) :
    φ.eigenspace μ = φ.maxGenEigenspace μ ↔
      ∀ x : M, (φ - μ • (1 : Module.End K M)) ((φ - μ • (1 : Module.End K M)) x) = 0 →
        (φ - μ • (1 : Module.End K M)) x = 0 := by
  set N := φ - μ • (1 : Module.End K M) with hN
  constructor
  · intro h x hx
    have : x ∈ φ.maxGenEigenspace μ := (φ.mem_maxGenEigenspace μ x).2 ⟨2, by
      rw [pow_two, mul_apply_eq_comp]; exact hx⟩
    rw [← h] at this
    exact (mem_eigenspace_iff_sub φ μ x).1 this
  · intro h
    refine le_antisymm (φ.genEigenspace_le_maximal μ 1) fun x hx => ?_
    obtain ⟨k, hk⟩ := (φ.mem_maxGenEigenspace μ x).1 hx
    rw [mem_eigenspace_iff_sub]
    induction k generalizing x with
    | zero => simp at hk; simp [hk]
    | succ k ih =>
      rw [pow_succ, mul_apply_eq_comp] at hk
      exact h x (ih (N x) ((φ.mem_maxGenEigenspace μ _).2 ⟨k, hk⟩) hk)

/-- Rank-general shape of function-field BSD: `rank = ord` iff Frobenius has no Jordan block
at `μ` (`ker N² = ker N`). -/
theorem geom_eq_alg_iff_semisimple (φ : Module.End K M) (μ : K) :
    finrank K (φ.eigenspace μ) = φ.charpoly.rootMultiplicity μ ↔
      ∀ x : M, (φ - μ • (1 : Module.End K M)) ((φ - μ • (1 : Module.End K M)) x) = 0 →
        (φ - μ • (1 : Module.End K M)) x = 0 := by
  rw [geom_eq_alg_iff, eigenspace_eq_max_iff]

end BsdB.OrdRank
