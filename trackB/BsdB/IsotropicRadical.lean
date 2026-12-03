import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Isotropic subspaces contain the radical line (X-42)

Campaign X-42 (ticket `bsd-research/review/S-80-tickets.md` §2, project files; report
`bsd-research/review/X-42-net-general-position.md`). In X-41 the net `a W + b Q₁ + c Q₂` of
alternating heights on `V = Sel ⊗ ℚ_p` (`dim V = 2m+1`, each generic member with a radical line)
was found to span `V` by its radical lines only under an unnamed "general position" condition.
This file proves the assumption-free linear algebra behind one half of the exact form of that
condition (lemma "isotropic′"): a common isotropic subspace of dimension `m + 1` traps every
radical line, so the lines span at most `m + 1 = ⌈s/2⌉` dimensions.

* `two_mul_finrank_isotropic_le`: for any bilinear form `B` and any `B`-isotropic subspace `L`,
  `2 · dim L ≤ dim V + dim (L ⊓ ker B)`.
* `mem_of_isotropic_of_ker_eq_span`: if `dim V = 2m+1`, `ker B = K ∙ u` (`u ≠ 0`) and `L` is
  isotropic of dimension `m+1`, then `u ∈ L`.
* `finrank_span_radicals_le`: for any family of forms `B i` with radical lines `K ∙ u i`, all
  isotropic on one `L` of dimension `m+1`, the span of the `u i` has dimension `≤ m+1`.

No new axioms; mainline (no `BsdExp` import).
-/

namespace BsdB.IsotropicRadical

open Module

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **Isotropic bound.** For any bilinear form `B` and any `B`-isotropic subspace `L`,
`2 · dim L ≤ dim V + dim (L ⊓ ker B)`. -/
theorem two_mul_finrank_isotropic_le (B : LinearMap.BilinForm K V) {L : Submodule K V}
    (hL : ∀ x ∈ L, ∀ y ∈ L, B x y = 0) :
    2 * finrank K L ≤ finrank K V + finrank K ↥(L ⊓ LinearMap.ker B) := by
  have h1 := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := B) L
  have h2 : L ≤ B.orthogonal L := fun y hy =>
    LinearMap.BilinForm.mem_orthogonal_iff.2 fun x hx => hL x hx y hy
  have h3 := Submodule.finrank_mono h2
  omega

/-- **Lemma isotropic′.** On a space of dimension `2m+1`, an isotropic subspace of dimension
`m+1` of a form whose (left) radical is the line `K ∙ u` contains `u`. -/
theorem mem_of_isotropic_of_ker_eq_span (B : LinearMap.BilinForm K V) {u : V} (hu : u ≠ 0)
    (hker : LinearMap.ker B = K ∙ u) {m : ℕ} (hV : finrank K V = 2 * m + 1)
    {L : Submodule K V} (hL : ∀ x ∈ L, ∀ y ∈ L, B x y = 0) (hdim : finrank K L = m + 1) :
    u ∈ L := by
  have hb := two_mul_finrank_isotropic_le B hL
  rw [hker, hV, hdim] at hb
  have h1 : finrank K ↥(K ∙ u) = 1 := finrank_span_singleton hu
  have hle : L ⊓ (K ∙ u) ≤ K ∙ u := inf_le_right
  have heq : L ⊓ (K ∙ u) = K ∙ u := Submodule.eq_of_le_of_finrank_le hle (by omega)
  have hsub : K ∙ u ≤ L := by
    rw [← heq]
    exact inf_le_left
  exact hsub (Submodule.mem_span_singleton_self u)

/-- **Net corollary.** If every form `B i` of a family has radical line `K ∙ u i` and all are
isotropic on a common `L` of dimension `m+1` inside a space of dimension `2m+1`, the radical
lines span at most `m+1` dimensions (they all lie in `L`). -/
theorem finrank_span_radicals_le {ι : Type*} (B : ι → LinearMap.BilinForm K V) (u : ι → V)
    (hu : ∀ i, u i ≠ 0) (hker : ∀ i, LinearMap.ker (B i) = K ∙ u i) {m : ℕ}
    (hV : finrank K V = 2 * m + 1) {L : Submodule K V}
    (hL : ∀ i, ∀ x ∈ L, ∀ y ∈ L, B i x y = 0) (hdim : finrank K L = m + 1) :
    finrank K ↥(Submodule.span K (Set.range u)) ≤ m + 1 := by
  have hsub : Submodule.span K (Set.range u) ≤ L := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact mem_of_isotropic_of_ker_eq_span (B i) (hu i) (hker i) hV (hL i) hdim
  calc finrank K ↥(Submodule.span K (Set.range u)) ≤ finrank K L := Submodule.finrank_mono hsub
    _ = m + 1 := hdim

end BsdB.IsotropicRadical
