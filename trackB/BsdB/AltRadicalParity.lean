import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Parity

/-!
# Parity of the radical of an alternating form (X-41)

Campaign X-41 (ticket `bsd-research/review/S-78-tickets.md` §2, project files; report
`bsd-research/review/X-41-howard-generic.md`). Howard's Conjecture 4.4 (Bertolini–Darmon, Mazur;
Howard, arXiv:1202.6343) predicts that, when `s⁻ = 0`, the second anticyclotomic derived height
`h^(2)` (alternating by Howard's Theorem 4.2) on `S_p(E/ℚ)` has radical exactly the universal-norm
line. This file proves the assumption-free linear algebra behind the parity consequence:

* `even_finrank_of_nondegenerate_alt`: over a field of characteristic `≠ 2`, a finite-dimensional
  space carrying a non-degenerate alternating bilinear form has even dimension.
* `odd_finrank_of_ker_eq_span`: if an alternating form has radical (left kernel) equal to the
  line spanned by `u ≠ 0`, the dimension is odd.

So the conjecture contains `s⁺` odd (Selmer parity, known), and nothing about the position of
`E(ℚ) ⊗ ℚ_p` (the statement does not mention it); see `BsdExp.HowardGeneric`.

No new axioms; mainline (no `BsdExp` import).
-/

namespace BsdB.AltRadicalParity

open Module

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- An alternating bilinear form is skew. -/
theorem skew_of_alt (B : LinearMap.BilinForm K V) (hB : ∀ x, B x x = 0) (x y : V) :
    B x y = -B y x := by
  have h := hB (x + y)
  simp only [map_add, LinearMap.add_apply, hB x, hB y, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- A non-degenerate alternating bilinear form lives on an even-dimensional space
(characteristic `≠ 2`). -/
theorem even_finrank_of_nondegenerate_alt [FiniteDimensional K V] (h2 : (2 : K) ≠ 0)
    (B : LinearMap.BilinForm K V) (hB : ∀ x, B x x = 0) (hnd : B.Nondegenerate) :
    Even (finrank K V) := by
  classical
  set b := Module.finBasis K V
  set M := LinearMap.BilinForm.toMatrix b B
  have hdet : M.det ≠ 0 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hnd
  have hT : M.transpose = -M := by
    refine Matrix.ext fun i j => ?_
    simp only [M, Matrix.transpose_apply, Matrix.neg_apply,
      LinearMap.BilinForm.toMatrix_apply]
    exact skew_of_alt B hB _ _
  have hpow : ((-1 : K) ^ Fintype.card (Fin (finrank K V))) * M.det = M.det := by
    rw [← Matrix.det_neg, ← hT, Matrix.det_transpose]
  have h1 : (-1 : K) ^ Fintype.card (Fin (finrank K V)) = 1 := by
    have := mul_right_cancel₀ hdet (hpow.trans (one_mul M.det).symm)
    exact this
  have hne : (-1 : K) ≠ 1 := by
    intro h
    apply h2
    calc (2 : K) = 1 - (-1) := by ring
      _ = 0 := by rw [h, sub_self]
  rw [Fintype.card_fin] at h1
  exact (neg_one_pow_eq_one_iff_even hne).mp h1

/-- **Parity of a one-dimensional radical.** If an alternating form `B` on a finite-dimensional
space has left kernel exactly `K ∙ u` with `u ≠ 0` (characteristic `≠ 2`), the dimension is odd. -/
theorem odd_finrank_of_ker_eq_span [FiniteDimensional K V] (h2 : (2 : K) ≠ 0)
    (B : LinearMap.BilinForm K V) (hB : ∀ x, B x x = 0) {u : V} (hu : u ≠ 0)
    (hker : LinearMap.ker B = K ∙ u) : Odd (finrank K V) := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (K ∙ u)
  have hleft : (B.restrict W).SeparatingLeft := by
    intro w hw
    have hall : ∀ v : V, B (w : V) v = 0 := by
      intro v
      have hv : v ∈ (K ∙ u) ⊔ W := by rw [hW.sup_eq_top]; trivial
      obtain ⟨a, hac, c, hc, rfl⟩ := Submodule.mem_sup.mp hv
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hac
      have hu0 : B u = 0 := by
        have : u ∈ LinearMap.ker B := by rw [hker]; exact Submodule.mem_span_singleton_self u
        exact this
      have hwu : B (w : V) u = 0 := by
        rw [skew_of_alt B hB, hu0]; simp
      have hwc : B (w : V) c = 0 := hw ⟨c, hc⟩
      simp [map_add, map_smul, hwu, hwc]
    have hmem : (w : V) ∈ LinearMap.ker B := LinearMap.ext hall
    rw [hker] at hmem
    have : (w : V) ∈ (K ∙ u) ⊓ W := ⟨hmem, w.2⟩
    rw [hW.inf_eq_bot, Submodule.mem_bot] at this
    exact Subtype.ext this
  have hnd : (B.restrict W).Nondegenerate := by
    refine ⟨hleft, fun y hy => hleft y fun x => ?_⟩
    have h' : B (x : V) (y : V) = 0 := hy x
    show B (y : V) (x : V) = 0
    rw [skew_of_alt B hB, h', neg_zero]
  have hev : Even (finrank K W) :=
    even_finrank_of_nondegenerate_alt h2 (B.restrict W)
      (fun x => hB (x : V)) hnd
  have hsum := Submodule.finrank_add_eq_of_isCompl hW
  rw [finrank_span_singleton hu] at hsum
  rw [← hsum, add_comm]
  exact hev.add_one

end BsdB.AltRadicalParity
