import Mathlib

/-!
# Direction freedom: degenerate derived pairings in an infinite-dimensional space of directions (B-28)

Model of the derived (Bockstein) pairing of a `ℤ_p`-extension as a function of its direction.
For a `ℤ_p`-extension given by `ψ ∈ Hom(G_K, ℤ_p)`, the Bockstein map is cup product with `ψ`,
so the derived pairing `B ψ` on the (finite-dimensional) Selmer space `W` depends *linearly*
on `ψ` (B-28, bsd-research/log/B.md B391; the Galois-cohomological identification is standard
and not formalised here).

* `exists_mem_ker_not_mem_span`: if the space of directions `V` is infinite-dimensional and
  the target `M` is finite-dimensional, then for every fixed direction `d` some `ψ` outside the
  line `k ∙ d` is killed by `h`.
* `exists_direction_pairing_eq_zero`: applied to `h = B : V →ₗ (W →ₗ W →ₗ k)`: there is a
  direction `ψ ∉ k ∙ d` whose pairing vanishes identically.  In a global function field of
  characteristic `p`, `Hom_cont(G_{K,S}, ℤ_p)` is infinite-dimensional (the local unit group
  `U¹_v` is `ℤ_p^ℕ`), so with `d = deg` (the constant `ℤ_p`-extension) this gives geometric
  `ℤ_p`-extensions where the Selmer form of Schneider's conjecture fails whenever the Selmer
  corank is positive.  Over `ℚ` the space of directions is a line and the lemma is empty.
* `finite_degenerate_of_det_ne_zero`: if the pairing in one direction (`A`, e.g. the constant
  direction, non-degenerate by Frobenius/positivity) is non-degenerate, then on any line
  `A + t • B` only finitely many `t` are degenerate.  So non-degeneracy in *generic* geometric
  directions is borrowed from the one known direction and carries nothing new.

Linear algebra only; no arithmetic input.
-/

namespace BsdB.DirectionFreedom

variable {k V M : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup M] [Module k M]

/-- In an infinite-dimensional space of directions, the kernel of a linear map to a
finite-dimensional space is not contained in any line. -/
theorem exists_mem_ker_not_mem_span [FiniteDimensional k M] (hV : ¬ FiniteDimensional k V)
    (h : V →ₗ[k] M) (d : V) : ∃ ψ : V, h ψ = 0 ∧ ψ ∉ Submodule.span k {d} := by
  by_contra hcon
  push Not at hcon
  have hle : LinearMap.ker h ≤ Submodule.span k {d} := fun ψ hψ =>
    hcon ψ (LinearMap.mem_ker.mp hψ)
  have : FiniteDimensional k (Submodule.span k {d}) :=
    (Submodule.fg_iff_finiteDimensional _).1 (Submodule.fg_span_singleton d)
  have : FiniteDimensional k (LinearMap.ker h) := Submodule.finiteDimensional_of_le hle
  apply hV
  have h1 : ((⊤ : Submodule k V).map h).FG := by
    rw [Submodule.map_top]
    exact (Submodule.fg_iff_finiteDimensional _).2 inferInstance
  have h2 : ((⊤ : Submodule k V) ⊓ LinearMap.ker h).FG := by
    rw [top_inf_eq]
    exact (Submodule.fg_iff_finiteDimensional _).2 inferInstance
  exact Module.finite_def.2 (Submodule.fg_of_fg_map_of_fg_inf_ker h h1 h2)

/-- A linear family of bilinear pairings on a finite-dimensional space, parametrised by an
infinite-dimensional space of directions, has an identically vanishing member off any given
line. -/
theorem exists_direction_pairing_eq_zero {W : Type*} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (hV : ¬ FiniteDimensional k V)
    (B : V →ₗ[k] W →ₗ[k] W →ₗ[k] k) (d : V) :
    ∃ ψ : V, ψ ∉ Submodule.span k {d} ∧ ∀ x y : W, B ψ x y = 0 := by
  obtain ⟨ψ, hψ, hnot⟩ := exists_mem_ker_not_mem_span (M := W →ₗ[k] W →ₗ[k] k) hV B d
  exact ⟨ψ, hnot, fun x y => by simp [hψ]⟩

open Polynomial in
/-- Genericity only transports a known direction: if `A` is non-degenerate, then on the line
`A + t • B` only finitely many members are degenerate. -/
theorem finite_degenerate_of_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n k) (hA : A.det ≠ 0) : {t : k | (A + t • B).det = 0}.Finite := by
  set P : Matrix n n k[X] := A.map C + (X : k[X]) • B.map C with hPdef
  have heval : ∀ t : k, (P.det).eval t = (A + t • B).det := by
    intro t
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [hPdef, RingHom.mapMatrix_apply, mul_comm]
  have hne : P.det ≠ 0 := by
    intro h0
    apply hA
    have h := heval 0
    rw [h0] at h
    simpa using h.symm
  refine (Polynomial.finite_setOfPred_isRoot hne).subset ?_
  intro t ht
  simp only [Set.mem_ofPred_eq] at ht ⊢
  rw [Polynomial.IsRoot, heval]
  exact ht

end BsdB.DirectionFreedom
