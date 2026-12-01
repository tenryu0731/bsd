import Mathlib

/-!
# X-04: comparing the two sides of BSD by bilinear forms fails for `ord ≥ 2`

Campaign X-04 breaks, one at a time, the meta-premises `Π2`–`Π12` that the principles 1–28 of
`walls-map.md` share (list in `review/X-03-premises.md`, results in `review/X-04-premises.md`,
log `X111`–`X116`). Premise `Π3` ("count with dimensions over a field") and `Π7` ("compare as
integers") are broken by comparing the two sides through a *bilinear form* instead of a number:
the point side carries the Néron–Tate form (positive definite on `E(ℚ) ⊗ ℝ`), and the `L` side
carries its own forms on the germ `B = ℝ{u}/(Λ)` (`u = s − 1`), e.g. the residue (Grothendieck
local duality) form `⟨a, b⟩ = Res_{u=0} a b / Λ du`. Every `B`-invariant form on a commutative
algebra is a *trace form* `⟨a, b⟩ = φ (a * b)` for a linear functional `φ`.

This file proves the abstract obstruction, without any assumption from the ledger:

* `finrank_add_finrank_le_of_isometry`: if a positive definite space `W` maps into `B`
  compatibly with a trace form, and `I` is a square-zero ideal of `B`, then
  `dim W + dim I ≤ dim B`.
* `no_isometry_truncated`: for the germ model `ℝ[X]/(X^n)` with `n ≥ 2`
  (`B ≅ ℝ[u]/(u^ord)` since `Λ = u^ord · unit`), no positive definite space of dimension `n`
  maps compatibly with any trace form. In BSD terms: a form-preserving comparison between
  `(E(ℚ) ⊗ ℝ, ĥ)` and the `L`-germ with `rank = ord` exists only for `ord ≤ 1`.

On paper (log `X112`) the square-zero ideal `(u^⌈n/2⌉)` has dimension `⌊n/2⌋`, giving the sharp
bound `rank ≤ ⌈ord/2⌉`; this is the same fact as the cyclic no-go (`B78`) and principle 1.
-/

namespace BsdExp.FormComparison

open Module

section General

variable {B : Type*} [CommRing B] [Algebra ℝ B]

/-- A trace form `φ (a * b)` vanishes on a square-zero ideal. -/
theorem trace_form_eq_zero_of_mem {I : Ideal B} (hI : I * I = ⊥) (φ : B →ₗ[ℝ] ℝ)
    {a b : B} (ha : a ∈ I) (hb : b ∈ I) : φ (a * b) = 0 := by
  have h : a * b ∈ I * I := Ideal.mul_mem_mul ha hb
  rw [hI, Ideal.mem_bot] at h
  rw [h, map_zero]

/-- **Form comparison bound.** Let `h` be positive definite on `W` (the Néron–Tate form on
`E(ℚ) ⊗ ℝ`) and `f : W → B` a linear map into a finite-dimensional commutative `ℝ`-algebra with
`φ (f x * f x) = h x` for a linear functional `φ` (any `B`-invariant form on `B`). Then for every
square-zero ideal `I` of `B`, `dim W + dim I ≤ dim B`. -/
theorem finrank_add_finrank_le_of_isometry
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] [FiniteDimensional ℝ B]
    (h : W → ℝ) (hpos : ∀ x, x ≠ 0 → 0 < h x)
    (φ : B →ₗ[ℝ] ℝ) (f : W →ₗ[ℝ] B) (hf : ∀ x, φ (f x * f x) = h x)
    (I : Ideal B) (hI : I * I = ⊥) :
    finrank ℝ W + finrank ℝ (I.restrictScalars ℝ) ≤ finrank ℝ B := by
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    by_contra hx0
    have h1 := hpos x hx0
    rw [← hf x, LinearMap.mem_ker.1 hx, mul_zero, map_zero] at h1
    exact lt_irrefl _ h1
  have hPJ : LinearMap.range f ⊓ I.restrictScalars ℝ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    rw [Submodule.mem_inf] at hy
    obtain ⟨hyP, hyJ⟩ := hy
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.1 hyP
    have hyI : f x ∈ I := hyJ
    have h0 : h x = 0 := by
      rw [← hf x]
      exact trace_form_eq_zero_of_mem hI φ hyI hyI
    by_contra hne
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hne (map_zero f)
    have h1 := hpos x hx0
    rw [h0] at h1
    exact lt_irrefl _ h1
  have hP : finrank ℝ (LinearMap.range f) = finrank ℝ W := LinearMap.finrank_range_of_inj hinj
  have key := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f)
    (I.restrictScalars ℝ)
  have hbot : finrank ℝ (⊥ : Submodule ℝ B) = 0 := by simp
  rw [hPJ, hbot, add_zero] at key
  have hle : finrank ℝ (↥(LinearMap.range f ⊔ I.restrictScalars ℝ)) ≤ finrank ℝ B :=
    Submodule.finrank_le _
  omega

/-- A nonzero ideal has positive real dimension. -/
theorem one_le_finrank_of_ne_bot [FiniteDimensional ℝ B] {I : Ideal B} (hne : I ≠ ⊥) :
    1 ≤ finrank ℝ (I.restrictScalars ℝ) := by
  obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have haJ : a ∈ I.restrictScalars ℝ := haI
  have hspan : (ℝ ∙ a) ≤ I.restrictScalars ℝ :=
    (Submodule.span_singleton_le_iff_mem a _).2 haJ
  have h1 : finrank ℝ (ℝ ∙ a) = 1 := finrank_span_singleton ha0
  have h2 := Submodule.finrank_mono hspan
  omega

/-- **No form comparison when `rank = ord` and the germ has a nonzero square-zero ideal.** -/
theorem no_isometry_of_sq_zero
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] [FiniteDimensional ℝ B]
    (hdim : finrank ℝ W = finrank ℝ B)
    (h : W → ℝ) (hpos : ∀ x, x ≠ 0 → 0 < h x)
    (φ : B →ₗ[ℝ] ℝ) (f : W →ₗ[ℝ] B) (hf : ∀ x, φ (f x * f x) = h x)
    (I : Ideal B) (hI : I * I = ⊥) (hne : I ≠ ⊥) : False := by
  have h1 := finrank_add_finrank_le_of_isometry h hpos φ f hf I hI
  have h2 := one_le_finrank_of_ne_bot hne
  omega

end General

section Germ

open Polynomial

/-- The truncated germ `ℝ[X]/(X^n)` (model of `ℝ{u}/(Λ)` with `ord = n`) has real dimension `n`. -/
theorem finrank_truncated (n : ℕ) :
    finrank ℝ (AdjoinRoot (X ^ n : ℝ[X])) = n := by
  rw [(AdjoinRoot.powerBasis' (monic_X_pow n)).finrank, AdjoinRoot.powerBasis'_dim,
    natDegree_X_pow]

instance finiteDimensional_truncated (n : ℕ) :
    FiniteDimensional ℝ (AdjoinRoot (X ^ n : ℝ[X])) :=
  (AdjoinRoot.powerBasis' (monic_X_pow n)).finite

/-- The ideal `(X^(n-1))` of `ℝ[X]/(X^n)`. -/
noncomputable def germIdeal (n : ℕ) : Ideal (AdjoinRoot (X ^ n : ℝ[X])) :=
  Ideal.span {AdjoinRoot.mk (X ^ n) (X ^ (n - 1))}

/-- For `n ≥ 2` the ideal `(X^(n-1))` of `ℝ[X]/(X^n)` is square-zero. -/
theorem germIdeal_mul_self (n : ℕ) (hn : 2 ≤ n) : germIdeal n * germIdeal n = ⊥ := by
  have hsq : (AdjoinRoot.mk (X ^ n) (X ^ (n - 1)) : AdjoinRoot (X ^ n : ℝ[X])) *
      AdjoinRoot.mk (X ^ n) (X ^ (n - 1)) = 0 := by
    rw [← map_mul, AdjoinRoot.mk_eq_zero, ← pow_add]
    exact pow_dvd_pow X (by omega)
  rw [germIdeal, Ideal.span_singleton_mul_span_singleton, hsq, Ideal.span_singleton_eq_bot]

/-- For `n ≥ 1` the ideal `(X^(n-1))` of `ℝ[X]/(X^n)` is nonzero. -/
theorem germIdeal_ne_bot (n : ℕ) (hn : 1 ≤ n) : germIdeal n ≠ ⊥ := by
  rw [germIdeal, Ne, Ideal.span_singleton_eq_bot, AdjoinRoot.mk_eq_zero]
  intro hdvd
  have hne : (X ^ (n - 1) : ℝ[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  have hdeg := natDegree_le_of_dvd hdvd hne
  rw [natDegree_X_pow, natDegree_X_pow] at hdeg
  omega

/-- **BSD form: no form-preserving comparison for `rank = ord ≥ 2`.** Let `W` be a real space of
dimension `n ≥ 2` with a positive definite quadratic function `h` (the Néron–Tate height on
`E(ℚ) ⊗ ℝ` with `rank = n`), and let the `L` side be the germ model `ℝ[X]/(X^n)` (`ord = n`).
Then no linear map `f` and no trace form `φ` (in particular not the residue form) satisfy
`φ (f x * f x) = h x`. -/
theorem no_isometry_truncated (n : ℕ) (hn : 2 ≤ n)
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] (hdim : finrank ℝ W = n)
    (h : W → ℝ) (hpos : ∀ x, x ≠ 0 → 0 < h x)
    (φ : AdjoinRoot (X ^ n : ℝ[X]) →ₗ[ℝ] ℝ) (f : W →ₗ[ℝ] AdjoinRoot (X ^ n : ℝ[X]))
    (hf : ∀ x, φ (f x * f x) = h x) : False := by
  exact no_isometry_of_sq_zero (by rw [hdim, finrank_truncated]) h hpos φ f hf (germIdeal n)
    (germIdeal_mul_self n hn) (germIdeal_ne_bot n (by omega))

end Germ

end BsdExp.FormComparison
