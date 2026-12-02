import Mathlib

/-!
# Alternating forms and the parity of a dimension (X-29)

Campaign X-29 (`bsd-research/review/S-57-tickets.md` §3, project files) asks which conjectures
give the rank parity `rank E(ℚ) ≡ ord_{s=1} L(E,s) (mod 2)`. With the `p`-parity theorem of
Dokchitser–Dokchitser, the rank parity is equivalent to the evenness of
`δ_p = dim V_p Ш(E/ℚ)[p^∞]` (the corank of the divisible part of Ш). Principle 18 of
`walls-map.md` leaves one retry condition: a non-degenerate alternating `ℤ_p`-valued form on
`T_p Ш_div`. This file proves the linear algebra behind that condition, with no arithmetic input.

* `even_finrank_of_skew_nondegenerate`: a finite-dimensional space over a field of
  characteristic `≠ 2` that carries a non-degenerate skew form has even dimension.
* `exists_skew_nondegenerate_of_even`: conversely, every even-dimensional space carries one.
  So the bare *existence* of such a form on `V_p Ш` is equivalent to `δ_p` being even: a form
  can only help if it comes from a construction, not as an existence statement.
* No-go for forms built from a symmetric form and a semisimple operator:
  `skewOf h γ = h(·, (γ - γ⁻¹)·)` is skew for an isometry `γ` of a symmetric `h`
  (`skewOf_isSkew`) but vanishes against every `γ`-fixed vector (`skewOf_eq_zero_of_fixed`), so
  its restriction to a non-zero fixed subspace is degenerate
  (`not_nondegenerate_restrict_skewOf`). For a polynomial `P` with `P(1) = 0`, the form
  `h(·, P(γ)·)` vanishes against the eigenspace of `γ` for `1`
  (`polyForm_eq_zero_of_mem_eigenspace`), hence against the generalised eigenspace when `γ` is
  semisimple (`polyForm_eq_zero_of_mem_maxGenEigenspace`). In the arithmetic reading `γ` is a
  topological generator of `Gal(ℚ_∞/ℚ)` acting on the Iwasawa Selmer module and `Sel(E/ℚ)`
  (which contains `V_p Ш`) lies in its fixed part, so these forms are zero on `V_p Ш`.

No extra axioms.
-/

open Module

namespace BsdB.AltFormParity

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A bilinear form is **skew** if `B x y = - B y x` for all `x, y` (in characteristic `≠ 2`
this is the same as alternating). -/
def IsSkew (B : LinearMap.BilinForm K V) : Prop := ∀ x y, B x y = -B y x

/-! ### Non-degenerate skew forms live in even dimension -/

/-- **A non-degenerate skew form forces even dimension** (characteristic `≠ 2`): the Gram
matrix `M` satisfies `Mᵀ = -M`, so `det M = (-1)^n det M`, and `det M ≠ 0`. -/
theorem even_finrank_of_skew_nondegenerate [FiniteDimensional K V] (h2 : (2 : K) ≠ 0)
    {B : LinearMap.BilinForm K V} (hB : IsSkew B) (hnd : B.Nondegenerate) :
    Even (finrank K V) := by
  classical
  set b := Module.finBasis K V
  set M := LinearMap.BilinForm.toMatrix b B with hM
  have hdet : M.det ≠ 0 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1 hnd
  have hT : M.transpose = -M := by
    ext i j
    rw [Matrix.transpose_apply, Matrix.neg_apply, hM, LinearMap.BilinForm.toMatrix_apply,
      LinearMap.BilinForm.toMatrix_apply]
    exact hB _ _
  have h := congrArg Matrix.det hT
  rw [Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin] at h
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  rw [hodd.neg_one_pow] at h
  apply hdet
  have h2M : (2 : K) * M.det = 0 := by linear_combination h
  exact (mul_eq_zero.1 h2M).resolve_left h2

/-! ### Every even-dimensional space carries one -/

/-- The standard symplectic matrix `[[0, 1], [-1, 0]]` on `Fin m ⊕ Fin m`. -/
def J (K : Type*) [Field K] (m : ℕ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K :=
  Matrix.fromBlocks 0 1 (-1) 0

theorem J_transpose (m : ℕ) : (J K m).transpose = -J K m := by
  rw [J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
  simp

theorem J_mul_J (m : ℕ) : J K m * J K m = -1 := by
  have h1 : (-1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) =
      Matrix.fromBlocks (-1) 0 0 (-1) := by
    rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_neg, neg_zero]
  rw [h1, J, Matrix.fromBlocks_multiply]
  simp

theorem det_J_ne_zero (m : ℕ) : (J K m).det ≠ 0 := by
  intro h
  have h' := congrArg Matrix.det (J_mul_J (K := K) m)
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_neg, Matrix.det_one, mul_one] at h'
  exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero) h'.symm

/-- **Every even-dimensional space carries a non-degenerate skew form** (the standard symplectic
form in a basis). -/
theorem exists_skew_nondegenerate_of_even [FiniteDimensional K V] (h : Even (finrank K V)) :
    ∃ B : LinearMap.BilinForm K V, IsSkew B ∧ B.Nondegenerate := by
  classical
  obtain ⟨m, hm⟩ := h
  let b : Basis (Fin m ⊕ Fin m) K V :=
    (Module.finBasisOfFinrankEq K V hm).reindex finSumFinEquiv.symm
  have e1 : ∀ i j, Matrix.toBilin b (J K m) (b i) (b j) = J K m i j := fun i j => by
    rw [← LinearMap.BilinForm.toMatrix_apply b, LinearMap.BilinForm.toMatrix_toBilin]
  have hflip : Matrix.toBilin b (J K m) =
      -(LinearMap.BilinForm.flipHom (Matrix.toBilin b (J K m))) := by
    refine LinearMap.BilinForm.ext_basis b fun i j => ?_
    simp only [LinearMap.neg_apply, LinearMap.BilinForm.flip_apply]
    rw [e1, e1]
    have hji := congrFun (congrFun (J_transpose (K := K) m) i) j
    rw [Matrix.transpose_apply, Matrix.neg_apply] at hji
    rw [hji, neg_neg]
  refine ⟨Matrix.toBilin b (J K m), fun x y => ?_, ?_⟩
  · have hxy := congrArg (fun F : LinearMap.BilinForm K V => F x y) hflip
    simp only [LinearMap.neg_apply, LinearMap.BilinForm.flip_apply] at hxy
    exact hxy
  · rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b,
      LinearMap.BilinForm.toMatrix_toBilin]
    exact det_J_ne_zero m

/-- **Existence of a non-degenerate skew form is exactly even dimension** (characteristic
`≠ 2`). -/
theorem exists_skew_nondegenerate_iff_even [FiniteDimensional K V] (h2 : (2 : K) ≠ 0) :
    (∃ B : LinearMap.BilinForm K V, IsSkew B ∧ B.Nondegenerate) ↔ Even (finrank K V) :=
  ⟨fun ⟨_, hB, hnd⟩ => even_finrank_of_skew_nondegenerate h2 hB hnd,
    exists_skew_nondegenerate_of_even⟩

/-! ### No-go: forms built from a symmetric form and an operator vanish on fixed vectors -/

section Isometry

variable (h : LinearMap.BilinForm K V) (γ : V ≃ₗ[K] V)

/-- The form `⟨x, (γ - γ⁻¹) y⟩_h`. -/
def skewOf : LinearMap.BilinForm K V :=
  h.compl₂ (γ.toLinearMap - γ.symm.toLinearMap)

theorem skewOf_apply (x y : V) : skewOf h γ x y = h x (γ y) - h x (γ.symm y) := by
  simp [skewOf, LinearMap.compl₂_apply, map_sub]

/-- For an isometry `γ` of a symmetric form `h`, `⟨x, (γ - γ⁻¹) y⟩_h` is skew. -/
theorem skewOf_isSkew (hsymm : ∀ x y, h x y = h y x)
    (hiso : ∀ x y, h (γ x) (γ y) = h x y) : IsSkew (skewOf h γ) := by
  intro x y
  have e1 : h x (γ y) = h y (γ.symm x) := by
    have hh := hiso (γ.symm x) y
    rw [γ.apply_symm_apply] at hh
    rw [hh, hsymm]
  have e2 : h x (γ.symm y) = h y (γ x) := by
    have hh := hiso x (γ.symm y)
    rw [γ.apply_symm_apply] at hh
    rw [← hh, hsymm]
  rw [skewOf_apply, skewOf_apply, e1, e2]
  ring

/-- `⟨x, (γ - γ⁻¹) y⟩_h = 0` whenever `γ y = y` (no hypothesis on `h`). -/
theorem skewOf_eq_zero_of_fixed {y : V} (hy : γ y = y) (x : V) : skewOf h γ x y = 0 := by
  have hy' : γ.symm y = y := (LinearEquiv.symm_apply_eq γ).2 hy.symm
  rw [skewOf_apply, hy, hy', sub_self]

/-- **No-go**: on a non-zero subspace of `γ`-fixed vectors the restriction of
`⟨x, (γ - γ⁻¹) y⟩_h` is degenerate (it is zero). -/
theorem not_nondegenerate_restrict_skewOf (U : Submodule K V) (hU : U ≠ ⊥)
    (hfix : ∀ y ∈ U, γ y = y) : ¬ ((skewOf h γ).restrict U).Nondegenerate := by
  intro hnd
  obtain ⟨y, hyU, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  have h0 := hnd.1 ⟨y, hyU⟩ fun z => skewOf_eq_zero_of_fixed h γ (hfix z.1 z.2) y
  exact hy0 (congrArg Subtype.val h0)

end Isometry

section Polynomial

variable (h : LinearMap.BilinForm K V) (f : Module.End K V)

/-- For a polynomial `P` with `P(1) = 0`, the form `h(x, P(f) y)` vanishes for `y` in the
eigenspace of `f` for `1`. -/
theorem polyForm_eq_zero_of_mem_eigenspace (P : Polynomial K) (hP : P.eval 1 = 0) {y : V}
    (hy : y ∈ f.eigenspace 1) (x : V) : h x (Polynomial.aeval f P y) = 0 := by
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul (Module.End.mem_eigenspace_iff.1 hy), hP,
    zero_smul, map_zero]

/-- **No-go for semisimple operators**: if `f` is semisimple, the form `h(x, P(f) y)` with
`P(1) = 0` vanishes for `y` in the *generalised* eigenspace of `f` for `1`. -/
theorem polyForm_eq_zero_of_mem_maxGenEigenspace (hf : f.IsSemisimple) (P : Polynomial K)
    (hP : P.eval 1 = 0) {y : V} (hy : y ∈ f.maxGenEigenspace 1) (x : V) :
    h x (Polynomial.aeval f P y) = 0 := by
  rw [hf.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace 1] at hy
  exact polyForm_eq_zero_of_mem_eigenspace h f P hP hy x

end Polynomial

end BsdB.AltFormParity
