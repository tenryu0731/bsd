import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Pencils `A₀ + X A₁`: the order of `det` is at least `dim ker A₀` (B84)

The leading-term structure in the Bloch–Kato, Burns–Flach and Flach–Morin formulation, and in the
function-field arguments of Schneider and Kato–Trihan, comes down to linear algebra on a pencil
`A(X) = A₀ + X A₁`. Here `ker A₀` plays the role of the points, and the map
`ker A₀ → coker A₀` induced by `A₁` (the Bockstein) plays the role of the height pairing.
The order of vanishing of `det A(X)` at `0` is at least `dim ker A₀`.

* `det_eq_mul_X_pow`: factoring `X` out of a set of columns.
* `X_pow_dvd_det_pencil`: in any basis, `X ^ finrank (ker A₀)` divides `det A(X)`.

This is the non-vacuous form of `rank ≤ ord`: both sides are read off from `A₀` and `A₁`
(compare `TateSkeleton`, whose spectral hypothesis was vacuous).
-/

open Polynomial Module

namespace BsdB.Pencil

/-- Factoring `X` out of the columns indexed by `S`. -/
theorem det_eq_mul_X_pow {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (M N : Matrix ι ι R[X]) (S : Finset ι)
    (h : ∀ i j, M i j = N i j * (if j ∈ S then X else 1)) :
    M.det = N.det * X ^ S.card := by
  have hM : M = N * Matrix.diagonal (fun j => if j ∈ S then (X : R[X]) else 1) := by
    ext i j
    rw [Matrix.mul_diagonal, h]
  rw [hM, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const]

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The polynomial matrix of `A₀ + X A₁`, with domain basis `b` and codomain basis `c`. -/
noncomputable def pencil {ι : Type*} [Fintype ι] [DecidableEq ι] (b c : Basis ι K V)
    (A₀ A₁ : V →ₗ[K] V) : Matrix ι ι K[X] :=
  (LinearMap.toMatrix b c A₀).map C + (X : K[X]) • (LinearMap.toMatrix b c A₁).map C

omit [FiniteDimensional K V] in
/-- If the first block of a basis lies in `ker A₀`, then `X ^ (size of block)` divides the
determinant of the pencil. -/
theorem X_pow_dvd_det_pencil_of_mem_ker {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b c : Basis ι K V) (A₀ A₁ : V →ₗ[K] V) (S : Finset ι) (hS : ∀ j ∈ S, A₀ (b j) = 0) :
    X ^ S.card ∣ (pencil b c A₀ A₁).det := by
  classical
  let N : Matrix ι ι K[X] := fun i j =>
    if j ∈ S then C (LinearMap.toMatrix b c A₁ i j) else pencil b c A₀ A₁ i j
  refine ⟨N.det, ?_⟩
  rw [det_eq_mul_X_pow (pencil b c A₀ A₁) N S, mul_comm]
  intro i j
  by_cases hj : j ∈ S
  · simp only [N, hj, ite_true, pencil, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
      smul_eq_mul, LinearMap.toMatrix_apply, hS j hj, map_zero, Finsupp.coe_zero, Pi.zero_apply,
      zero_add, mul_comm]
  · simp [N, hj]

omit [FiniteDimensional K V] in
/-- Changing the domain basis multiplies the determinant by a nonzero constant. -/
theorem det_pencil_change {ι : Type*} [Fintype ι] [DecidableEq ι] (a b c : Basis ι K V)
    (A₀ A₁ : V →ₗ[K] V) :
    (pencil a c A₀ A₁).det =
      (pencil b c A₀ A₁).det * C (LinearMap.toMatrix a b LinearMap.id).det := by
  have key : ∀ A : V →ₗ[K] V,
      LinearMap.toMatrix a c A = LinearMap.toMatrix b c A * LinearMap.toMatrix a b LinearMap.id := by
    intro A
    rw [← LinearMap.toMatrix_comp, LinearMap.comp_id]
  have hP : pencil a c A₀ A₁ =
      pencil b c A₀ A₁ * (LinearMap.toMatrix a b LinearMap.id).map C := by
    simp only [pencil, key, Matrix.add_mul, Matrix.smul_mul, ← RingHom.mapMatrix_apply,
      map_mul]
  rw [hP, Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det]

/-- A basis adapted to `ker A₀ ⊕ W`, reindexed by `ι`, with the kernel block `S`. -/
theorem exists_adapted {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι K V)
    (A₀ : V →ₗ[K] V) {W : Submodule K V} (hW : IsCompl (LinearMap.ker A₀) W) :
    ∃ (a : Basis ι K V) (S : Finset ι), S.card = finrank K (LinearMap.ker A₀) ∧
      (∀ j ∈ S, a j ∈ LinearMap.ker A₀) ∧ (∀ j ∉ S, a j ∈ W) := by
  classical
  let bk := Module.finBasis K (LinearMap.ker A₀)
  let bw := Module.finBasis K W
  let a₀ : Basis (Fin (finrank K (LinearMap.ker A₀)) ⊕ Fin (finrank K W)) K V :=
    (bk.prod bw).map (Submodule.prodEquivOfIsCompl _ _ hW)
  have hcard : Fintype.card (Fin (finrank K (LinearMap.ker A₀)) ⊕ Fin (finrank K W)) =
      Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis a₀, ← Module.finrank_eq_card_basis b]
  let e := Fintype.equivOfCardEq hcard
  have ha₀ : ∀ x, a₀ x = ((bk.prod bw x).1 : V) + ((bk.prod bw x).2 : V) := fun x => by
    simp only [a₀, Basis.map_apply, Submodule.coe_prodEquivOfIsCompl']
  refine ⟨a₀.reindex e, Finset.univ.map ⟨fun k => e (Sum.inl k), fun _ _ h => by simpa using h⟩,
    by simp, ?_, ?_⟩
  · intro j hj
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hj
    change a₀.reindex e (e (Sum.inl k)) ∈ _
    rw [Basis.reindex_apply, Equiv.symm_apply_apply, ha₀, Basis.prod_apply_inl_fst,
      Basis.prod_apply_inl_snd, ZeroMemClass.coe_zero, add_zero]
    exact (bk k).2
  · intro j hj
    rw [Basis.reindex_apply, ha₀]
    rcases h : e.symm j with k | w
    · exact absurd (Finset.mem_map.2 ⟨k, Finset.mem_univ _, by
        change e (Sum.inl k) = j; rw [← h, Equiv.apply_symm_apply]⟩) hj
    · rw [Basis.prod_apply_inr_fst, Basis.prod_apply_inr_snd, ZeroMemClass.coe_zero, zero_add]
      exact (bw w).2

omit [FiniteDimensional K V] in
theorem isUnit_det_change {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : Basis ι K V) :
    IsUnit (C (LinearMap.toMatrix a b LinearMap.id).det : K[X]) :=
  IsUnit.map C (Matrix.isUnit_det_of_left_inverse (A := LinearMap.toMatrix a b LinearMap.id)
    (B := LinearMap.toMatrix b a LinearMap.id) (by
      rw [← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id]))

/-- **`rank ≤ ord` for pencils.** In any bases, `X ^ finrank (ker A₀)` divides `det (A₀ + X A₁)`. -/
theorem X_pow_dvd_det_pencil {ι : Type*} [Fintype ι] [DecidableEq ι] (b c : Basis ι K V)
    (A₀ A₁ : V →ₗ[K] V) :
    X ^ finrank K (LinearMap.ker A₀) ∣ (pencil b c A₀ A₁).det := by
  obtain ⟨W, hW⟩ := (LinearMap.ker A₀).exists_isCompl
  obtain ⟨a, S, hSc, hS, -⟩ := exists_adapted b A₀ hW
  have h1 := X_pow_dvd_det_pencil_of_mem_ker a c A₀ A₁ S hS
  rw [hSc, det_pencil_change a b c] at h1
  exact ((isUnit_det_change a b).dvd_mul_right).1 h1

/-- The Bockstein map `ker A₀ → coker A₀` induced by `A₁` (the analogue of the height pairing). -/
noncomputable def bockstein (A₀ A₁ : V →ₗ[K] V) : LinearMap.ker A₀ →ₗ[K] V ⧸ LinearMap.range A₀ :=
  (LinearMap.range A₀).mkQ ∘ₗ A₁ ∘ₗ (LinearMap.ker A₀).subtype

omit [FiniteDimensional K V] in
theorem bockstein_surjective_iff (A₀ A₁ : V →ₗ[K] V) :
    Function.Surjective (bockstein A₀ A₁) ↔
      LinearMap.range A₀ ⊔ (LinearMap.ker A₀).map A₁ = ⊤ := by
  constructor
  · intro h
    refine eq_top_iff.2 fun v _ => ?_
    obtain ⟨k, hk⟩ := h (Submodule.Quotient.mk v)
    have : v - A₁ k ∈ LinearMap.range A₀ := by
      rw [← Submodule.Quotient.eq]
      exact hk.symm
    have hv : v = (v - A₁ k) + A₁ k := by abel
    rw [hv]
    exact Submodule.add_mem_sup this ⟨k, k.2, rfl⟩
  · intro h q
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨r, hr, w, ⟨k, hk, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (h ▸ Submodule.mem_top : v ∈ _)
    refine ⟨⟨k, hk⟩, ?_⟩
    simp only [bockstein, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq]
    simpa using neg_mem hr

theorem bockstein_bijective_iff (A₀ A₁ : V →ₗ[K] V) :
    Function.Bijective (bockstein A₀ A₁) ↔
      LinearMap.range A₀ ⊔ (LinearMap.ker A₀).map A₁ = ⊤ := by
  have hdim : finrank K (LinearMap.ker A₀) = finrank K (V ⧸ LinearMap.range A₀) := by
    have h1 := (LinearMap.range A₀).finrank_quotient_add_finrank
    have h2 := LinearMap.finrank_range_add_finrank_ker A₀
    omega
  rw [← bockstein_surjective_iff]
  exact ⟨fun h => h.2, fun h =>
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 h, h⟩⟩

/-- **Equality case.** `ord_{X=0} det (A₀ + X A₁) = dim ker A₀` exactly when the Bockstein
`ker A₀ → coker A₀` is an isomorphism (the analogue of "the height pairing is
non-degenerate"). -/
theorem X_pow_succ_dvd_det_pencil_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b c : Basis ι K V) (A₀ A₁ : V →ₗ[K] V) :
    X ^ (finrank K (LinearMap.ker A₀) + 1) ∣ (pencil b c A₀ A₁).det ↔
      ¬ Function.Bijective (bockstein A₀ A₁) := by
  classical
  obtain ⟨W, hW⟩ := (LinearMap.ker A₀).exists_isCompl
  obtain ⟨a, S, hSc, hS, hSW⟩ := exists_adapted b A₀ hW
  -- the map `Ñ = A₀ ∘ pW + A₁ ∘ pK`
  let pK := (LinearMap.ker A₀).projection W hW
  let pW := W.projection (LinearMap.ker A₀) hW.symm
  let Nt : V →ₗ[K] V := A₀ ∘ₗ pW + A₁ ∘ₗ pK
  have hNk : ∀ x ∈ LinearMap.ker A₀, Nt x = A₁ x := fun x hx => by
    simp [Nt, pK, pW, Submodule.projection_apply_of_mem_left hW hx,
      Submodule.projection_apply_of_mem_right hW.symm hx]
  have hNw : ∀ x ∈ W, Nt x = A₀ x := fun x hx => by
    simp [Nt, pK, pW, Submodule.projection_apply_of_mem_left hW.symm hx,
      Submodule.projection_apply_of_mem_right hW hx]
  have hrange : LinearMap.range Nt = LinearMap.range A₀ ⊔ (LinearMap.ker A₀).map A₁ := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨pK x, Submodule.projection_apply_mem hW x, rfl⟩
    · refine sup_le ?_ ?_
      · rintro _ ⟨y, rfl⟩
        refine ⟨pW y, ?_⟩
        rw [hNw _ (Submodule.projection_apply_mem hW.symm y)]
        have hy := Submodule.projection_add_projection_eq_self hW y
        conv_rhs => rw [← hy]
        rw [map_add, LinearMap.mem_ker.1 (Submodule.projection_apply_mem hW y), zero_add]
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨x, hNk x hx⟩
  -- factor `X` out of the kernel columns
  let N : Matrix ι ι K[X] := fun i j =>
    if j ∈ S then C (LinearMap.toMatrix a c A₁ i j) else pencil a c A₀ A₁ i j
  have hfac : (pencil a c A₀ A₁).det = N.det * X ^ S.card := by
    refine det_eq_mul_X_pow _ N S fun i j => ?_
    by_cases hj : j ∈ S
    · simp only [N, hj, ite_true, pencil, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
        smul_eq_mul, LinearMap.toMatrix_apply, LinearMap.mem_ker.1 (hS j hj), map_zero,
        Finsupp.coe_zero, Pi.zero_apply, zero_add, mul_comm]
    · simp [N, hj]
  have hN0 : N.map (Polynomial.eval 0) = LinearMap.toMatrix a c Nt := by
    ext i j
    change Polynomial.eval 0 (N i j) = _
    by_cases hj : j ∈ S
    · simp [N, hj, LinearMap.toMatrix_apply, hNk _ (hS j hj)]
    · simp [N, hj, pencil, LinearMap.toMatrix_apply, hNw _ (hSW j hj)]
  have hevl : (N.det).eval 0 = LinearMap.det Nt * (LinearMap.toMatrix a c LinearMap.id).det := by
    have : (N.det).eval 0 = (N.map (Polynomial.eval 0)).det := by
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det]; rfl
    rw [this, hN0, ← LinearMap.det_toMatrix c, ← Matrix.det_mul, ← LinearMap.toMatrix_comp,
      LinearMap.comp_id]
  have hu : (LinearMap.toMatrix a c LinearMap.id).det ≠ 0 :=
    (Matrix.isUnit_det_of_left_inverse (A := LinearMap.toMatrix a c LinearMap.id)
      (B := LinearMap.toMatrix c a LinearMap.id) (by
        rw [← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id])).ne_zero
  have hdet : (pencil b c A₀ A₁).det = N.det * X ^ S.card * C (LinearMap.toMatrix a b LinearMap.id).det⁻¹ := by
    have h := det_pencil_change a b c A₀ A₁
    rw [hfac] at h
    have hab := (isUnit_det_change a b)
    have hne : (LinearMap.toMatrix a b LinearMap.id).det ≠ 0 := by
      intro h0; rw [h0, C_0] at hab; exact not_isUnit_zero hab
    rw [h, mul_assoc, ← C_mul, mul_inv_cancel₀ hne, C_1, mul_one]
  have hcinv : IsUnit (C (LinearMap.toMatrix a b LinearMap.id).det⁻¹ : K[X]) := by
    refine IsUnit.map C (Ne.isUnit (inv_ne_zero ?_))
    intro h0; have hab := isUnit_det_change a b; rw [h0, C_0] at hab; exact not_isUnit_zero hab
  rw [hdet, hcinv.dvd_mul_right, hSc, pow_succ, mul_comm N.det,
    mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero), X_dvd_iff, coeff_zero_eq_eval_zero, hevl,
    mul_eq_zero, or_iff_left hu, LinearMap.det_eq_zero_iff_ker_ne_bot, bockstein_bijective_iff,
    ← hrange, LinearMap.range_eq_top, ← LinearMap.injective_iff_surjective, Ne,
    LinearMap.ker_eq_bot]

/-- **Hodge-index type criterion.** If some pairing `δ : coker A₀ → (ker A₀)*` makes the
Bockstein anisotropic (`δ (β k) k ≠ 0` for `k ≠ 0`; e.g. definite, as the arithmetic
intersection form is by the Hodge index theorem of Faltings–Hriljac), then the Bockstein is
bijective. -/
theorem bockstein_bijective_of_anisotropic (A₀ A₁ : V →ₗ[K] V)
    (δ : (V ⧸ LinearMap.range A₀) →ₗ[K] Module.Dual K (LinearMap.ker A₀))
    (hδ : ∀ k : LinearMap.ker A₀, k ≠ 0 → δ (bockstein A₀ A₁ k) k ≠ 0) :
    Function.Bijective (bockstein A₀ A₁) := by
  have hdim : finrank K (LinearMap.ker A₀) = finrank K (V ⧸ LinearMap.range A₀) := by
    have h1 := (LinearMap.range A₀).finrank_quotient_add_finrank
    have h2 := LinearMap.finrank_range_add_finrank_ker A₀
    omega
  have hinj : Function.Injective (bockstein A₀ A₁) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro k hk
    by_contra h
    exact hδ k h (by rw [LinearMap.mem_ker.1 hk, map_zero, LinearMap.zero_apply])
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj⟩

/-- **`ord = dim ker` from anisotropy.** Under the hypothesis of
`bockstein_bijective_of_anisotropic`, the order of `det (A₀ + X A₁)` at `0` is exactly
`dim ker A₀`. -/
theorem not_X_pow_succ_dvd_of_anisotropic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b c : Basis ι K V) (A₀ A₁ : V →ₗ[K] V)
    (δ : (V ⧸ LinearMap.range A₀) →ₗ[K] Module.Dual K (LinearMap.ker A₀))
    (hδ : ∀ k : LinearMap.ker A₀, k ≠ 0 → δ (bockstein A₀ A₁ k) k ≠ 0) :
    ¬ X ^ (finrank K (LinearMap.ker A₀) + 1) ∣ (pencil b c A₀ A₁).det := by
  rw [X_pow_succ_dvd_det_pencil_iff, not_not]
  exact bockstein_bijective_of_anisotropic A₀ A₁ δ hδ

end BsdB.Pencil
