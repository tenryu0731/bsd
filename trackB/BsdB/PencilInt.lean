import BsdB.Pencil
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Module.Projective

/-!
# The integral pencil: the leading coefficient is an index (B86)

For a free finitely generated `ℤ`-module `M` and endomorphisms `A₀, A₁`, let `K = ker A₀` with
`m = rank K`. If the Bockstein `K → coker A₀` is injective, the coefficient `c_m` of `X ^ m` in
`det (A₀ + X A₁)` satisfies `|c_m| = [M : A₀M + A₁K]` (`natAbs_coeff_det_pencilZ`).

The index splits further, by elementary group theory, as `#coker(β̄) · #tors(coker A₀)`. Here
`β̄ : K → coker A₀ / tors` is the Bockstein modulo torsion (methods log B85; not formalized here).
This is the linear-algebra skeleton of the "Reg · #Ш" part of the leading-term formula. In the
function-field analogy (from memory), `K` is the Mordell–Weil lattice, `β̄` is the height
pairing, and the torsion of `coker A₀` is Ш.
-/

open Polynomial Module

namespace BsdB.PencilInt

variable {M : Type*} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]

/-- `|det f| = [M : f M]` for an injective endomorphism of a free finite `ℤ`-module. -/
theorem natAbs_det_eq_card (f : M →ₗ[ℤ] M) (hf : Function.Injective f) :
    (LinearMap.det f).natAbs = Nat.card (M ⧸ LinearMap.range f) := by
  rw [← Submodule.natAbs_det_equiv (LinearMap.range f) (LinearEquiv.ofInjective f hf)]
  congr 2

/-- Over `ℤ`, the kernel of an endomorphism of a free finite module has a complement. -/
theorem exists_isCompl_ker (A : M →ₗ[ℤ] M) : ∃ W : Submodule ℤ M, IsCompl (LinearMap.ker A) W := by
  have : Module.Free ℤ (M ⧸ LinearMap.ker A) :=
    Module.Free.of_equiv (A.quotKerEquivRange).symm
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (LinearMap.ker A).mkQ LinearMap.id
    (Submodule.mkQ_surjective _)
  let f : M →ₗ[ℤ] LinearMap.ker A :=
    LinearMap.codRestrict (LinearMap.ker A) (LinearMap.id - s ∘ₗ (LinearMap.ker A).mkQ) (by
      intro x
      have h := congrArg (fun g => g ((LinearMap.ker A).mkQ x)) hs
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply] at h
      rw [← Submodule.Quotient.mk_eq_zero (LinearMap.ker A)]
      simp [h])
  refine ⟨LinearMap.ker f, LinearMap.isCompl_of_proj fun x => ?_⟩
  apply Subtype.ext
  simp [f, (Submodule.Quotient.mk_eq_zero _).2 x.2]

/-- The integral pencil `A₀ + X A₁` in one basis `b`. -/
noncomputable def pencilZ {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ M)
    (A₀ A₁ : M →ₗ[ℤ] M) : Matrix ι ι ℤ[X] :=
  (LinearMap.toMatrix b b A₀).map C + (X : ℤ[X]) • (LinearMap.toMatrix b b A₁).map C

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- The determinant of the pencil does not depend on the basis. -/
theorem det_pencilZ_change {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : Basis ι ℤ M)
    (A₀ A₁ : M →ₗ[ℤ] M) : (pencilZ b A₀ A₁).det = (pencilZ a A₀ A₁).det := by
  have key : ∀ A : M →ₗ[ℤ] M, LinearMap.toMatrix b b A =
      LinearMap.toMatrix a b LinearMap.id * LinearMap.toMatrix a a A *
        LinearMap.toMatrix b a LinearMap.id := by
    intro A
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, LinearMap.id_comp,
      LinearMap.comp_id]
  have hP : pencilZ b A₀ A₁ = (LinearMap.toMatrix a b LinearMap.id).map C * pencilZ a A₀ A₁ *
      (LinearMap.toMatrix b a LinearMap.id).map C := by
    simp only [pencilZ, key, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← RingHom.mapMatrix_apply, map_mul]
  have h1 : (LinearMap.toMatrix a b LinearMap.id).det * (LinearMap.toMatrix b a LinearMap.id).det
      = 1 := by
    rw [← Matrix.det_mul, ← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id,
      Matrix.det_one]
  rw [hP, Matrix.det_mul, Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, ← RingHom.map_det, mul_comm, ← mul_assoc, ← map_mul, mul_comm (Matrix.det _) (Matrix.det _), h1, map_one, one_mul]

/-- A basis adapted to `ker A₀ ⊕ W`, reindexed by `ι`. -/
theorem exists_adapted {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ M)
    (A₀ : M →ₗ[ℤ] M) {W : Submodule ℤ M} (hW : IsCompl (LinearMap.ker A₀) W) :
    ∃ (a : Basis ι ℤ M) (S : Finset ι), S.card = finrank ℤ (LinearMap.ker A₀) ∧
      (∀ j ∈ S, a j ∈ LinearMap.ker A₀) ∧ (∀ j ∉ S, a j ∈ W) := by
  classical
  let bk := Module.finBasis ℤ (LinearMap.ker A₀)
  let bw := Module.finBasis ℤ W
  let a₀ : Basis (Fin (finrank ℤ (LinearMap.ker A₀)) ⊕ Fin (finrank ℤ W)) ℤ M :=
    (bk.prod bw).map (Submodule.prodEquivOfIsCompl _ _ hW)
  have hcard : Fintype.card (Fin (finrank ℤ (LinearMap.ker A₀)) ⊕ Fin (finrank ℤ W)) =
      Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis a₀, ← Module.finrank_eq_card_basis b]
  let e := Fintype.equivOfCardEq hcard
  have ha₀ : ∀ x, a₀ x = ((bk.prod bw x).1 : M) + ((bk.prod bw x).2 : M) := fun x => by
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

/-- **The leading coefficient is an index.** If `A₁ k ∈ A₀ M` forces `k = 0` for `k ∈ ker A₀`,
then the coefficient of `X ^ rank (ker A₀)` in `det (A₀ + X A₁)` has absolute value
`[M : A₀ M + A₁ (ker A₀)]`. -/
theorem natAbs_coeff_det_pencilZ {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ M)
    (A₀ A₁ : M →ₗ[ℤ] M)
    (hinj : ∀ k ∈ LinearMap.ker A₀, A₁ k ∈ LinearMap.range A₀ → k = 0) :
    ((pencilZ b A₀ A₁).det.coeff (finrank ℤ (LinearMap.ker A₀))).natAbs =
      Nat.card (M ⧸ (LinearMap.range A₀ ⊔ (LinearMap.ker A₀).map A₁)) := by
  classical
  obtain ⟨W, hW⟩ := exists_isCompl_ker A₀
  obtain ⟨a, S, hSc, hS, hSW⟩ := exists_adapted b A₀ hW
  let pK := (LinearMap.ker A₀).projection W hW
  let pW := W.projection (LinearMap.ker A₀) hW.symm
  let Nt : M →ₗ[ℤ] M := A₀ ∘ₗ pW + A₁ ∘ₗ pK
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
  have hNinj : Function.Injective Nt := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    have h0 : A₀ (pW x) + A₁ (pK x) = 0 := hx
    have hk : pK x = 0 := hinj _ (Submodule.projection_apply_mem hW x)
      ⟨-(pW x), by rw [map_neg, neg_eq_iff_add_eq_zero]; exact h0⟩
    have hw : pW x ∈ LinearMap.ker A₀ := by
      rw [LinearMap.mem_ker]; rw [hk, map_zero, add_zero] at h0; exact h0
    have hw0 : pW x = 0 := by
      have hmem := Submodule.projection_apply_mem hW.symm x
      exact (Submodule.disjoint_def.1 hW.disjoint) _ hw hmem
    have hy := Submodule.projection_add_projection_eq_self hW x
    rw [← hy]
    change pK x + pW x ∈ ⊥
    rw [hk, hw0, add_zero]; exact Submodule.zero_mem _
  let N : Matrix ι ι ℤ[X] := fun i j =>
    if j ∈ S then C (LinearMap.toMatrix a a A₁ i j) else pencilZ a A₀ A₁ i j
  have hfac : (pencilZ a A₀ A₁).det = N.det * X ^ S.card := by
    refine BsdB.Pencil.det_eq_mul_X_pow _ N S fun i j => ?_
    by_cases hj : j ∈ S
    · simp only [N, hj, ite_true, pencilZ, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
        smul_eq_mul, LinearMap.toMatrix_apply, LinearMap.mem_ker.1 (hS j hj), map_zero,
        Finsupp.coe_zero, Pi.zero_apply, zero_add, mul_comm]
    · simp [N, hj]
  have hN0 : N.map (Polynomial.eval 0) = LinearMap.toMatrix a a Nt := by
    ext i j
    change Polynomial.eval 0 (N i j) = _
    by_cases hj : j ∈ S
    · simp [N, hj, LinearMap.toMatrix_apply, hNk _ (hS j hj)]
    · simp [N, hj, pencilZ, LinearMap.toMatrix_apply, hNw _ (hSW j hj)]
  have hcoeff : (pencilZ b A₀ A₁).det.coeff (finrank ℤ (LinearMap.ker A₀)) = LinearMap.det Nt := by
    rw [det_pencilZ_change a b, hfac, hSc]
    have := Polynomial.coeff_mul_X_pow N.det (finrank ℤ (LinearMap.ker A₀)) 0
    rw [zero_add] at this
    rw [this, coeff_zero_eq_eval_zero, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    change (N.map (Polynomial.eval 0)).det = _
    rw [hN0, LinearMap.det_toMatrix]
  rw [hcoeff, natAbs_det_eq_card Nt hNinj, hrange]

end BsdB.PencilInt
