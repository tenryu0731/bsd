import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# `|G / 2G| = 2^rank · |G[2]|` for finitely generated abelian groups

This is the group-theoretic input turning a 2-descent computation into a rank computation.
-/

open Module DirectSum

namespace BSDTrackA

/-- For a finite abelian group, `[T : 2T] = |T[2]|`. -/
lemma index_two_eq_card_ker_of_finite (T : Type*) [AddCommGroup T] [Finite T] :
    (nsmulAddMonoidHom 2 : T →+ T).range.index = Nat.card (nsmulAddMonoidHom 2 : T →+ T).ker := by
  set f := (nsmulAddMonoidHom 2 : T →+ T)
  have h1 := f.ker.card_mul_index
  have h2 := f.range.card_mul_index
  rw [AddSubgroup.index_ker] at h1
  have hpos : 0 < Nat.card f.range := Nat.card_pos
  have : Nat.card f.range * f.range.index = Nat.card f.range * Nat.card f.ker := by
    rw [h2, ← h1, mul_comm]
  exact Nat.eq_of_mul_eq_mul_left hpos this

lemma range_two_prod (A B : Type*) [AddCommGroup A] [AddCommGroup B] :
    (nsmulAddMonoidHom 2 : A × B →+ A × B).range =
      (nsmulAddMonoidHom 2 : A →+ A).range.prod (nsmulAddMonoidHom 2 : B →+ B).range := by
  ext ⟨a, b⟩
  simp only [AddMonoidHom.mem_range, nsmulAddMonoidHom_apply, AddSubgroup.mem_prod,
    Prod.exists, Prod.smul_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨x, y, hx, hy⟩; exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩; exact ⟨x, y, hx, hy⟩

lemma card_ker_two_prod (A B : Type*) [AddCommGroup A] [AddCommGroup B] :
    Nat.card (nsmulAddMonoidHom 2 : A × B →+ A × B).ker =
      Nat.card (nsmulAddMonoidHom 2 : A →+ A).ker * Nat.card (nsmulAddMonoidHom 2 : B →+ B).ker := by
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun x => (⟨x.1.1, ?_⟩, ⟨x.1.2, ?_⟩)
      invFun := fun y => ⟨(y.1.1, y.2.1), ?_⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  · have := x.2; simp only [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] at this ⊢
    exact congrArg Prod.fst this
  · have := x.2; simp only [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] at this ⊢
    exact congrArg Prod.snd this
  · have h1 := y.1.2; have h2 := y.2.2
    simp only [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] at h1 h2 ⊢
    exact Prod.ext h1 h2

/-- Transport of the three quantities along an additive equivalence. -/
lemma index_two_congr {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) :
    (nsmulAddMonoidHom 2 : G →+ G).range.index = (nsmulAddMonoidHom 2 : H →+ H).range.index := by
  have : (nsmulAddMonoidHom 2 : G →+ G).range.map (e : G →+ H) =
      (nsmulAddMonoidHom 2 : H →+ H).range := by
    ext h
    simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range, nsmulAddMonoidHom_apply]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨e x, by simp⟩
    · rintro ⟨y, rfl⟩; exact ⟨2 • e.symm y, ⟨e.symm y, rfl⟩, by simp⟩
  rw [← this]
  exact (AddSubgroup.index_map_equiv _ e).symm

lemma card_ker_two_congr {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) :
    Nat.card (nsmulAddMonoidHom 2 : G →+ G).ker = Nat.card (nsmulAddMonoidHom 2 : H →+ H).ker := by
  refine Nat.card_congr
    { toFun := fun x => ⟨e x.1, ?_⟩
      invFun := fun y => ⟨e.symm y.1, ?_⟩
      left_inv := fun x => by simp
      right_inv := fun y => by simp }
  · have := x.2; simp only [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] at this ⊢
    rw [← map_nsmul, this, map_zero]
  · have := y.2; simp only [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] at this ⊢
    rw [← map_nsmul, this, map_zero]

lemma finrank_eq_zero_of_finite (T : Type*) [AddCommGroup T] [Finite T] : finrank ℤ T = 0 := by
  have : Module.Finite ℤ T := Module.Finite.of_finite
  rw [Module.finrank_eq_zero_iff_isTorsion]
  intro x
  refine ⟨⟨(Nat.card T : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast Nat.card_pos.ne')⟩, ?_⟩
  simp [natCast_zsmul]

lemma finrank_prod_finite (A T : Type*) [AddCommGroup A] [AddCommGroup T] [Module.Finite ℤ A]
    [Finite T] : finrank ℤ (A × T) = finrank ℤ A := by
  have : Module.Finite ℤ T := Module.Finite.of_finite
  set N := LinearMap.ker (LinearMap.fst ℤ A T)
  have h := N.finrank_quotient_add_finrank
  have hq : finrank ℤ ((A × T) ⧸ N) = finrank ℤ A :=
    (LinearMap.quotKerEquivOfSurjective _ LinearMap.fst_surjective).finrank_eq
  have hN : finrank ℤ N = 0 := by
    rw [Module.finrank_eq_zero_iff_isTorsion]
    intro x
    refine ⟨⟨(Nat.card T : ℤ), mem_nonZeroDivisors_of_ne_zero
      (by exact_mod_cast Nat.card_pos.ne')⟩, ?_⟩
    have hx := x.2
    simp only [N, LinearMap.mem_ker, LinearMap.fst_apply] at hx
    ext
    · simp [hx]
    · simp [natCast_zsmul]
  omega

/-- **`|G/2G| = 2^rank(G) · |G[2]|`** for a finitely generated abelian group `G`. -/
theorem index_two_eq (G : Type*) [AddCommGroup G] [hG : AddGroup.FG G] :
    (nsmulAddMonoidHom 2 : G →+ G).range.index =
      2 ^ finrank ℤ G * Nat.card (nsmulAddMonoidHom 2 : G →+ G).ker := by
  obtain ⟨n, ι, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  set T := ⨁ i : ι, ZMod (p i ^ e i)
  have : Finite T := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  have hrank : finrank ℤ G = n := by
    rw [f.toIntLinearEquiv.finrank_eq, finrank_prod_finite, finrank_finsupp_self,
      Fintype.card_fin]
  rw [index_two_congr f, card_ker_two_congr f, range_two_prod, AddSubgroup.index_prod,
    card_ker_two_prod, AddSubgroup.index_range_nsmul, index_two_eq_card_ker_of_finite T, hrank,
    Module.finrank_finsupp_self, Fintype.card_fin]
  have hA : Nat.card (nsmulAddMonoidHom 2 : (Fin n →₀ ℤ) →+ (Fin n →₀ ℤ)).ker = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => Subtype.ext ?_⟩, inferInstance⟩
    have ha := a.2; have hb := b.2
    simp only [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] at ha hb
    have h0 : ∀ x : Fin n →₀ ℤ, 2 • x = 0 → x = 0 := fun x hx => by
      ext i; have := congrArg (· i) hx; simp at this; omega
    rw [h0 _ ha, h0 _ hb]
  rw [hA, one_mul]

end BSDTrackA
