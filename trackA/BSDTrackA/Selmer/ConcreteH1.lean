import Mathlib

/-!
# Concrete description of `H⁰`-cochains and `H¹` in Mathlib's continuous cohomology

Mathlib defines continuous cohomology (`continuousCohomology n X`) as the homology of the complex
of homogeneous cochains, where a homogeneous `1`-cochain is a `G`-invariant element of
`C(G, C(G, X))`. This file (L-30, 2026-12-10) gives the elementwise API needed to compute with
`H¹` without any long exact sequence:

* `TopModHom`: in any complex of topological modules, cycles are the kernel of the differential
  and homology is the quotient of cycles by boundaries (`homologyπ_surjective`,
  `homologyπ_eq_zero_iff`, `iCycles_injective`).
* `H1.d01_apply`, `H1.d12_apply`: the differentials in degrees `0 → 1 → 2` are
  `(dσ)(g)(h) = σ h - σ g` and `(dF)(g)(h)(l) = F h l - (F g l - F g h)`.
* `H1.cls`: the class of a homogeneous `1`-cocycle; every class is one (`exists_cls`); a class
  vanishes iff the cocycle is a coboundary (`cls_eq_zero_iff`); additivity, scalars, and the
  formula for the functoriality maps `ContinuousCohomology.map` (`map_cls`).

Everything is about the genuine Mathlib objects; no new definitions of cohomology are made.
-/

open CategoryTheory Limits

namespace BSDSelmer.TopModHom

variable {R : Type*} [Ring R] [TopologicalSpace R]
variable {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex (TopModuleCat R) c)

noncomputable def cyclesIsoKer (i j : ι) (hj : c.next i = j) :
    K.cycles i ≅ TopModuleCat.ker (K.d i j) :=
  IsLimit.conePointUniqueUpToIso (K.cyclesIsKernel i j hj) (TopModuleCat.isLimitKer _)

lemma cyclesIsoKer_hom_val (i j : ι) (hj : c.next i = j) (z : K.cycles i) :
    ((cyclesIsoKer K i j hj).hom.hom z).val = (K.iCycles i).hom z := by
  have := IsLimit.conePointUniqueUpToIso_hom_comp (K.cyclesIsKernel i j hj)
    (TopModuleCat.isLimitKer _) WalkingParallelPair.zero
  exact congr($(this).hom z)

lemma iCycles_injective (i : ι) : Function.Injective (K.iCycles i).hom := by
  intro x y h
  set e := cyclesIsoKer K i (c.next i) rfl
  have h' : e.hom.hom x = e.hom.hom y := Subtype.ext (by
    rw [cyclesIsoKer_hom_val, cyclesIsoKer_hom_val, h])
  have := congrArg e.inv.hom h'
  simpa using this

lemma exists_iCycles_eq (i j : ι) (hj : c.next i = j) (x : K.X i) (hx : (K.d i j).hom x = 0) :
    ∃ z : K.cycles i, (K.iCycles i).hom z = x := by
  set e := cyclesIsoKer K i j hj
  refine ⟨e.inv.hom ⟨x, hx⟩, ?_⟩
  rw [← cyclesIsoKer_hom_val K i j hj]
  simp [e]

noncomputable def homologyIsoCoker (i j : ι) (hi : c.prev j = i) :
    K.homology j ≅ TopModuleCat.coker (K.toCycles i j) :=
  IsColimit.coconePointUniqueUpToIso (K.homologyIsCokernel i j hi) (TopModuleCat.isColimitCoker _)

lemma homologyIsoCoker_hom_π (i j : ι) (hi : c.prev j = i) (z : K.cycles j) :
    (homologyIsoCoker K i j hi).hom.hom ((K.homologyπ j).hom z) =
      Submodule.mkQ _ z := by
  have := IsColimit.comp_coconePointUniqueUpToIso_hom (K.homologyIsCokernel i j hi)
    (TopModuleCat.isColimitCoker _) WalkingParallelPair.one
  exact congr($(this).hom z)

lemma homologyπ_surjective (j : ι) : Function.Surjective (K.homologyπ j).hom := by
  intro x
  set e := homologyIsoCoker K (c.prev j) j rfl
  obtain ⟨z, hz⟩ := Submodule.mkQ_surjective _ (e.hom.hom x)
  refine ⟨z, ?_⟩
  have : e.hom.hom ((K.homologyπ j).hom z) = e.hom.hom x := by
    rw [homologyIsoCoker_hom_π, hz]
  simpa using congrArg e.inv.hom this

lemma homologyπ_eq_zero_iff (i j : ι) (hi : c.prev j = i) (z : K.cycles j) :
    (K.homologyπ j).hom z = 0 ↔ ∃ y : K.X i, (K.d i j).hom y = (K.iCycles j).hom z := by
  set e := homologyIsoCoker K i j hi
  have key : (K.homologyπ j).hom z = 0 ↔ e.hom.hom ((K.homologyπ j).hom z) = 0 := by
    constructor
    · intro h; rw [h, map_zero]
    · intro h
      have := congrArg e.inv.hom h
      simpa using this
  rw [key, homologyIsoCoker_hom_π, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, by rw [← K.toCycles_i]; rfl⟩
  · rintro ⟨y, hy⟩
    refine ⟨y, iCycles_injective K j ?_⟩
    rw [← hy, ← K.toCycles_i]; rfl

end BSDSelmer.TopModHom

universe u w

namespace BSDSelmer.H1

open CategoryTheory Limits TopRep ContinuousCohomology

variable {k : Type*} {G : Type u} [Ring k] [Group G] [TopologicalSpace k]
  [TopologicalSpace G] [IsTopologicalGroup G] (X : TopRep.{max u w} k G)

set_option allowUnsafeReducibility true in
attribute [local reducible] CategoryTheory.Functor.mapHomologicalComplex

lemma mem1 (F : (homogeneousCochains X).X 1) (s x y : G) :
    F.val (s * x) (s * y) = X.ρ s (F.val x y) := by
  have h := (ContRepresentation.mem_invariants _).1 F.property s
  have := congr($(h) (s * x) (s * y))
  simpa using this.symm

lemma mem0 (σ : (homogeneousCochains X).X 0) (s x : G) :
    σ.val (s * x) = X.ρ s (σ.val x) := by
  have h := (ContRepresentation.mem_invariants _).1 σ.property s
  have := congr($(h) (s * x))
  simpa using this.symm

omit [TopologicalSpace G] [IsTopologicalGroup G] in
lemma rho_mul_apply (s g : G) (m : X) : X.ρ (s * g) m = X.ρ s (X.ρ g m) := by
  rw [map_mul]; rfl

/-- the 0-cochain `g ↦ g • m`. -/
def orbit0 (m : X) (hm : Continuous fun g : G => X.ρ g m) : (homogeneousCochains X).X 0 :=
  ⟨⟨fun g => X.ρ g m, hm⟩, (ContRepresentation.mem_invariants _).2 fun s => by
    ext x
    show X.ρ s (X.ρ (s⁻¹ * x) m) = X.ρ x m
    rw [← rho_mul_apply, mul_inv_cancel_left]⟩

lemma orbit0_val (m : X) (hm) (g : G) : (orbit0 X m hm).val g = X.ρ g m := rfl

lemma eq_orbit0 (σ : (homogeneousCochains X).X 0) :
    ∃ hm, σ = orbit0 X (σ.val 1) hm := by
  have e : (fun g : G => X.ρ g (σ.val 1)) = fun g => σ.val g := by
    funext g; rw [← mem0, mul_one]
  refine ⟨e ▸ σ.val.continuous, ?_⟩
  apply Subtype.ext; ext g; exact congrFun e.symm g

lemma d01_apply (σ : (homogeneousCochains X).X 0) (g h : G) :
    (((homogeneousCochains X).d 0 1).hom σ).val g h = σ.val h - σ.val g := by
  rw [homogeneousCochains.d_apply]
  simp [d_succ, d_zero, hom_sub]

lemma d12_apply (F : (homogeneousCochains X).X 1) (g h l : G) :
    (((homogeneousCochains X).d 1 2).hom F).val g h l = F.val h l - (F.val g l - F.val g h) := by
  rw [homogeneousCochains.d_apply]
  simp [d_succ, d_zero, hom_sub]

end BSDSelmer.H1

namespace BSDSelmer.H1

open CategoryTheory Limits TopRep ContinuousCohomology

variable {k : Type*} {G : Type u} [Ring k] [Group G] [TopologicalSpace k]
  [TopologicalSpace G] [IsTopologicalGroup G] (X : TopRep.{max u w} k G)

/-- The cocycle determined by a homogeneous 1-cochain killed by the differential. -/
noncomputable def cocycleMk (F : (homogeneousCochains X).X 1)
    (hF : ((homogeneousCochains X).d 1 2).hom F = 0) : cocycles X 1 :=
  (TopModHom.cyclesIsoKer (homogeneousCochains X) 1 2 (by simp)).inv.hom ⟨F, hF⟩

@[simp]
lemma iCycles_cocycleMk (F : (homogeneousCochains X).X 1)
    (hF : ((homogeneousCochains X).d 1 2).hom F = 0) :
    ((homogeneousCochains X).iCycles 1).hom (cocycleMk X F hF) = F := by
  rw [← TopModHom.cyclesIsoKer_hom_val _ 1 2 (by simp)]
  simp [cocycleMk]

/-- The class in `H¹` of a homogeneous 1-cocycle. -/
noncomputable def cls (F : (homogeneousCochains X).X 1)
    (hF : ((homogeneousCochains X).d 1 2).hom F = 0) : continuousCohomology 1 X :=
  (π X 1).hom (cocycleMk X F hF)

lemma cls_congr {F F' : (homogeneousCochains X).X 1} (e : F = F') (hF hF') :
    cls X F hF = cls X F' hF' := by
  subst e; rfl

lemma exists_cls (x : continuousCohomology 1 X) :
    ∃ F hF, cls X F hF = x := by
  obtain ⟨z, rfl⟩ := TopModHom.homologyπ_surjective (homogeneousCochains X) 1 x
  have hz : ((homogeneousCochains X).d 1 2).hom (((homogeneousCochains X).iCycles 1).hom z) = 0 := by
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.iCycles_d]; rfl
  refine ⟨_, hz, ?_⟩
  unfold cls
  congr 1
  apply TopModHom.iCycles_injective
  rw [iCycles_cocycleMk]

lemma cls_eq_zero_iff (F : (homogeneousCochains X).X 1)
    (hF : ((homogeneousCochains X).d 1 2).hom F = 0) :
    cls X F hF = 0 ↔ ∃ σ, ((homogeneousCochains X).d 0 1).hom σ = F := by
  unfold cls
  rw [TopModHom.homologyπ_eq_zero_iff _ 0 1 (by simp), iCycles_cocycleMk]

lemma cocycleMk_add (F F' : (homogeneousCochains X).X 1) (hF hF' hFF') :
    cocycleMk X (F + F') hFF' = cocycleMk X F hF + cocycleMk X F' hF' := by
  apply TopModHom.iCycles_injective
  rw [map_add, iCycles_cocycleMk, iCycles_cocycleMk, iCycles_cocycleMk]

lemma cls_add (F F' : (homogeneousCochains X).X 1) (hF hF' hFF') :
    cls X (F + F') hFF' = cls X F hF + cls X F' hF' := by
  rw [cls, cocycleMk_add X F F' hF hF' hFF', map_add]; rfl

lemma cls_smul (r : k) (F : (homogeneousCochains X).X 1) (hF hrF) :
    cls X (r • F) hrF = r • cls X F hF := by
  have : cocycleMk X (r • F) hrF = r • cocycleMk X F hF := by
    apply TopModHom.iCycles_injective
    rw [map_smul, iCycles_cocycleMk, iCycles_cocycleMk]
  rw [cls, this, map_smul]; rfl

lemma cls_eq_iff (F F' : (homogeneousCochains X).X 1) (hF hF') :
    cls X F hF = cls X F' hF' ↔ ∃ σ, ((homogeneousCochains X).d 0 1).hom σ = F - F' := by
  have hsub : ((homogeneousCochains X).d 1 2).hom (F - F') = 0 := by rw [map_sub, hF, hF', sub_zero]
  rw [← cls_eq_zero_iff X (F - F') hsub]
  have : cls X F hF = cls X (F - F') hsub + cls X F' hF' := by
    rw [← cls_add X _ _ hsub hF' (by rw [sub_add_cancel]; exact hF)]; congr 1; abel
  rw [this]; constructor
  · intro h; simpa using h
  · intro h; rw [h, zero_add]

section map

variable {G' H : Type u} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] {X' : TopRep.{max u w} k G'}
variable [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {X}
  {Y : TopRep.{max u w} k H}

lemma cochainsMap_f1_val (φ : H →ₜ* G') (f : res φ X' ⟶ Y) (F : (homogeneousCochains X').X 1)
    (x y : H) : (((cochainsMap φ f).f 1).hom F).val x y = f.hom (F.val (φ x) (φ y)) := rfl

lemma d12_cochainsMap (φ : H →ₜ* G') (f : res φ X' ⟶ Y) (F : (homogeneousCochains X').X 1)
    (hF : ((homogeneousCochains X').d 1 2).hom F = 0) :
    ((homogeneousCochains Y).d 1 2).hom (((cochainsMap φ f).f 1).hom F) = 0 := by
  rw [← ConcreteCategory.comp_apply, (cochainsMap φ f).comm 1 2, ConcreteCategory.comp_apply,
    hF, map_zero]

lemma map_cls (φ : H →ₜ* G') (f : res φ X' ⟶ Y) (F : (homogeneousCochains X').X 1) (hF)
    (hF' : ((homogeneousCochains Y).d 1 2).hom (((cochainsMap φ f).f 1).hom F) = 0) :
    (map φ f 1).hom (cls X' F hF) = cls Y _ hF' := by
  unfold cls
  rw [← ConcreteCategory.comp_apply, π_map, ConcreteCategory.comp_apply]
  congr 1
  apply TopModHom.iCycles_injective
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.cyclesMap_i, ConcreteCategory.comp_apply,
    iCycles_cocycleMk, iCycles_cocycleMk]

end map

end BSDSelmer.H1
