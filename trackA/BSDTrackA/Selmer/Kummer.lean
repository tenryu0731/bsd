import BSDTrackA.Selmer.ConcreteH1

/-!
# The Kummer sequence and Selmer groups of a discrete Galois module (L-30)

Let `G` be a topological group, `k` a commutative topological ring and `X` a topological
`k[G]`-module on which every orbit map `g ↦ g • m` is continuous (for a discrete module: open
stabilisers). For `r : k` let `A = X[r]` (`Kummer.A`). Using only Mathlib's continuous cohomology
(`continuousCohomology`, homogeneous cochains) and the elementwise API of
`BSDTrackA.Selmer.ConcreteH1`, this file proves the low-degree part of the long exact sequence of
`0 → X[r] → X →r X → 0` and the descent sequence for Selmer groups, without assuming any long
exact sequence from Mathlib (none exists there yet):

* `kummer` : `X^G → H¹(G, X[r])`, `m ↦ [(g, h) ↦ h q - g q]` with `r q = m` (needs
  `r`-divisibility of `X^G` in `X`); `kummer_eq_zero_iff` : its kernel is `r · X^G`.
* `exact_kummer_iStar` : `im δ = ker (H¹(G, X[r]) → H¹(G, X))`.
* `smul_eq_zero` : `r` kills `H¹(G, X[r])`.
* `exists_iStar_eq` : if `X` is `r`-divisible, `H¹(G, X)[r] ⊆ im (H¹(G, X[r]) → H¹(G, X))`.
* `selmerOf T` (for any subgroup `T ⊆ H¹(G, X)`, e.g. `Ш`) and the exact sequence
  `0 → X^G / r → selmerOf T → T[r] → 0` (`kummerSel_eq_zero_iff`, `exact_kummerSel_selToSha`,
  `smul_selToSha`, `selToSha_surjective`).
* `selmerLocal` (local conditions at a family `G_v → G`) equals `selmerOf (shaOf)`
  (`selmerLocal_eq`), where `shaOf` has the same shape as `ContinuousCohomology.tateShafarevich`.
-/

universe u w

set_option linter.unusedSectionVars false

noncomputable section

open CategoryTheory TopRep ContinuousCohomology

namespace BSDSelmer.Kummer

open BSDSelmer.H1

variable {G : Type u} [Group G]
variable {k : Type*} [CommRing k] [TopologicalSpace k] (X : TopRep.{max u w} k G)

/-- A `G`-stable submodule as a topological representation (subspace topology). -/
noncomputable def subRep (S : Submodule k X) (hS : ∀ (g : G) (x : X), x ∈ S → X.ρ g x ∈ S) :
    TopRep.{max u w} k G :=
  TopRep.of (ContRepresentation.ofMonoidHom
    { toFun := fun g => ((X.ρ g).comp S.subtypeL).codRestrict S (fun x => hS g x x.2)
      map_one' := by ext x; simp
      map_mul' := by intro g h; ext x; exact rho_mul_apply X g h x } : ContRepresentation k G S)

variable (S : Submodule k X) (hS : ∀ (g : G) (x : X), x ∈ S → X.ρ g x ∈ S)

/-- The underlying element of `X`. -/
def sval (a : subRep X S hS) : X := ((show S from a) : X)

lemma sval_mem (a : subRep X S hS) : sval X S hS a ∈ S := (show S from a).2

lemma sval_injective : Function.Injective (sval X S hS) := fun _ _ h => Subtype.ext h

/-- Build an element of the subrepresentation. -/
def smk (x : X) (hx : x ∈ S) : subRep X S hS := (⟨x, hx⟩ : S)

@[simp] lemma sval_smk (x : X) (hx : x ∈ S) : sval X S hS (smk X S hS x hx) = x := rfl

@[simp] lemma sval_ρ (g : G) (a : subRep X S hS) :
    sval X S hS ((subRep X S hS).ρ g a) = X.ρ g (sval X S hS a) := rfl

@[simp] lemma sval_add (a b : subRep X S hS) :
    sval X S hS (a + b) = sval X S hS a + sval X S hS b := rfl

@[simp] lemma sval_sub (a b : subRep X S hS) :
    sval X S hS (a - b) = sval X S hS a - sval X S hS b := rfl

@[simp] lemma sval_zero : sval X S hS 0 = 0 := rfl

@[simp] lemma sval_smul (r : k) (a : subRep X S hS) : sval X S hS (r • a) = r • sval X S hS a := rfl

lemma continuous_sval : Continuous (sval X S hS) := continuous_subtypeVal

lemma isInducing_sval : Topology.IsInducing (sval X S hS) := Topology.IsInducing.subtypeVal


variable [TopologicalSpace G] [IsTopologicalGroup G]

section incl

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- The inclusion `res φ A ⟶ res φ X`. -/
def inclRes (φ : H →ₜ* G) : res (φ : H →* G) (subRep X S hS) ⟶ res (φ : H →* G) X :=
  TopRep.ofHom
    { toContinuousLinearMap := S.subtypeL
      isIntertwining' := fun _ => by ext; rfl }

@[simp] lemma inclRes_apply (φ : H →ₜ* G) (a : subRep X S hS) :
    (inclRes X S hS φ).hom a = sval X S hS a := rfl

/-- The inclusion `A ⟶ X`, in the form used by `ContinuousCohomology.map` with `φ = id`. -/
def incl : res ((ContinuousMonoidHom.id G : G →ₜ* G) : G →* G) (subRep X S hS) ⟶ X :=
  TopRep.ofHom
    { toContinuousLinearMap := S.subtypeL
      isIntertwining' := fun _ => by ext; rfl }

@[simp] lemma incl_apply (a : subRep X S hS) : (incl X S hS).hom a = sval X S hS a := rfl

/-- The map `H¹(G, A) → H¹(G, X)` induced by the inclusion. -/
noncomputable def iStar : continuousCohomology 1 (subRep X S hS) ⟶ continuousCohomology 1 X :=
  map (ContinuousMonoidHom.id G) (incl X S hS) 1

end incl

section lift

variable {X S hS}

/-- A homogeneous `X`-valued `1`-cochain whose values lie in `S`, viewed as an `A`-valued one. -/
def lift1 (F : (homogeneousCochains X).X 1) (hF : ∀ g h, F.val g h ∈ S) :
    (homogeneousCochains (subRep X S hS)).X 1 := by
  refine ⟨⟨fun g => ⟨fun h => smk X S hS (F.val g h) (hF g h), ?_⟩, ?_⟩, ?_⟩
  · exact (show Continuous fun h => (⟨F.val g h, hF g h⟩ : S) from
      (F.val g).continuous.subtype_mk (hF g))
  · have hi := ContinuousMap.isInducing_postcomp (X := G) (⟨sval X S hS, continuous_sval X S hS⟩ :
      C(subRep X S hS, X)) (isInducing_sval X S hS)
    rw [hi.continuous_iff]
    convert F.val.continuous using 1
    funext g; ext h; rfl
  · rw [ContRepresentation.mem_invariants]
    intro s
    ext x y
    apply sval_injective X S hS
    show X.ρ s (F.val (s⁻¹ * x) (s⁻¹ * y)) = F.val x y
    rw [← mem1, mul_inv_cancel_left, mul_inv_cancel_left]

@[simp] lemma sval_lift1 (F : (homogeneousCochains X).X 1) (hF) (g h : G) :
    sval X S hS ((lift1 (hS := hS) F hF).val g h) = F.val g h := rfl

lemma ext1 {F F' : (homogeneousCochains (subRep X S hS)).X 1}
    (e : ∀ g h, sval X S hS (F.val g h) = sval X S hS (F'.val g h)) : F = F' := by
  apply Subtype.ext; ext g h; exact sval_injective X S hS (e g h)

lemma ext1X {F F' : (homogeneousCochains X).X 1} (e : ∀ g h, F.val g h = F'.val g h) :
    F = F' := by
  apply Subtype.ext; ext g h; exact e g h

lemma d12_lift1 (F : (homogeneousCochains X).X 1) (hF)
    (hd : ((homogeneousCochains X).d 1 2).hom F = 0) :
    ((homogeneousCochains (subRep X S hS)).d 1 2).hom (lift1 F hF) = 0 := by
  apply Subtype.ext; ext g h l
  apply sval_injective X S hS
  have := congr($(hd).val g h l)
  rw [d12_apply] at this ⊢
  simp only [sval_sub]
  exact this

/-- `i_*` on the class of a lifted cocycle. -/
lemma iStar_cls (Z : (homogeneousCochains (subRep X S hS)).X 1) (hZ)
    (hZ' : ((homogeneousCochains X).d 1 2).hom
      (((cochainsMap (ContinuousMonoidHom.id G) (incl X S hS)).f 1).hom Z) = 0) :
    (iStar X S hS).hom (cls _ Z hZ) = cls X _ hZ' :=
  map_cls _ _ Z hZ hZ'

end lift

section vals

variable {Y : TopRep.{max u w} k G}

@[simp] lemma val_add_apply (F F' : (homogeneousCochains Y).X 1) (g h : G) :
    (F + F').val g h = F.val g h + F'.val g h := rfl

@[simp] lemma val_sub_apply (F F' : (homogeneousCochains Y).X 1) (g h : G) :
    (F - F').val g h = F.val g h - F'.val g h := rfl

@[simp] lemma val_smul_apply (c : k) (F : (homogeneousCochains Y).X 1) (g h : G) :
    (c • F).val g h = c • F.val g h := rfl

@[simp] lemma val_zero_apply (g h : G) : (0 : (homogeneousCochains Y).X 1).val g h = 0 := rfl

end vals

section kummer

variable (r : k)

/-- The `r`-torsion `X[r]`. -/
abbrev tors : Submodule k X := Submodule.torsionBy k X r

lemma tors_stable (g : G) (x : X) (hx : x ∈ tors X r) : X.ρ g x ∈ tors X r := by
  rw [Submodule.mem_torsionBy_iff] at hx ⊢
  rw [← map_smul, hx, map_zero]

/-- The `G`-module `X[r]`. -/
abbrev A : TopRep.{max u w} k G := subRep X (tors X r) (tors_stable X r)

variable {X} (hsm : ∀ m : X, Continuous fun g : G => X.ρ g m)

/-- The `X`-valued coboundary `(g, h) ↦ h q - g q`. -/
def F0 (q : X) : (homogeneousCochains X).X 1 :=
  ((homogeneousCochains X).d 0 1).hom (orbit0 X q (hsm q))

lemma F0_val (q : X) (g h : G) : (F0 hsm q).val g h = X.ρ h q - X.ρ g q := by
  rw [F0, d01_apply]; rfl

lemma F0_mem {q : X} (hq : r • q ∈ X.ρ.invariants) (g h : G) :
    (F0 hsm q).val g h ∈ tors X r := by
  rw [Submodule.mem_torsionBy_iff, F0_val, smul_sub, ← map_smul, ← map_smul,
    (ContRepresentation.mem_invariants _).1 hq, (ContRepresentation.mem_invariants _).1 hq,
    sub_self]

lemma d12_d01 (σ : (homogeneousCochains X).X 0) :
    ((homogeneousCochains X).d 1 2).hom (((homogeneousCochains X).d 0 1).hom σ) = 0 := by
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.d_comp_d]; rfl

/-- The Kummer cocycle of `q` (with `r q` invariant), valued in `X[r]`. -/
def kcoc (q : X) (hq : r • q ∈ X.ρ.invariants) : (homogeneousCochains (A X r)).X 1 :=
  lift1 (F0 hsm q) (F0_mem r hsm hq)

lemma kcoc_d (q : X) (hq : r • q ∈ X.ρ.invariants) :
    ((homogeneousCochains (A X r)).d 1 2).hom (kcoc r hsm q hq) = 0 :=
  d12_lift1 _ _ (d12_d01 _)

/-- The Kummer class of `q` in `H¹(G, X[r])`. -/
def kclass (q : X) (hq : r • q ∈ X.ρ.invariants) : continuousCohomology 1 (A X r) :=
  cls _ (kcoc r hsm q hq) (kcoc_d r hsm q hq)

lemma sval_kcoc (q : X) (hq) (g h : G) :
    sval X _ _ ((kcoc r hsm q hq).val g h) = X.ρ h q - X.ρ g q := F0_val hsm q g h

/-- The `0`-cochain `g ↦ g a` of an element of `X[r]`. -/
def orbitA (a : X) (ha : a ∈ tors X r) : (homogeneousCochains (A X r)).X 0 :=
  orbit0 (A X r) (smk X _ _ a ha)
    (show Continuous fun g => (⟨X.ρ g a, tors_stable X r g a ha⟩ : tors X r) from
      (hsm a).subtype_mk _)

lemma sval_d_orbitA (a : X) (ha) (g h : G) :
    sval X _ _ ((((homogeneousCochains (A X r)).d 0 1).hom (orbitA r hsm a ha)).val g h) =
      X.ρ h a - X.ρ g a := by
  rw [d01_apply]; rfl

lemma kclass_eq_of_smul_eq {q q' : X} (hq : r • q ∈ X.ρ.invariants)
    (hq' : r • q' ∈ X.ρ.invariants) (e : r • q = r • q') :
    kclass r hsm q hq = kclass r hsm q' hq' := by
  rw [kclass, kclass, cls_eq_iff]
  have hmem : q - q' ∈ tors X r := by
    rw [Submodule.mem_torsionBy_iff, smul_sub, e, sub_self]
  refine ⟨orbitA r hsm (q - q') hmem, ext1 fun g h => ?_⟩
  rw [sval_d_orbitA, val_sub_apply, sval_sub, sval_kcoc, sval_kcoc, map_sub, map_sub]
  abel

lemma kclass_add {q q' : X} (hq : r • q ∈ X.ρ.invariants) (hq' : r • q' ∈ X.ρ.invariants)
    (hqq' : r • (q + q') ∈ X.ρ.invariants) :
    kclass r hsm (q + q') hqq' = kclass r hsm q hq + kclass r hsm q' hq' := by
  rw [kclass, kclass, kclass, ← cls_add _ _ _ _ _ (by rw [map_add, kcoc_d, kcoc_d, add_zero])]
  apply cls_congr
  refine ext1 fun g h => ?_
  rw [val_add_apply, sval_add, sval_kcoc, sval_kcoc, sval_kcoc, map_add, map_add]
  abel

lemma cls_zero_eq (Y : TopRep.{max u w} k G) (h0) : cls Y 0 h0 = 0 :=
  (cls_eq_zero_iff Y 0 h0).2 ⟨0, map_zero _⟩

lemma kclass_of_invariant {q : X} (hq : q ∈ X.ρ.invariants) (hq' : r • q ∈ X.ρ.invariants) :
    kclass r hsm q hq' = 0 := by
  rw [kclass]
  have : kcoc r hsm q hq' = 0 := ext1 fun g h => by
    rw [sval_kcoc, (ContRepresentation.mem_invariants _).1 hq,
      (ContRepresentation.mem_invariants _).1 hq, sub_self]; rfl
  rw [cls_congr _ this _ (map_zero _), cls_zero_eq]

/-- Kernel of the Kummer map: the class of `q` vanishes iff `r q ∈ r · X^G`. -/
lemma kclass_eq_zero_iff {q : X} (hq : r • q ∈ X.ρ.invariants) :
    kclass r hsm q hq = 0 ↔ ∃ m ∈ X.ρ.invariants, r • m = r • q := by
  constructor
  · intro h0
    rw [kclass, cls_eq_zero_iff] at h0
    obtain ⟨σ, hσ⟩ := h0
    set a := σ.val 1
    refine ⟨q - sval X _ _ a, (ContRepresentation.mem_invariants _).2 fun h => ?_, ?_⟩
    · have := congr(sval X _ _ ($(hσ).val 1 h))
      have hσh : σ.val h = (A X r).ρ h a := by rw [← mem0, mul_one]
      rw [d01_apply, sval_sub, sval_kcoc, hσh, sval_ρ] at this
      have h1 : X.ρ 1 q = q := by rw [map_one]; rfl
      rw [h1] at this
      rw [map_sub]
      rw [sub_eq_sub_iff_sub_eq_sub] at this
      rw [← neg_sub (X.ρ h (sval X _ _ a)), this, neg_sub]
    · have ha : sval X _ _ a ∈ tors X r := sval_mem _ _ _ a
      rw [Submodule.mem_torsionBy_iff] at ha
      rw [smul_sub, ha, sub_zero]
  · rintro ⟨m, hm, e⟩
    rw [kclass_eq_of_smul_eq r hsm hq (by rw [e]; exact hq) e.symm]
    exact kclass_of_invariant r hsm hm _

/-- The image of an `X[r]`-valued cochain in the `X`-valued cochains. -/
def iZ (Z : (homogeneousCochains (A X r)).X 1) : (homogeneousCochains X).X 1 :=
  ((cochainsMap (ContinuousMonoidHom.id G) (incl X (tors X r) (tors_stable X r))).f 1).hom Z

lemma iZ_val (Z : (homogeneousCochains (A X r)).X 1) (g h : G) :
    (iZ r Z).val g h = sval X _ _ (Z.val g h) := rfl

lemma d12_iZ (Z : (homogeneousCochains (A X r)).X 1)
    (hZ : ((homogeneousCochains (A X r)).d 1 2).hom Z = 0) :
    ((homogeneousCochains X).d 1 2).hom (iZ r Z) = 0 := by
  apply Subtype.ext; ext g h l
  have := congr(sval X _ _ ($(hZ).val g h l))
  rw [d12_apply] at this ⊢
  simp only [sval_sub] at this
  rw [iZ_val, iZ_val, iZ_val]
  exact this

lemma iStar_cls_eq (Z : (homogeneousCochains (A X r)).X 1) (hZ)
    (F : (homogeneousCochains X).X 1) (hF) (e : ∀ g h, F.val g h = sval X _ _ (Z.val g h)) :
    (iStar X _ (tors_stable X r)).hom (cls _ Z hZ) = cls X F hF := by
  have eq : iZ r Z = F := ext1X fun g h => (e g h).symm
  rw [iStar_cls _ _ (by rw [← eq] at hF; exact hF)]
  exact cls_congr _ eq _ _

/-- `i_* ∘ δ = 0`. -/
lemma iStar_kclass (q : X) (hq : r • q ∈ X.ρ.invariants) :
    (iStar X _ (tors_stable X r)).hom (kclass r hsm q hq) = 0 := by
  rw [kclass, iStar_cls_eq r _ _ (F0 hsm q) (d12_d01 _) (fun g h => (sval_kcoc r hsm q hq g h).symm)]
  exact (cls_eq_zero_iff X _ _).2 ⟨_, rfl⟩

/-- `ker i_* ⊆ im δ`. -/
lemma exists_kclass_of_iStar_eq_zero (x : continuousCohomology 1 (A X r))
    (hx : (iStar X _ (tors_stable X r)).hom x = 0) :
    ∃ q, ∃ hq : r • q ∈ X.ρ.invariants, kclass r hsm q hq = x := by
  obtain ⟨Z, hZ, rfl⟩ := exists_cls _ x
  rw [iStar_cls_eq r Z hZ (iZ r Z) (d12_iZ r Z hZ) (fun g h => rfl), cls_eq_zero_iff] at hx
  obtain ⟨σ, hσ⟩ := hx
  set b := σ.val 1
  have hσv : ∀ h, σ.val h = X.ρ h b := fun h => by rw [← mem0, mul_one]
  have hZv : ∀ g h, sval X _ _ (Z.val g h) = X.ρ h b - X.ρ g b := fun g h => by
    rw [← iZ_val, ← hσ, d01_apply, hσv, hσv]
  have hb : r • b ∈ X.ρ.invariants := (ContRepresentation.mem_invariants _).2 fun h => by
    have := sval_mem _ _ _ (Z.val 1 h)
    rw [hZv, Submodule.mem_torsionBy_iff, smul_sub, ← map_smul (X.ρ h), ← map_smul (X.ρ 1),
      sub_eq_zero] at this
    rw [this, map_one]; rfl
  refine ⟨b, hb, cls_congr _ (ext1 fun g h => ?_) _ _⟩
  rw [sval_kcoc, hZv]

/-- `H¹(G, X[r])` is killed by `r`. -/
lemma smul_eq_zero (x : continuousCohomology 1 (A X r)) : r • x = 0 := by
  obtain ⟨Z, hZ, rfl⟩ := exists_cls _ x
  rw [← cls_smul _ r Z hZ (by rw [map_smul, hZ, smul_zero])]
  have : r • Z = 0 := ext1 fun g h => by
    have := sval_mem _ _ _ (Z.val g h)
    rw [Submodule.mem_torsionBy_iff] at this
    rw [val_smul_apply, sval_smul, this]; rfl
  rw [cls_congr _ this _ (map_zero _), cls_zero_eq]

include hsm in
/-- `H¹(G, X)[r] ⊆ im i_*` when `X` is `r`-divisible. -/
lemma exists_iStar_eq (hdiv : ∀ m : X, ∃ q, r • q = m)
    (x : continuousCohomology 1 X) (hx : r • x = 0) :
    ∃ y, (iStar X _ (tors_stable X r)).hom y = x := by
  obtain ⟨W, hW, rfl⟩ := exists_cls X x
  rw [← cls_smul X r W hW (by rw [map_smul, hW, smul_zero]), cls_eq_zero_iff] at hx
  obtain ⟨σ, hσ⟩ := hx
  obtain ⟨b1, hb1⟩ := hdiv (σ.val 1)
  have hσv : ∀ h, σ.val h = X.ρ h (σ.val 1) := fun h => by rw [← mem0, mul_one]
  set W' := W - F0 hsm b1 with hW'
  have hW'd : ((homogeneousCochains X).d 1 2).hom W' = 0 := by
    rw [hW', map_sub, hW, F0, d12_d01, sub_zero]
  have hmem : ∀ g h, W'.val g h ∈ tors X r := fun g h => by
    have e := congr($(hσ).val g h)
    rw [d01_apply, hσv h, hσv g, val_smul_apply] at e
    rw [Submodule.mem_torsionBy_iff, hW', val_sub_apply, F0_val, smul_sub, smul_sub,
      ← map_smul (X.ρ h), ← map_smul (X.ρ g), hb1, ← e, sub_self]
  refine ⟨cls _ (lift1 W' hmem) (d12_lift1 _ _ hW'd), ?_⟩
  rw [iStar_cls_eq r _ _ W' hW'd (fun g h => rfl), cls_eq_iff]
  refine ⟨-orbit0 X b1 (hsm b1), ?_⟩
  rw [map_neg, hW', sub_sub_cancel_left]; rfl

end kummer

section seq

variable (r : k) {X} (hsm : ∀ m : X, Continuous fun g : G => X.ρ g m)
  (hdivInv : ∀ m ∈ X.ρ.invariants, ∃ q, r • q = m)

/-- The Kummer map on elements. -/
def kfun (m : X.ρ.invariants) : continuousCohomology 1 (A X r) :=
  kclass r hsm (Classical.choose (hdivInv m m.2))
    (by rw [Classical.choose_spec (hdivInv m m.2)]; exact m.2)

lemma kfun_eq (m : X.ρ.invariants) (q : X) (hq : r • q = m) :
    kfun r hsm hdivInv m = kclass r hsm q (by rw [hq]; exact m.2) :=
  kclass_eq_of_smul_eq r hsm _ _ (by rw [Classical.choose_spec (hdivInv m m.2), hq])

/-- The Kummer map `X^G → H¹(G, X[r])`. -/
def kummer : X.ρ.invariants →+ continuousCohomology 1 (A X r) where
  toFun := kfun r hsm hdivInv
  map_zero' := by
    rw [kfun_eq r hsm hdivInv 0 0 (by rw [smul_zero]; rfl)]
    exact kclass_of_invariant r hsm (Submodule.zero_mem _) _
  map_add' m m' := by
    obtain ⟨q, hq⟩ := hdivInv m m.2
    obtain ⟨q', hq'⟩ := hdivInv m' m'.2
    rw [kfun_eq r hsm hdivInv m q hq, kfun_eq r hsm hdivInv m' q' hq',
      kfun_eq r hsm hdivInv (m + m') (q + q') (by rw [smul_add, hq, hq']; rfl), kclass_add]

lemma kummer_eq (m : X.ρ.invariants) (q : X) (hq : r • q = m) :
    kummer r hsm hdivInv m = kclass r hsm q (by rw [hq]; exact m.2) :=
  kfun_eq r hsm hdivInv m q hq

/-- `ker δ = r · X^G`. -/
lemma kummer_eq_zero_iff (m : X.ρ.invariants) :
    kummer r hsm hdivInv m = 0 ↔ ∃ m₀ : X.ρ.invariants, r • m₀ = m := by
  obtain ⟨q, hq⟩ := hdivInv m m.2
  rw [kummer_eq r hsm hdivInv m q hq, kclass_eq_zero_iff, hq]
  constructor
  · rintro ⟨m₀, hm₀, e⟩; exact ⟨⟨m₀, hm₀⟩, Subtype.ext e⟩
  · rintro ⟨m₀, rfl⟩; exact ⟨m₀, m₀.2, rfl⟩

/-- Exactness at `H¹(G, X[r])`: `ker i_* = im δ`. -/
theorem exact_kummer_iStar :
    Function.Exact (kummer r hsm hdivInv) (iStar X _ (tors_stable X r)).hom := by
  intro x
  constructor
  · intro hx
    obtain ⟨q, hq, rfl⟩ := exists_kclass_of_iStar_eq_zero r hsm x hx
    exact ⟨⟨r • q, hq⟩, kummer_eq r hsm hdivInv _ q rfl⟩
  · rintro ⟨m, rfl⟩
    obtain ⟨q, hq⟩ := hdivInv m m.2
    rw [kummer_eq r hsm hdivInv m q hq]
    exact iStar_kclass r hsm q _

variable (T : AddSubgroup (continuousCohomology 1 X))

/-- The Selmer group attached to a subgroup `T ⊆ H¹(G, X)` (for example a Tate–Shafarevich group):
classes in `H¹(G, X[r])` whose image in `H¹(G, X)` lies in `T`. -/
def selmerOf : AddSubgroup (continuousCohomology 1 (A X r)) :=
  T.comap (iStar X _ (tors_stable X r)).hom.toAddMonoidHom

/-- `δ` as a map into the Selmer group. -/
def kummerSel : X.ρ.invariants →+ selmerOf r T :=
  (kummer r hsm hdivInv).codRestrict _ fun m => by
    show (iStar X _ (tors_stable X r)).hom (kummer r hsm hdivInv m) ∈ T
    rw [(exact_kummer_iStar r hsm hdivInv _).2 ⟨m, rfl⟩]; exact T.zero_mem

/-- `Sel → T`. -/
def selToSha : selmerOf r T →+ T :=
  ((iStar X _ (tors_stable X r)).hom.toAddMonoidHom.comp (selmerOf r T).subtype).codRestrict _
    fun x => x.2

/-- `0 → X^G/r → Sel`: the kernel of `δ` on `X^G` is `r · X^G`. -/
theorem kummerSel_eq_zero_iff (m : X.ρ.invariants) :
    kummerSel r hsm hdivInv T m = 0 ↔ ∃ m₀ : X.ρ.invariants, r • m₀ = m := by
  rw [← kummer_eq_zero_iff r hsm hdivInv]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- Exactness at the Selmer group. -/
theorem exact_kummerSel_selToSha :
    Function.Exact (kummerSel r hsm hdivInv T) (selToSha r T) := by
  intro x
  rw [show selToSha r T x = 0 ↔ (iStar X _ (tors_stable X r)).hom x.1 = 0 from
    ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩, exact_kummer_iStar r hsm hdivInv]
  constructor
  · rintro ⟨m, hm⟩; exact ⟨m, Subtype.ext hm⟩
  · rintro ⟨m, rfl⟩; exact ⟨m, rfl⟩

/-- The image of `Sel` is killed by `r`. -/
theorem smul_selToSha (x : selmerOf r T) : r • (selToSha r T x : continuousCohomology 1 X) = 0 := by
  show r • (iStar X _ (tors_stable X r)).hom x.1 = 0
  rw [← map_smul, smul_eq_zero, map_zero]

include hsm in
/-- Surjectivity onto `T[r]` when `X` is `r`-divisible. -/
theorem selToSha_surjective (hdiv : ∀ m : X, ∃ q, r • q = m) (t : T)
    (ht : r • (t : continuousCohomology 1 X) = 0) : ∃ x, selToSha r T x = t := by
  obtain ⟨y, hy⟩ := exists_iStar_eq r hsm hdiv t ht
  exact ⟨⟨y, show (iStar X _ (tors_stable X r)).hom y ∈ T by rw [hy]; exact t.2⟩, Subtype.ext hy⟩

end seq

section places

variable (r : k)
variable {V : Type*} {Gv : V → Type u} [∀ v, Group (Gv v)] [∀ v, TopologicalSpace (Gv v)]
  [∀ v, IsTopologicalGroup (Gv v)] (φ : ∀ v, Gv v →ₜ* G)

/-- The Tate–Shafarevich group of `X` relative to a family of local groups `G_v → G`
(the same shape as `ContinuousCohomology.tateShafarevich`). -/
def shaOf : AddSubgroup (continuousCohomology 1 X) :=
  ⨅ v, (map (φ v) (𝟙 _) 1).hom.toAddMonoidHom.ker

/-- The `r`-Selmer group by local conditions: classes in `H¹(G, X[r])` whose restriction to every
`G_v` becomes trivial in `H¹(G_v, X)`, i.e. lies in the image of the local Kummer map. -/
def selmerLocal : AddSubgroup (continuousCohomology 1 (A X r)) :=
  ⨅ v, (map (φ v) (inclRes X _ (tors_stable X r) (φ v)) 1).hom.toAddMonoidHom.ker

lemma map_inclRes_eq (v : V) (x : continuousCohomology 1 (A X r)) :
    (map (φ v) (inclRes X _ (tors_stable X r) (φ v)) 1).hom x =
      (map (φ v) (𝟙 _) 1).hom ((iStar X _ (tors_stable X r)).hom x) := by
  obtain ⟨Z, hZ, rfl⟩ := exists_cls _ x
  rw [iStar_cls_eq r Z hZ (iZ r Z) (d12_iZ r Z hZ) (fun g h => rfl),
    map_cls _ _ Z hZ (d12_cochainsMap _ _ Z hZ),
    map_cls _ _ (iZ r Z) (d12_iZ r Z hZ) (d12_cochainsMap _ _ _ (d12_iZ r Z hZ))]
  exact cls_congr _ (ext1X fun g h => rfl) _ _

lemma mem_selmerLocal_iff (x : continuousCohomology 1 (A X r)) :
    x ∈ selmerLocal X r φ ↔ ∀ v, (map (φ v) (inclRes X _ (tors_stable X r) (φ v)) 1).hom x = 0 := by
  simp [selmerLocal, AddSubgroup.mem_iInf]

lemma mem_shaOf_iff (y : continuousCohomology 1 X) :
    y ∈ shaOf X φ ↔ ∀ v, (map (φ v) (𝟙 _) 1).hom y = 0 := by
  simp [shaOf, AddSubgroup.mem_iInf]

/-- The local-condition Selmer group is the preimage of `Ш` under `H¹(G, X[r]) → H¹(G, X)`. -/
theorem selmerLocal_eq : selmerLocal X r φ = selmerOf r (shaOf X φ) := by
  ext x
  rw [mem_selmerLocal_iff]
  change _ ↔ (iStar X _ (tors_stable X r)).hom x ∈ shaOf X φ
  rw [mem_shaOf_iff]
  simp only [map_inclRes_eq]

end places

end BSDSelmer.Kummer
