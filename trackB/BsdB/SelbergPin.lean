import Mathlib

/-!
# Self-dual families of factorisations: the pinned factor (X-09, unconditional core)

Campaign X-09 asks whether the residual retry condition of principle 8 (b) / 37 (7) of
`bsd-research/walls-map.md` — "a continuous family of L-functions, unitary and self-dual at
`∞`, that is not automorphic" (B-19, K2) — becomes empty under named conjectures on the Selberg
class. This file proves the conjecture-free core; the conditional statement is
`BsdExp.SelbergFamilies.pinned_of_selberg` in the experimental zone.

Model. An element of the Selberg class is recorded by a factorisation into shifted normalised
primitive functions, i.e. a multiset of pairs `(P, t)` standing for `P(s + i t)`, `P` a
primitive function with internal shift `θ_P = 0`, `t ∈ ℝ`. Conjugation `F ↦ F̄`
(`F̄(s) = conj F(conj s)`) acts on factors by `(P, t) ↦ (P̄, -t)` (`bar`). The *type* of a
factorisation is the multiset of its primitives, forgetting the shifts.

Results.
1. `eq_of_isClosed_locallyFinite_fibers`: a map on a preconnected space whose fibres are closed
   and locally finite is constant (topology only).
2. `countP_zero_mod_two`: in a `bar`-invariant multiset, the number of copies of `(q, 0)` has the
   parity of the number of copies of `q` with any shift, for every self-dual `q` (`q̄ = q`).
   Off-centre copies come in pairs `(q, t), (q, -t)`.
3. `pinned_of_type_const`: along a family of `bar`-invariant factorisations with constant type,
   a self-dual primitive that occurs with odd multiplicity at shift `0` at one parameter occurs
   at shift `0` at every parameter. No continuity is used here.
4. `finite_prod_le`: if only finitely many primitives have conductor `≤ B` for each `B` and every
   conductor is `≥ 2`, only finitely many types have conductor product `≤ B`.
5. `SelbergData`, `RegularFamily`: the abstract data used by the conditional theorem; the fields
   of `SelbergData` record *known* properties of the Selberg class (not formalised; Lean does not
   check that the data are the real Selberg class).
6. Two models showing that neither hypothesis of the conditional theorem can be dropped:
   `pin_fails_without_finiteness` (a continuum of self-dual primitives) and
   `pin_fails_without_uniqueness` (factorisations not unique).

No arithmetic input, no extra axioms.
-/

namespace BsdB.SelbergPin

open Topology

/-! ## 1. Topology: closed, locally finite fibres on a preconnected space -/

/-- A map on a preconnected space whose fibres are closed and form a locally finite family is
constant. (The complement of a fibre is a locally finite union of closed fibres, hence closed,
so every fibre is clopen.) -/
theorem eq_of_isClosed_locallyFinite_fibers {T C : Type*} [TopologicalSpace T]
    [PreconnectedSpace T] (f : T → C) (hclosed : ∀ c, IsClosed (f ⁻¹' {c}))
    (hlf : LocallyFinite fun c => f ⁻¹' {c}) (a b : T) : f b = f a := by
  have hc : IsClosed (⋃ c : {c : C // c ≠ f a}, f ⁻¹' {(c : C)}) :=
    (hlf.comp_injective Subtype.val_injective).isClosed_iUnion fun c => hclosed c
  have heq : (⋃ c : {c : C // c ≠ f a}, f ⁻¹' {(c : C)}) = (f ⁻¹' {f a})ᶜ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff]
    constructor
    · rintro ⟨c, hc⟩
      rw [hc]
      exact c.2
    · intro hx
      exact ⟨⟨f x, hx⟩, rfl⟩
  rw [heq] at hc
  have hopen : IsOpen (f ⁻¹' {f a}) := isClosed_compl_iff.mp hc
  have hclopen : IsClopen (f ⁻¹' {f a}) := ⟨hclosed (f a), hopen⟩
  have huniv : f ⁻¹' {f a} = Set.univ := hclopen.eq_univ ⟨a, rfl⟩
  have hb : b ∈ f ⁻¹' {f a} := by rw [huniv]; exact Set.mem_univ b
  exact hb

/-! ## 2. Parity of the centred copies in a self-dual factorisation -/

section Parity

variable {P : Type*}

/-- Conjugation on factors: `P(s + i t)` ↦ `P̄(s - i t)`. -/
def bar (dual : P → P) (x : P × ℝ) : P × ℝ := (dual x.1, -x.2)

theorem countP_split {α : Type*} (p r : α → Prop) [DecidablePred p] [DecidablePred r]
    (s : Multiset α) :
    s.countP p = s.countP (fun x => p x ∧ r x) + s.countP (fun x => p x ∧ ¬ r x) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.countP_cons]
    by_cases hp : p a <;> by_cases hr : r a <;> simp [hp, hr] <;> omega

theorem countP_congr' {α : Type*} (s : Multiset α) (p p' : α → Prop) [DecidablePred p]
    [DecidablePred p'] (h : ∀ x, p x ↔ p' x) : s.countP p = s.countP p' := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.countP_cons, Multiset.countP_cons, ih]
    by_cases hp : p a
    · have hp' : p' a := (h a).mp hp
      simp [hp, hp']
    · have hp' : ¬ p' a := fun h' => hp ((h a).mpr h')
      simp [hp, hp']

theorem countP_map' {α β : Type*} (f : α → β) (s : Multiset α) (p : β → Prop)
    [DecidablePred p] : (s.map f).countP p = s.countP (fun a => p (f a)) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.map_cons, Multiset.countP_cons, Multiset.countP_cons, ih]

variable [DecidableEq P]

/-- In a `bar`-invariant multiset of factors, for a self-dual primitive `q`, the number of
factors `(q, 0)` has the same parity as the number of factors `(q, t)` with any `t`. -/
theorem countP_zero_mod_two (dual : P → P) (hdual : ∀ p, dual (dual p) = p) (q : P)
    (hq : dual q = q) (m : Multiset (P × ℝ)) (hm : m.map (bar dual) = m) :
    m.countP (fun x => x.1 = q ∧ x.2 = 0) % 2 = m.countP (fun x => x.1 = q) % 2 := by
  have h1 : m.countP (fun x => x.1 = q) = m.countP (fun x => x.1 = q ∧ x.2 = 0) +
      m.countP (fun x => x.1 = q ∧ ¬ x.2 = 0) := countP_split _ _ m
  have h2 : m.countP (fun x => x.1 = q ∧ ¬ x.2 = 0) =
      m.countP (fun x => (x.1 = q ∧ ¬ x.2 = 0) ∧ 0 < x.2) +
      m.countP (fun x => (x.1 = q ∧ ¬ x.2 = 0) ∧ ¬ 0 < x.2) := countP_split _ _ m
  have hpos : m.countP (fun x => (x.1 = q ∧ ¬ x.2 = 0) ∧ 0 < x.2) =
      m.countP (fun x => x.1 = q ∧ 0 < x.2) := by
    apply countP_congr'
    intro x
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.ne'⟩, h3⟩
  have hneg : m.countP (fun x => (x.1 = q ∧ ¬ x.2 = 0) ∧ ¬ 0 < x.2) =
      m.countP (fun x => x.1 = q ∧ x.2 < 0) := by
    apply countP_congr'
    intro x
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, lt_of_le_of_ne (not_lt.mp h3) h2⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.ne⟩, not_lt.mpr (le_of_lt h3)⟩
  -- the involution exchanges positive and negative shifts of `q`
  have hswap : m.countP (fun x => x.1 = q ∧ x.2 < 0) =
      m.countP (fun x => x.1 = q ∧ 0 < x.2) := by
    calc m.countP (fun x => x.1 = q ∧ x.2 < 0)
        = (m.map (bar dual)).countP (fun x => x.1 = q ∧ x.2 < 0) := by rw [hm]
      _ = m.countP (fun x => (bar dual x).1 = q ∧ (bar dual x).2 < 0) :=
          countP_map' _ _ _
      _ = m.countP (fun x => x.1 = q ∧ 0 < x.2) := by
          apply countP_congr'
          intro x
          show dual x.1 = q ∧ -x.2 < 0 ↔ x.1 = q ∧ 0 < x.2
          rw [neg_lt_zero]
          constructor
          · rintro ⟨h1, h3⟩
            refine ⟨?_, h3⟩
            rw [← hdual x.1, h1, hq]
          · rintro ⟨h1, h3⟩
            exact ⟨by rw [h1, hq], h3⟩
  omega

/-- **Pinned factor.** Along a family of `bar`-invariant factorisations whose type (multiset of
primitives) is constant, a self-dual primitive `q` occurring at shift `0` with odd multiplicity
at one parameter occurs at shift `0` at every parameter. -/
theorem pinned_of_type_const {T : Type*} (dual : P → P) (hdual : ∀ p, dual (dual p) = p)
    (m : T → Multiset (P × ℝ)) (hsd : ∀ τ, (m τ).map (bar dual) = m τ)
    (htype : ∀ τ τ', (m τ).map Prod.fst = (m τ').map Prod.fst) (q : P) (hq : dual q = q)
    (τ₀ : T) (hodd : (m τ₀).countP (fun x => x.1 = q ∧ x.2 = 0) % 2 = 1) (τ : T) :
    (q, 0) ∈ m τ := by
  have key : ∀ σ, (m σ).countP (fun x => x.1 = q) =
      ((m σ).map Prod.fst).countP (fun y => y = q) := fun σ =>
    (countP_map' Prod.fst (m σ) (fun y => y = q)).symm
  have hpar : (m τ).countP (fun x => x.1 = q ∧ x.2 = 0) % 2 = 1 := by
    rw [countP_zero_mod_two dual hdual q hq (m τ) (hsd τ), key, htype τ τ₀, ← key,
      ← countP_zero_mod_two dual hdual q hq (m τ₀) (hsd τ₀)]
    exact hodd
  have hpos : 0 < (m τ).countP (fun x => x.1 = q ∧ x.2 = 0) := by omega
  obtain ⟨x, hx, h1, h2⟩ := Multiset.countP_pos.mp hpos
  have : x = (q, 0) := Prod.ext h1 h2
  rw [← this]
  exact hx

/-- The central order of `∏ P_k(s + i t_k)` is the sum of the central orders of the factors;
with the pinned factor `(q, 0)` it splits off as a constant summand. -/
theorem centralOrder_split (ord : P × ℝ → ℕ) (m : Multiset (P × ℝ)) (q : P)
    (h : (q, 0) ∈ m) :
    (m.map ord).sum = ord (q, 0) + ((m.erase (q, 0)).map ord).sum := by
  calc (m.map ord).sum = (((q, 0) ::ₘ m.erase (q, 0)).map ord).sum := by
        rw [Multiset.cons_erase h]
    _ = ord (q, 0) + ((m.erase (q, 0)).map ord).sum := by
        rw [Multiset.map_cons, Multiset.sum_cons]

end Parity

/-! ## 3. Finiteness of types of bounded conductor -/

section Finite

variable {P : Type*}

theorem two_pow_card_le_prod (s : Multiset ℕ) (h : ∀ x ∈ s, 2 ≤ x) :
    2 ^ Multiset.card s ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, Multiset.prod_cons, pow_succ]
    have ha : 2 ≤ a := h a (Multiset.mem_cons.mpr (Or.inl rfl))
    have hs : 2 ^ Multiset.card s ≤ s.prod :=
      ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    calc 2 ^ Multiset.card s * 2 ≤ s.prod * a := Nat.mul_le_mul hs ha
      _ = a * s.prod := Nat.mul_comm _ _

theorem le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk : 0 < 2 ^ k := pow_pos (by norm_num) k
    rw [pow_succ]
    omega

theorem le_prod_of_mem (s : Multiset ℕ) (h : ∀ x ∈ s, 2 ≤ x) {a : ℕ} (ha : a ∈ s) :
    a ≤ s.prod := by
  have hpos : 0 < s.prod := by
    have h0 : (0 : ℕ) ∉ s := fun h0 => by have := h 0 h0; omega
    exact Nat.pos_of_ne_zero fun hz => h0 (Multiset.prod_eq_zero_iff.mp hz)
  exact Nat.le_of_dvd hpos (Multiset.dvd_prod ha)

/-- If every primitive has conductor `≥ 2` and only finitely many primitives have conductor
`≤ B` for each `B`, then only finitely many types (multisets of primitives) have conductor
product `≤ B`. -/
theorem finite_prod_le (cond : P → ℕ) (h2 : ∀ p, 2 ≤ cond p)
    (hfin : ∀ B : ℕ, {p : P | cond p ≤ B}.Finite) (B : ℕ) :
    {c : Multiset P | (c.map cond).prod ≤ B}.Finite := by
  classical
  set A : Finset P := (hfin B).toFinset with hA
  apply (Multiset.finite_toSet (Multiset.powerset (B • A.val))).subset
  intro c hc
  simp only [Set.mem_ofPred_eq] at hc ⊢
  rw [Multiset.mem_powerset, Multiset.le_iff_count]
  have hall : ∀ x ∈ c.map cond, 2 ≤ x := by
    intro x hx
    obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp hx
    exact h2 p
  have hcard : Multiset.card c ≤ B := by
    have h1 := two_pow_card_le_prod (c.map cond) hall
    rw [Multiset.card_map] at h1
    have h3 := le_two_pow (Multiset.card c)
    omega
  intro a
  by_cases ha : a ∈ c
  · have haA : a ∈ A := by
      rw [hA, Set.Finite.mem_toFinset]
      exact le_trans (le_prod_of_mem _ hall (Multiset.mem_map_of_mem cond ha)) hc
    rw [Multiset.count_nsmul, Multiset.count_eq_one_of_mem A.nodup (Finset.mem_val.mpr haA),
      mul_one]
    exact le_trans (Multiset.count_le_card a c) hcard
  · rw [Multiset.count_eq_zero.mpr ha]
    exact Nat.zero_le _

end Finite

/-! ## 4. Abstract Selberg-class data and regular families -/

/-- Abstract data standing for the Selberg class over `ℚ`, normalised with the centre at
`s = 1/2` (so `L(E, s + 1/2)` is an element). The fields record **known** properties, not
formalised and not checked by Lean against the real Selberg class:
* `realize m = ∏_{(P,t) ∈ m} P(s + i t)`; `realize_surj`: every element is a product of shifted
  normalised primitives (existence of a factorisation, Conrey–Ghosh, Duke Math. J. 72 (1993),
  Cor. 3.3, from `d_F ≥ 1` for `F ≠ 1`, Thm. 3.1; normalising a primitive by its internal shift
  `θ_P = Im ξ_P = 0`, which changes by `d·t` under `s ↦ s + i t`).
* `conj_realize`: `F̄(s) = conj F(conj s)` is multiplicative and sends `P(s + i t)` to
  `P̄(s - i t)`.
* `cond p ≥ 2`: `cond p` is the integer part of the analytic conductor of `p` at the centre
  (`≥ 3^{d_p} ≥ 3` with the Iwaniec–Sarnak normalisation, `d_p ≥ 1`; recalled, not re-checked).
-/
structure SelbergData where
  /-- Elements of the Selberg class. -/
  S : Type
  /-- Normalised primitive elements (internal shift `θ = 0`). -/
  P : Type
  [decEq : DecidableEq P]
  /-- `P ↦ P̄`. -/
  dual : P → P
  dual_dual : ∀ p, dual (dual p) = p
  /-- `F ↦ F̄`. -/
  conj : S → S
  /-- `m ↦ ∏_{(P,t) ∈ m} P(s + i t)`. -/
  realize : Multiset (P × ℝ) → S
  realize_surj : Function.Surjective realize
  conj_realize : ∀ m, conj (realize m) = realize (m.map (bar dual))
  /-- Integer part of the analytic conductor at the centre. -/
  cond : P → ℕ
  two_le_cond : ∀ p, 2 ≤ cond p

attribute [instance] SelbergData.decEq

/-- A **regular continuous family** in the Selberg class, parametrised by `T`: elements `F τ`
with chosen factorisations `fac τ` such that
* `type_closed`: the set of parameters where the type (multiset of primitives) is a given one is
  closed. This is what continuity of the Dirichlet coefficients gives once the shifts are locally
  bounded and factorisations are unique (desk argument, log/X.md X141: a limit of
  `∏ P_k(s + i t_k^{(n)})` with bounded `t^{(n)}` is `∏ P_k(s + i t_k^*)` coefficientwise). It
  is part of the definition here, not derived in Lean.
* `cond_locBdd`: the analytic conductor at the centre is locally bounded along the family. Since
  the analytic conductor of a product is the product of those of the factors, and a shift only
  increases it (`C(P(· + i t)) ≍ C(P)(1 + |t|)^{d_P}`), this bounds the conductor product of
  the type.
-/
structure RegularFamily (D : SelbergData) (T : Type*) [TopologicalSpace T] where
  F : T → D.S
  fac : T → Multiset (D.P × ℝ)
  realize_fac : ∀ τ, D.realize (fac τ) = F τ
  type_closed : ∀ c : Multiset D.P, IsClosed ((fun τ => (fac τ).map Prod.fst) ⁻¹' {c})
  cond_locBdd : ∀ τ, ∃ U ∈ 𝓝 τ, ∃ B : ℕ,
    ∀ σ ∈ U, (((fac σ).map Prod.fst).map D.cond).prod ≤ B

/-- Unique factorisation makes the factorisation of a self-dual element `bar`-invariant. -/
theorem fac_selfDual {D : SelbergData} (hinj : Function.Injective D.realize)
    {m : Multiset (D.P × ℝ)} (hsd : D.conj (D.realize m) = D.realize m) :
    m.map (bar D.dual) = m :=
  hinj (by rw [← D.conj_realize]; exact hsd)

/-- Finiteness of primitives of bounded conductor makes the type map of a regular family
locally finite. -/
theorem type_locallyFinite {D : SelbergData} (hfin : ∀ B : ℕ, {p : D.P | D.cond p ≤ B}.Finite)
    {T : Type*} [TopologicalSpace T] (fam : RegularFamily D T) :
    LocallyFinite fun c : Multiset D.P => (fun τ => (fam.fac τ).map Prod.fst) ⁻¹' {c} := by
  intro τ
  obtain ⟨U, hU, B, hB⟩ := fam.cond_locBdd τ
  refine ⟨U, hU, (finite_prod_le D.cond D.two_le_cond hfin B).subset ?_⟩
  rintro c ⟨σ, hσc, hσU⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hσc
  simp only [Set.mem_ofPred_eq]
  rw [← hσc]
  exact hB σ hσU

/-- Unconditional form of the X-09 statement: under unique factorisation and finiteness given as
plain hypotheses (the experimental zone states them as conjectures), the pinned factor persists
along every regular family over a preconnected space. -/
theorem pinned_of_injective_finite (D : SelbergData) (hinj : Function.Injective D.realize)
    (hfin : ∀ B : ℕ, {p : D.P | D.cond p ≤ B}.Finite) {T : Type*} [TopologicalSpace T]
    [PreconnectedSpace T] (fam : RegularFamily D T) (hsd : ∀ τ, D.conj (fam.F τ) = fam.F τ)
    (q : D.P) (hq : D.dual q = q) (τ₀ : T)
    (hodd : (fam.fac τ₀).countP (fun x => x.1 = q ∧ x.2 = 0) % 2 = 1) (τ : T) :
    (q, 0) ∈ fam.fac τ := by
  have hsd' : ∀ σ, (fam.fac σ).map (bar D.dual) = fam.fac σ := fun σ =>
    fac_selfDual hinj (by rw [fam.realize_fac]; exact hsd σ)
  have htype : ∀ σ σ', (fam.fac σ).map Prod.fst = (fam.fac σ').map Prod.fst := fun σ σ' =>
    eq_of_isClosed_locallyFinite_fibers (fun τ => (fam.fac τ).map Prod.fst) fam.type_closed
      (type_locallyFinite hfin fam) σ' σ
  exact pinned_of_type_const D.dual D.dual_dual fam.fac hsd' htype q hq τ₀ hodd τ

/-! ## 5. Neither hypothesis can be dropped (models) -/

/-- A model with a continuum of self-dual primitives (`P = ℝ`, all of conductor `2`): unique
factorisation holds (`realize = id`), but finiteness fails. -/
noncomputable def continuumModel : SelbergData where
  S := Multiset (ℝ × ℝ)
  P := ℝ
  dual := id
  dual_dual := fun _ => rfl
  conj := fun m => m.map (bar id)
  realize := id
  realize_surj := Function.surjective_id
  conj_realize := fun _ => rfl
  cond := fun _ => 2
  two_le_cond := fun _ => le_refl 2

/-- The family `τ ↦ P_τ(s)` (one primitive, moving) in `continuumModel`. -/
noncomputable def movingFamily : RegularFamily continuumModel ℝ where
  F := fun τ => ({(τ, 0)} : Multiset (ℝ × ℝ))
  fac := fun τ => ({(τ, 0)} : Multiset (ℝ × ℝ))
  realize_fac := fun _ => rfl
  type_closed := by
    intro c
    apply Set.Subsingleton.isClosed
    intro x hx y hy
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx hy
    have : ({x} : Multiset ℝ) = {y} := hx.trans hy.symm
    exact Multiset.singleton_inj.mp this
  cond_locBdd := by
    intro τ
    refine ⟨Set.univ, Filter.univ_mem, 2, fun σ _ => ?_⟩
    show ((({(σ, 0)} : Multiset (ℝ × ℝ)).map Prod.fst).map (fun _ : ℝ => (2 : ℕ))).prod ≤ 2
    simp

open Classical in
/-- Without finiteness the pinned factor can move: in `continuumModel`, the self-dual family
`τ ↦ P_τ` has `(0, 0)` at `τ = 0` (odd multiplicity) but not at `τ = 1`. -/
theorem pin_fails_without_finiteness :
    Function.Injective continuumModel.realize ∧
    (∀ τ, continuumModel.conj (movingFamily.F τ) = movingFamily.F τ) ∧
    (movingFamily.fac 0).countP (fun x => x.1 = (0 : ℝ) ∧ x.2 = 0) % 2 = 1 ∧
    ((0 : ℝ), (0 : ℝ)) ∉ movingFamily.fac 1 := by
  refine ⟨Function.injective_id, fun τ => ?_, ?_, ?_⟩
  · show ({(τ, 0)} : Multiset (ℝ × ℝ)).map (bar id) = {(τ, 0)}
    simp [bar]
  · show (((0 : ℝ), (0 : ℝ)) ::ₘ (0 : Multiset (ℝ × ℝ))).countP
      (fun x => x.1 = (0 : ℝ) ∧ x.2 = 0) % 2 = 1
    rw [Multiset.countP_cons, Multiset.countP_zero]
    simp
  · show ((0 : ℝ), (0 : ℝ)) ∉ (((1 : ℝ), (0 : ℝ)) ::ₘ (0 : Multiset (ℝ × ℝ)))
    simp

/-- A model with one self-dual primitive in which factorisations are not unique (every
factorisation realises the same element): finiteness holds, unique factorisation fails. -/
noncomputable def collapsedModel : SelbergData where
  S := Unit
  P := Unit
  dual := id
  dual_dual := fun _ => rfl
  conj := id
  realize := fun _ => ()
  realize_surj := fun _ => ⟨0, rfl⟩
  conj_realize := fun _ => rfl
  cond := fun _ => 2
  two_le_cond := fun _ => le_refl 2

/-- The family `τ ↦ P(s + i τ)` (one primitive, sliding) in `collapsedModel`. -/
noncomputable def slidingFamily : RegularFamily collapsedModel ℝ where
  F := fun _ => ()
  fac := fun τ => ({((), τ)} : Multiset (Unit × ℝ))
  realize_fac := fun _ => rfl
  type_closed := by
    intro c
    by_cases hc : c = ({()} : Multiset Unit)
    · subst hc
      convert isClosed_univ
      ext τ
      simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      exact Multiset.map_singleton Prod.fst ((), τ)
    · convert isClosed_empty
      ext τ
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun h => hc h.symm
  cond_locBdd := by
    intro τ
    refine ⟨Set.univ, Filter.univ_mem, 2, fun σ _ => ?_⟩
    show ((({((), σ)} : Multiset (Unit × ℝ)).map Prod.fst).map (fun _ : Unit => (2 : ℕ))).prod
      ≤ 2
    simp

open Classical in
/-- Without unique factorisation the pinned factor can slide off the centre: in
`collapsedModel` the family `τ ↦ P(s + i τ)` is "self-dual" (the conjugation is trivial on the
collapsed elements), finiteness holds, `(P, 0)` occurs at `τ = 0` but not at `τ = 1`. -/
theorem pin_fails_without_uniqueness :
    (∀ B : ℕ, {p : collapsedModel.P | collapsedModel.cond p ≤ B}.Finite) ∧
    (∀ τ, collapsedModel.conj (slidingFamily.F τ) = slidingFamily.F τ) ∧
    (slidingFamily.fac 0).countP (fun x => x.1 = () ∧ x.2 = 0) % 2 = 1 ∧
    ((), (0 : ℝ)) ∉ slidingFamily.fac 1 := by
  refine ⟨fun B => show {p : Unit | (2 : ℕ) ≤ B}.Finite from Set.toFinite _, fun τ => rfl,
    ?_, ?_⟩
  · rw [show slidingFamily.fac 0 =
        ((((), (0 : ℝ)) ::ₘ 0 : Multiset (collapsedModel.P × ℝ))) from rfl,
      Multiset.countP_cons, Multiset.countP_zero]
    simp
  · show ((), (0 : ℝ)) ∉ (((), (1 : ℝ)) ::ₘ (0 : Multiset (Unit × ℝ)))
    simp

end BsdB.SelbergPin
