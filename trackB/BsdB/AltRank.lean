import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Parity of the rank of alternating and symmetric bilinear forms

* `even_finrank_range_of_alt`: an alternating bilinear form on a finite-dimensional space has even
  rank (`finrank (range B)`).
* `finrank_range_parity_of_char`: for a symmetric bilinear form `B` over `𝔽₂` with characteristic
  vector `c` (i.e. `B x x = B c x` for all `x`), `rank B ≡ B c c (mod 2)`.

These are the linear-algebra inputs for the Monsky-type parity of `Sel⁽²⁾(E_n)`.
-/

open Module LinearMap

namespace BsdB.AltRank

variable {K : Type*} [Field K]

/-- The kernel of a bilinear form, as a submodule. -/
abbrev rad {V : Type*} [AddCommGroup V] [Module K V] (B : LinearMap.BilinForm K V) :
    Submodule K V := LinearMap.ker B

lemma skew {V : Type*} [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V}
    (hB : ∀ x, B x x = 0) (x y : V) : B x y = - B y x := by
  have h := hB (x + y)
  simp only [map_add, LinearMap.add_apply, hB x, hB y, zero_add, add_zero] at h
  linear_combination h

/-- Alternating forms have even rank, stated as: `finrank V - finrank (ker B)` is even. -/
theorem even_finrank_sub_ker_of_alt : ∀ (d : ℕ) (V : Type*) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (B : LinearMap.BilinForm K V), finrank K V = d → (∀ x, B x x = 0) →
    Even (finrank K V - finrank K (rad B)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro V _ _ _ B hd hB
  by_cases h0 : B = 0
  · subst h0
    have : rad (0 : LinearMap.BilinForm K V) = ⊤ := by ext; simp
    rw [this, finrank_top, Nat.sub_self]; exact ⟨0, rfl⟩
  -- find a hyperbolic pair
  obtain ⟨u, w, huw⟩ : ∃ u w, B u w ≠ 0 := by
    by_contra hc; push_neg at hc
    exact h0 (LinearMap.ext fun x => LinearMap.ext fun y => hc x y)
  set v := (B u w)⁻¹ • w with hv
  have huv : B u v = 1 := by rw [hv, map_smul, smul_eq_mul, inv_mul_cancel₀ huw]
  have hvu : B v u = -1 := by rw [skew hB, huv]
  -- the complement `H`
  set φ : V →ₗ[K] K × K := LinearMap.prod (B u) (B v) with hφ
  set H := LinearMap.ker φ with hH
  have hmemH : ∀ x, x ∈ H ↔ B u x = 0 ∧ B v x = 0 := by
    intro x; simp [hH, hφ]
  have hsurj : LinearMap.range φ = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨a, b⟩
    refine ⟨a • v - b • u, ?_⟩
    show (B u (a • v - b • u), B v (a • v - b • u)) = (a, b)
    simp only [map_sub, map_smul, smul_eq_mul, huv, hB, hvu,
      Prod.mk.injEq]
    constructor <;> ring
  have hdimH : finrank K H + 2 = finrank K V := by
    have := LinearMap.finrank_range_add_finrank_ker φ
    rw [hsurj, finrank_top, finrank_prod, finrank_self, ← hH] at this
    omega
  -- the restricted form
  set BH := B.restrict H with hBH
  have hBHalt : ∀ x, BH x x = 0 := fun x => hB x
  have hle : rad B ≤ H := by
    intro x hx
    rw [hmemH]
    have hx' : B x = 0 := hx
    constructor
    · rw [skew hB, hx']; simp
    · rw [skew hB, hx']; simp
  have hrad : rad BH = (rad B).comap H.subtype := by
    ext ⟨x, hx⟩
    simp only [Submodule.mem_comap, Submodule.subtype_apply]
    constructor
    · intro hxk
      have hk : ∀ y : H, B x y = 0 := fun y => by
        have : BH ⟨x, hx⟩ y = 0 := by rw [show BH ⟨x, hx⟩ = 0 from hxk]; rfl
        exact this
      show B x = 0
      ext y
      have hyH : y - (B u y) • v + (B v y) • u ∈ H := by
        rw [hmemH]
        simp only [map_add, map_sub, map_smul, smul_eq_mul, huv, hB, hvu]
        constructor <;> ring
      have hxu : B x u = 0 := by rw [skew hB, ((hmemH x).1 hx).1]; simp
      have hxv : B x v = 0 := by rw [skew hB, ((hmemH x).1 hx).2]; simp
      have := hk ⟨_, hyH⟩
      simp only [map_add, map_sub, map_smul, smul_eq_mul, hxu, hxv] at this
      simpa using this
    · intro hxk
      have hx' : B x = 0 := hxk
      show BH ⟨x, hx⟩ = 0
      ext y
      show B x y = 0
      rw [hx']; rfl
  have hdimrad : finrank K (rad BH) = finrank K (rad B) := by
    rw [hrad]; exact (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have hlt : finrank K H < d := by omega
  have := ih _ hlt H BH rfl hBHalt
  rw [hdimrad] at this
  have hle' : finrank K (rad B) ≤ finrank K H := by
    rw [← hdimrad]; exact Submodule.finrank_le _
  rw [← hdimH, show finrank K H + 2 - finrank K (rad B) = (finrank K H - finrank K (rad B)) + 2 by
    omega]
  exact this.add even_two

theorem even_finrank_sub_ker_alt {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hB : ∀ x, B x x = 0) :
    Even (finrank K V - finrank K (rad B)) :=
  even_finrank_sub_ker_of_alt _ V B rfl hB

lemma zmod2_add_mul_self (z : ZMod 2) : z + z * z = 0 := by
  fin_cases z <;> decide

/-- **Characteristic-vector parity.** For a symmetric bilinear form over `𝔽₂` with
`B x x = B c x` for all `x`: `finrank V - finrank (ker B)` is even iff `B c c = 0`. -/
theorem even_finrank_sub_ker_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (B : LinearMap.BilinForm (ZMod 2) V)
    (hsym : ∀ x y, B x y = B y x) (c : V) (hc : ∀ x, B x x = B c x) :
    Even (finrank (ZMod 2) V - finrank (ZMod 2) (rad B)) ↔ B c c = 0 := by
  set B' := B + LinearMap.BilinForm.linMulLin (B c) (B c) with hB'
  have hB'apply : ∀ x y, B' x y = B x y + B c x * B c y := fun x y => by
    simp [hB', LinearMap.BilinForm.linMulLin_apply]
  have halt : ∀ x, B' x x = 0 := fun x => by
    rw [hB'apply, hc]; exact zmod2_add_mul_self _
  have hev := even_finrank_sub_ker_alt B' halt
  have hmem : ∀ x, x ∈ rad B ↔ ∀ y, B x y = 0 := fun x => by
    show B x = 0 ↔ _
    exact ⟨fun h y => by rw [h]; rfl, fun h => LinearMap.ext h⟩
  have hmem' : ∀ x, x ∈ rad B' ↔ ∀ y, B' x y = 0 := fun x => by
    show B' x = 0 ↔ _
    exact ⟨fun h y => by rw [h]; rfl, fun h => LinearMap.ext h⟩
  have hleV : finrank (ZMod 2) (rad B) ≤ finrank (ZMod 2) V := Submodule.finrank_le _
  have hleV' : finrank (ZMod 2) (rad B') ≤ finrank (ZMod 2) V := Submodule.finrank_le _
  by_cases hcc : B c c = 0
  · -- the kernels agree
    have heq : rad B' = rad B := by
      ext x
      rw [hmem, hmem']
      constructor
      · intro h y
        have hxc : B c x = 0 := by
          have := h c
          rw [hB'apply, hsym x c, hcc, mul_zero, add_zero] at this
          exact this
        have := h y
        rwa [hB'apply, hxc, zero_mul, add_zero] at this
      · intro h y
        rw [hB'apply, hsym c x, h c, h y, zero_mul, add_zero]
    rw [heq] at hev
    exact ⟨fun _ => hcc, fun _ => hev⟩
  · have hcc1 : B c c = 1 := by
      have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
      exact this _ hcc
    -- `ker B' = ker B ⊔ span {c}`
    have hc0 : c ≠ 0 := by rintro rfl; simp at hcc
    have hsup : rad B' = rad B ⊔ (ZMod 2) ∙ c := by
      apply le_antisymm
      · intro x hx
        rw [hmem'] at hx
        have hxc : x - (B c x) • c ∈ rad B := by
          rw [hmem]; intro y
          have := hx y
          rw [hB'apply] at this
          rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
          have h2 : (2 : ZMod 2) = 0 := rfl
          linear_combination this - (B c x * B c y) * h2
        have : x = (x - (B c x) • c) + (B c x) • c := by abel
        rw [this]
        exact Submodule.add_mem_sup hxc (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self c))
      · apply sup_le
        · intro x hx
          rw [hmem] at hx
          rw [hmem']; intro y
          rw [hB'apply, hx y, hsym c x, hx c, zero_mul, add_zero]
        · rw [Submodule.span_singleton_le_iff_mem, hmem']
          intro y
          rw [hB'apply, hcc1, one_mul]
          have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
          exact h2 _
    have hinf : rad B ⊓ (ZMod 2) ∙ c = ⊥ := by
      rw [eq_bot_iff]
      intro x ⟨hx1, hx2⟩
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx2
      rw [SetLike.mem_coe, hmem] at hx1
      have := hx1 c
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hsym c c, hcc1, mul_one] at this
      rw [this, zero_smul]; exact Submodule.zero_mem _
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq (rad B) ((ZMod 2) ∙ c)
    rw [← hsup, hinf, finrank_bot, finrank_span_singleton hc0] at hdim
    have hd2 : finrank (ZMod 2) (rad B') = finrank (ZMod 2) (rad B) + 1 := by omega
    rw [hd2] at hev hleV'
    constructor
    · intro h
      exfalso
      have : finrank (ZMod 2) V - finrank (ZMod 2) (rad B) =
          (finrank (ZMod 2) V - (finrank (ZMod 2) (rad B) + 1)) + 1 := by omega
      rw [this] at h
      exact (Nat.not_even_iff_odd.2 hev.add_one) h
    · intro h; exact absurd h hcc

end BsdB.AltRank
