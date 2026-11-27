import BSDTrackA.NFDescent
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Algebra.CubicDiscriminant

/-!
# The Mordell–Weil theorem over `ℚ`

**Theorem** (`BSDTrackA.mordellWeil_rat`). For every elliptic curve `E/ℚ` (any Weierstrass
equation over `ℚ` with nonzero discriminant), the group `E(ℚ)` is finitely generated.

Proof: let `L` be the splitting field of the 2-division polynomial `4x³ + b₂x² + 2b₄x + b₆`.
Over the number field `L` the curve has full rational 2-torsion, so `E(L)` is finitely generated
(`BSDTrackA.NF.mordellWeil`). The base change map `E(ℚ) → E(L)` is an injective group
homomorphism, and a subgroup of a finitely generated abelian group is finitely generated.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField

namespace BSDTrackA

/-- The 2-division cubic `4X³ + b₂X² + 2b₄X + b₆` of a Weierstrass curve. -/
def twoDivCubic {F : Type*} [Field F] (W : WeierstrassCurve F) : Cubic F :=
  ⟨4, W.b₂, 2 * W.b₄, W.b₆⟩

/-- An abelian group admitting an injective homomorphism into a finitely generated abelian group
is finitely generated. -/
theorem fg_of_injective {G H : Type*} [AddCommGroup G] [AddCommGroup H] (φ : G →+ H)
    (hφ : Function.Injective φ) [hH : AddGroup.FG H] : AddGroup.FG G := by
  have : Module.Finite ℤ H := Module.Finite.iff_addGroup_fg.2 hH
  exact Module.Finite.iff_addGroup_fg.1 (Module.Finite.of_injective φ.toIntLinearMap hφ)

/-- If the 2-division cubic of an elliptic curve `W/F` has roots `e₁, e₂, e₃` over an extension
`L`, then `W/L` satisfies `IsRoots` with distinct roots. -/
lemma isRoots_baseChange {F L : Type*} [Field F] [Field L] [Algebra F L] [CharZero F] [CharZero L]
    (W : WeierstrassCurve F) {e₁ e₂ e₃ : L}
    (h3 : (Cubic.map (algebraMap F L) (twoDivCubic W)).roots = {e₁, e₂, e₃}) :
    IsRoots (W.baseChange L) e₁ e₂ e₃ := by
  have ha : (twoDivCubic W).a ≠ 0 := by simp [twoDivCubic]
  have hb := Cubic.b_eq_three_roots ha h3
  have hc := Cubic.c_eq_three_roots ha h3
  have hd := Cubic.d_eq_three_roots ha h3
  simp only [twoDivCubic, map_ofNat, map_mul] at hb hc hd
  refine ⟨?_, ?_, ?_⟩
  · rw [WeierstrassCurve.baseChange, map_b₂, hb]; ring
  · rw [WeierstrassCurve.baseChange, map_b₄]
    have h2 : (2 : L) ≠ 0 := two_ne_zero
    apply mul_left_cancel₀ h2
    linear_combination hc
  · rw [WeierstrassCurve.baseChange, map_b₆, hd]; ring

/-- **Mordell–Weil theorem over `ℚ`.** For every elliptic curve `W/ℚ`, the group of rational
points `W(ℚ)` is finitely generated. -/
theorem mordellWeil_rat (W : WeierstrassCurve ℚ) [hW : W.IsElliptic] :
    AddGroup.FG W.toAffine.Point := by
  classical
  let P := twoDivCubic W
  let L := SplittingField P.toPoly
  have : NumberField L := ⟨⟩
  have ha : P.a ≠ 0 := by simp [P, twoDivCubic]
  obtain ⟨e₁, e₂, e₃, h3⟩ :=
    (Cubic.splits_iff_roots_eq_three (φ := algebraMap ℚ L) ha).1 (SplittingField.splits _)
  have hR : IsRoots (W.baseChange L) e₁ e₂ e₃ := isRoots_baseChange W h3
  have hΔ : (W.baseChange L).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, map_Δ]
    exact (_root_.map_ne_zero _).2 hW.isUnit.ne_zero
  rw [hR.Δ_eq two_ne_zero] at hΔ
  have hD : (e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃) ≠ 0 := fun h0 => hΔ (by rw [h0]; ring)
  have h₁₂ : e₁ ≠ e₂ := fun h => hD (by rw [h]; ring)
  have h₁₃ : e₁ ≠ e₃ := fun h => hD (by rw [h]; ring)
  have h₂₃ : e₂ ≠ e₃ := fun h => hD (by rw [h]; ring)
  have hL : AddGroup.FG (W.baseChange L).toAffine.Point := NF.mordellWeil hR h₁₂ h₁₃ h₂₃
  have : AddGroup.FG (W.baseChange ℚ).toAffine.Point :=
    fg_of_injective (Point.map (W' := W) (Algebra.ofId ℚ L)) (Point.map_injective _)
  exact this

end BSDTrackA

namespace BSDTrackA

/-- **Mordell–Weil theorem over number fields.** For every number field `K` and every elliptic
curve `W/K`, the group `W(K)` is finitely generated. -/
theorem mordellWeil_numberField {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (W : WeierstrassCurve K) [hW : W.IsElliptic] : AddGroup.FG W.toAffine.Point := by
  classical
  let P := twoDivCubic W
  let L := SplittingField P.toPoly
  have : FiniteDimensional ℚ L := Module.Finite.trans K L
  have : NumberField L := ⟨⟩
  have ha : P.a ≠ 0 := by simp [P, twoDivCubic]
  obtain ⟨e₁, e₂, e₃, h3⟩ :=
    (Cubic.splits_iff_roots_eq_three (φ := algebraMap K L) ha).1 (SplittingField.splits _)
  have hR : IsRoots (W.baseChange L) e₁ e₂ e₃ := isRoots_baseChange W h3
  have hΔ : (W.baseChange L).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, map_Δ]
    exact (_root_.map_ne_zero _).2 hW.isUnit.ne_zero
  rw [hR.Δ_eq two_ne_zero] at hΔ
  have hD : (e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃) ≠ 0 := fun h0 => hΔ (by rw [h0]; ring)
  have h₁₂ : e₁ ≠ e₂ := fun h => hD (by rw [h]; ring)
  have h₁₃ : e₁ ≠ e₃ := fun h => hD (by rw [h]; ring)
  have h₂₃ : e₂ ≠ e₃ := fun h => hD (by rw [h]; ring)
  have hL : AddGroup.FG (W.baseChange L).toAffine.Point := NF.mordellWeil hR h₁₂ h₁₃ h₂₃
  have : AddGroup.FG (W.baseChange K).toAffine.Point :=
    fg_of_injective (Point.map (W' := W) (Algebra.ofId K L)) (Point.map_injective _)
  exact this

end BSDTrackA
