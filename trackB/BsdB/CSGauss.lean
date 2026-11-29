import BsdB.BFBilinear
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# B139: abelian arithmetic Chern–Simons — the Gauss sum of a quadratic refinement

Let `q : A → C` be a quadratic function on a finite abelian group with associated bilinear form
`β` (`q (x + y) = q x + q y + β x y`) and `ψ` an additive character.  The quadratic
("Chern–Simons") partition function `Z(q) = Σ_x ψ (q x)` satisfies

  `Z(q) · Z(-q) = |A| · Σ_{z ∈ rad β} ψ (q z)`,

and the radical sum is `|rad β|` if `ψ ∘ q` is trivial on the radical and `0` otherwise.
In the Poonen–Rains model (Selmer = intersection of two maximal isotropic subspaces), the
magnitude of such a sum is the size of the intersection and its phase carries the parity; the
BF version (`BFBilinear.Z_bilin`) is the case `q = 0` on a product.  (Methods log B139.)
-/

namespace BsdB.CSGauss

open Finset

variable {A C R : Type*} [AddCommGroup A] [Fintype A] [AddCommGroup C]
  [CommRing R] [IsDomain R]

/-- The quadratic (Chern–Simons) partition function. -/
def Zq (ψ : AddChar C R) (q : A → C) : R := ∑ x, ψ (q x)

/-- The radical of `β`, as a predicate (right slot). -/
def InRad (β : A →+ A →+ C) (z : A) : Prop := β.flip z = 0

theorem Zq_mul_Zq_neg (ψ : AddChar C R) (hψ : Function.Injective ψ) (q : A → C)
    (β : A →+ A →+ C) (hq : ∀ x y, q (x + y) = q x + q y + β x y) [DecidablePred (InRad β)] :
    Zq ψ q * Zq ψ (fun x => -q x) =
      (Fintype.card A : R) * ∑ z ∈ univ.filter (InRad β), ψ (q z) := by
  classical
  unfold Zq
  rw [Finset.sum_mul_sum]
  -- reindex x = y + z
  have h1 : ∀ y : A, ∑ x, ψ (q x) * ψ (-q y) = ∑ z, ψ (q z) * ψ (β y z) := by
    intro y
    refine (Fintype.sum_equiv (Equiv.addLeft y) _ _ fun z => ?_).symm
    simp only [Equiv.coe_addLeft]
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, hq, add_comm (q y) (q z)]
    congr 1; abel
  rw [Finset.sum_comm]
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have h2 : ∀ z : A, ∑ y, ψ (β y z) = if InRad β z then (Fintype.card A : R) else 0 := by
    intro z
    have := AddChar.sum_eq_ite (BsdB.BFPartition.bilinChar β.flip ψ z)
    have hz := BsdB.BFPartition.bilinChar_eq_zero_iff β.flip ψ hψ z
    simp only [BsdB.BFPartition.bilinChar, AddChar.compAddMonoidHom_apply,
      AddMonoidHom.flip_apply] at this hz
    rw [this]
    exact if_congr hz rfl rfl
  simp_rw [h2, mul_ite, mul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.mul_sum, mul_comm]

omit [Fintype A] in
lemma inRad_add (β : A →+ A →+ C) {w z : A} (hw : InRad β w) (hz : InRad β z) :
    InRad β (w + z) := by
  unfold InRad at *; rw [map_add, hw, hz, add_zero]

omit [Fintype A] in
lemma inRad_iff_add (β : A →+ A →+ C) {z : A} (hz : InRad β z) (w : A) :
    InRad β (w + z) ↔ InRad β w := by
  unfold InRad at *; rw [map_add, hz, add_zero]

omit [IsDomain R] in
/-- The radical Gauss sum is invariant under translation by the radical, up to `ψ (q z)`. -/
theorem radSum_eq_mul (ψ : AddChar C R) (q : A → C) (β : A →+ A →+ C)
    (hq : ∀ x y, q (x + y) = q x + q y + β x y) [DecidablePred (InRad β)]
    {z : A} (hz : InRad β z) :
    ∑ w ∈ univ.filter (InRad β), ψ (q w) =
      ψ (q z) * ∑ w ∈ univ.filter (InRad β), ψ (q w) := by
  rw [Finset.sum_filter, Finset.mul_sum]
  have hbz : ∀ w, β w z = 0 := fun w => by
    have := congrArg (fun f : A →+ C => f w) hz
    simpa [InRad] using this
  refine (Fintype.sum_equiv (Equiv.addRight z) _ _ fun w => ?_).symm
  by_cases h : InRad β w
  · simp only [Equiv.coe_addRight, inRad_iff_add β hz w, h, ↓reduceIte, hq, hbz, add_zero,
      AddChar.map_add_eq_mul, mul_comm]
  · simp only [Equiv.coe_addRight, inRad_iff_add β hz w, h, ↓reduceIte, mul_zero]

/-- If `ψ ∘ q` is non-trivial on the radical, the Chern–Simons sums annihilate each other. -/
theorem Zq_mul_Zq_neg_eq_zero (ψ : AddChar C R) (hψ : Function.Injective ψ) (q : A → C)
    (β : A →+ A →+ C) (hq : ∀ x y, q (x + y) = q x + q y + β x y) [DecidablePred (InRad β)]
    {z : A} (hz : InRad β z) (hqz : ψ (q z) ≠ 1) :
    Zq ψ q * Zq ψ (fun x => -q x) = 0 := by
  rw [Zq_mul_Zq_neg ψ hψ q β hq]
  have h := radSum_eq_mul ψ q β hq hz
  have : (1 - ψ (q z)) * ∑ w ∈ univ.filter (InRad β), ψ (q w) = 0 := by
    rw [sub_mul, one_mul, ← h, sub_self]
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd (sub_eq_zero.mp h0).symm hqz
  · rw [h0, mul_zero]

/-- If `ψ ∘ q` is trivial on the radical, `Z(q) Z(-q) = |A| · |rad β|`. -/
theorem Zq_mul_Zq_neg_eq_card (ψ : AddChar C R) (hψ : Function.Injective ψ) (q : A → C)
    (β : A →+ A →+ C) (hq : ∀ x y, q (x + y) = q x + q y + β x y) [DecidablePred (InRad β)]
    (htriv : ∀ z, InRad β z → ψ (q z) = 1) :
    Zq ψ q * Zq ψ (fun x => -q x) =
      (Fintype.card A : R) * ((univ.filter (InRad β)).card : R) := by
  rw [Zq_mul_Zq_neg ψ hψ q β hq, Finset.sum_congr rfl fun z hz => htriv z (by simpa using hz),
    Finset.sum_const, nsmul_eq_mul, mul_one]

end BsdB.CSGauss
