import Mathlib.Algebra.Field.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The group `Fˣ / (Fˣ)²`

`SqClass F` is the quotient of the unit group of a field `F` by the subgroup of squares.
`sqClass a` is the class of `a : F` (with the junk value `1` at `a = 0`).
-/

namespace BSDTrackA

variable {F : Type*} [Field F]

/-- The square classes `Fˣ / (Fˣ)²` of a field `F`. -/
def SqClass (F : Type*) [Field F] : Type _ :=
  Fˣ ⧸ (powMonoidHom 2 : Fˣ →* Fˣ).range

noncomputable instance : CommGroup (SqClass F) :=
  QuotientGroup.Quotient.commGroup _

/-- The quotient map `Fˣ → Fˣ/(Fˣ)²`. -/
noncomputable def SqClass.mk : Fˣ →* SqClass F :=
  QuotientGroup.mk' (powMonoidHom 2 : Fˣ →* Fˣ).range

lemma SqClass.mk_surjective : Function.Surjective (SqClass.mk : Fˣ → SqClass F) :=
  QuotientGroup.mk'_surjective _

lemma SqClass.mk_eq_one_iff (u : Fˣ) : SqClass.mk u = 1 ↔ ∃ v : Fˣ, v ^ 2 = u :=
  QuotientGroup.eq_one_iff (N := (powMonoidHom 2 : Fˣ →* Fˣ).range) u

/-- The square class of an element of `F` (junk value `1` at `0`). -/
noncomputable def sqClass (a : F) : SqClass F :=
  haveI := Classical.dec (a = 0)
  if h : a = 0 then 1 else SqClass.mk (Units.mk0 a h)

lemma sqClass_of_ne {a : F} (h : a ≠ 0) : sqClass a = SqClass.mk (Units.mk0 a h) := by
  unfold sqClass; simp [h]

@[simp] lemma sqClass_zero : sqClass (0 : F) = 1 := by
  unfold sqClass; simp

lemma SqClass.mul_self (c : SqClass F) : c * c = 1 := by
  obtain ⟨u, rfl⟩ := SqClass.mk_surjective c
  rw [← map_mul, SqClass.mk_eq_one_iff]
  exact ⟨u, sq u⟩

lemma SqClass.inv_eq (c : SqClass F) : c⁻¹ = c :=
  inv_eq_of_mul_eq_one_left (SqClass.mul_self c)

lemma sqClass_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    sqClass (a * b) = sqClass a * sqClass b := by
  rw [sqClass_of_ne ha, sqClass_of_ne hb, sqClass_of_ne (mul_ne_zero ha hb), ← map_mul]
  congr 1
  ext
  simp

lemma sqClass_sq (a : F) : sqClass (a ^ 2) = 1 := by
  by_cases ha : a = 0
  · simp [ha]
  rw [sqClass_of_ne (pow_ne_zero 2 ha), SqClass.mk_eq_one_iff]
  exact ⟨Units.mk0 a ha, by ext; simp⟩

lemma sqClass_eq_one_iff {a : F} (ha : a ≠ 0) : sqClass a = 1 ↔ ∃ r : F, r ^ 2 = a := by
  rw [sqClass_of_ne ha, SqClass.mk_eq_one_iff]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨(u : F), ?_⟩
    have := congrArg Units.val hu
    simpa using this
  · rintro ⟨r, rfl⟩
    have hr : r ≠ 0 := by rintro rfl; simp at ha
    exact ⟨Units.mk0 r hr, by ext; simp⟩

lemma sqClass_mul_sq {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    sqClass (a * b ^ 2) = sqClass a := by
  rw [sqClass_mul ha (pow_ne_zero 2 hb), sqClass_sq, mul_one]

lemma sqClass_eq_of_mul_eq_sq {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (h : a * b = c ^ 2) :
    sqClass a = sqClass b := by
  have h1 : sqClass a * sqClass b = 1 := by rw [← sqClass_mul ha hb, h, sqClass_sq]
  calc sqClass a = sqClass a * (sqClass b * sqClass b) := by rw [SqClass.mul_self, mul_one]
    _ = (sqClass a * sqClass b) * sqClass b := by rw [mul_assoc]
    _ = sqClass b := by rw [h1, one_mul]

end BSDTrackA
