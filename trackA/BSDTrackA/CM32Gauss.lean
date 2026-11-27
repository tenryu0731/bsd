import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.Data.ZMod.Basic

/-!
# Primary Gaussian integers

`α = a + bi` is *primary* if `α ≡ 1 (mod 2+2i)`, i.e. `(a, b) ≡ (1, 0)` or `(3, 2) (mod 4)`.
Every Gaussian integer of odd norm has exactly one primary associate, and primary elements are
closed under multiplication. These facts make `n ↦ ∑_{α primary, N α = n} α` multiplicative.
-/

open Zsqrtd

namespace BSDTrackA.CM32

/-- Residue pair mod 4 is `(1,0)` or `(3,2)`. -/
def PrimRes (a b : ZMod 4) : Prop := (a = 1 ∧ b = 0) ∨ (a = 3 ∧ b = 2)

instance : DecidableRel PrimRes := fun _ _ ↦ by unfold PrimRes; infer_instance

/-- `α ≡ 1 (mod 2 + 2i)`. -/
def Primary (α : GaussianInt) : Prop := PrimRes (α.re : ZMod 4) (α.im : ZMod 4)

instance : DecidablePred Primary := fun _ ↦ by unfold Primary; infer_instance

lemma GaussianInt.norm_eq (α : GaussianInt) : α.norm = α.re ^ 2 + α.im ^ 2 := by
  rw [Zsqrtd.norm_def]; ring

lemma primary_one : Primary 1 := by decide

lemma primary_mul {α β : GaussianInt} (ha : Primary α) (hb : Primary β) : Primary (α * β) := by
  unfold Primary at *
  rw [Zsqrtd.re_mul, Zsqrtd.im_mul]
  push_cast
  generalize (α.re : ZMod 4) = a at *
  generalize (α.im : ZMod 4) = b at *
  generalize (β.re : ZMod 4) = c at *
  generalize (β.im : ZMod 4) = d at *
  revert a b c d
  decide

lemma primary_star {α : GaussianInt} (ha : Primary α) : Primary (star α) := by
  unfold Primary at *
  rw [Zsqrtd.re_star, Zsqrtd.im_star]
  push_cast
  generalize (α.re : ZMod 4) = a at *
  generalize (α.im : ZMod 4) = b at *
  revert a b
  decide

lemma intCast_zmod4 (n : ℤ) : (n : ZMod 4) = ((n % 4 : ℤ) : ZMod 4) := (ZMod.intCast_mod n 4).symm

lemma primary_iff_mod (α : GaussianInt) :
    Primary α ↔ α.re % 2 = 1 ∧ (α.re + α.im) % 4 = 1 := by
  unfold Primary PrimRes
  rw [intCast_zmod4 α.re, intCast_zmod4 α.im]
  have h1 := Int.emod_nonneg α.re (by norm_num : (4 : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos α.re (by norm_num : (0 : ℤ) < 4)
  have h3 := Int.emod_nonneg α.im (by norm_num : (4 : ℤ) ≠ 0)
  have h4 := Int.emod_lt_of_pos α.im (by norm_num : (0 : ℤ) < 4)
  have key : α.re % 2 = 1 ∧ (α.re + α.im) % 4 = 1 ↔
      (α.re % 4 = 1 ∧ α.im % 4 = 0) ∨ (α.re % 4 = 3 ∧ α.im % 4 = 2) := by omega
  rw [key]
  generalize α.re % 4 = r at *
  generalize α.im % 4 = s at *
  interval_cases r <;> interval_cases s <;> decide

/-- `p` itself is primary when `p ≡ 1 (mod 4)`. -/
lemma primary_natCast_of_mod_four_eq_one {p : ℕ} (hp : p % 4 = 1) : Primary (p : GaussianInt) := by
  rw [primary_iff_mod]
  simp only [Zsqrtd.re_natCast, Zsqrtd.im_natCast, add_zero]
  omega

/-- `-p` is primary when `p ≡ 3 (mod 4)`. -/
lemma primary_neg_natCast_of_mod_four_eq_three {p : ℕ} (hp : p % 4 = 3) :
    Primary (-(p : GaussianInt)) := by
  rw [primary_iff_mod]
  simp only [Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_natCast, Zsqrtd.im_natCast, neg_zero, add_zero]
  omega

lemma isUnit_iff_eq (u : GaussianInt) :
    IsUnit u ↔ u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
  rw [← Zsqrtd.norm_eq_one_iff, GaussianInt.norm_eq]
  constructor
  · intro h
    have h' : u.re ^ 2 + u.im ^ 2 = 1 := by
      have := Int.natAbs_eq (u.re ^ 2 + u.im ^ 2)
      rw [h] at this
      rcases this with h | h
      · exact_mod_cast h
      · push_cast at h; nlinarith [sq_nonneg u.re, sq_nonneg u.im]
    have hr : u.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg u.im]
    have hi : u.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg u.re]
    have hr' : -1 ≤ u.re ∧ u.re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have hi' : -1 ≤ u.im ∧ u.im ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have er : u.re = -1 ∨ u.re = 0 ∨ u.re = 1 := by omega
    have ei : u.im = -1 ∨ u.im = 0 ∨ u.im = 1 := by omega
    rcases er with er | er | er <;> rcases ei with ei | ei | ei <;>
      simp only [er, ei] at h' <;> norm_num at h' <;>
      simp [Zsqrtd.ext_iff, er, ei]
  · rintro (rfl | rfl | rfl | rfl) <;> decide

/-- If `α` and `u α` are both primary and `u` is a unit, then `u = 1`. -/
lemma eq_one_of_primary_unit_mul {u α : GaussianInt} (hu : IsUnit u) (ha : Primary α)
    (hua : Primary (u * α)) : u = 1 := by
  rcases (isUnit_iff_eq u).1 hu with rfl | rfl | rfl | rfl
  · rfl
  all_goals exfalso
  all_goals
    unfold Primary at ha hua
    rw [Zsqrtd.re_mul, Zsqrtd.im_mul] at hua
    simp only [Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_one, Zsqrtd.im_one] at hua
    push_cast at hua
    generalize (α.re : ZMod 4) = a at *
    generalize (α.im : ZMod 4) = b at *
    revert a b
    decide

/-- Associated primary elements are equal. -/
lemma eq_of_associated_primary {α β : GaussianInt} (h : Associated α β) (ha : Primary α)
    (hb : Primary β) : α = β := by
  obtain ⟨u, rfl⟩ := h
  rw [mul_comm] at hb
  rw [eq_one_of_primary_unit_mul u.isUnit ha hb, mul_one]

/-- Every Gaussian integer of odd norm has a primary associate. -/
lemma exists_primary_associated {α : GaussianInt} (hα : α.norm % 2 = 1) :
    ∃ u : GaussianInt, IsUnit u ∧ Primary (u * α) := by
  rw [GaussianInt.norm_eq] at hα
  have hodd : (α.re % 2 = 1 ∧ α.im % 2 = 0) ∨ (α.re % 2 = 0 ∧ α.im % 2 = 1) := by
    rcases Int.emod_two_eq_zero_or_one α.re with h | h <;>
    rcases Int.emod_two_eq_zero_or_one α.im with h' | h'
    · exfalso
      have : (α.re ^ 2 + α.im ^ 2) % 2 = 0 := by
        rw [Int.add_emod, pow_two, pow_two, Int.mul_emod, h, Int.mul_emod α.im, h']; norm_num
      omega
    · exact Or.inr ⟨h, h'⟩
    · exact Or.inl ⟨h, h'⟩
    · exfalso
      have : (α.re ^ 2 + α.im ^ 2) % 2 = 0 := by
        rw [Int.add_emod, pow_two, pow_two, Int.mul_emod, h, Int.mul_emod α.im, h']; norm_num
      omega
  have cand : ∀ u : GaussianInt, u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ → IsUnit u :=
    fun u hu ↦ (isUnit_iff_eq u).2 hu
  rcases hodd with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases h : (α.re + α.im) % 4 = 1
    · exact ⟨1, cand _ (Or.inl rfl), by rw [one_mul, primary_iff_mod]; exact ⟨h1, h⟩⟩
    · refine ⟨-1, cand _ (Or.inr (Or.inl rfl)), ?_⟩
      rw [primary_iff_mod]
      simp only [neg_mul, one_mul, Zsqrtd.re_neg, Zsqrtd.im_neg]
      omega
  · by_cases h : (-α.im + α.re) % 4 = 1
    · refine ⟨⟨0, 1⟩, cand _ (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
      rw [primary_iff_mod, Zsqrtd.re_mul, Zsqrtd.im_mul]
      simp only
      omega
    · refine ⟨⟨0, -1⟩, cand _ (Or.inr (Or.inr (Or.inr rfl))), ?_⟩
      rw [primary_iff_mod, Zsqrtd.re_mul, Zsqrtd.im_mul]
      simp only
      omega

end BSDTrackA.CM32
