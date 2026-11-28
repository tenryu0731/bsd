import BsdB.SelTest
import Mathlib.RingTheory.Int.Basic

/-!
# Distinct squarefree integers have distinct square classes in `ℚ`
-/

open BSDTrackA

namespace BsdB.SqfreeInj

lemma eq_one_or_neg_one_of_sq {a s : ℤ} (ha : Squarefree a) (h : a = s ^ 2 ∨ a = -s ^ 2) :
    a = 1 ∨ a = -1 := by
  have hs : IsUnit s := ha s (by rcases h with rfl | rfl <;> simp [sq])
  rcases Int.isUnit_iff.1 hs with rfl | rfl <;> rcases h with rfl | rfl <;> simp

theorem eq_of_mul_eq_sq {a b m : ℤ} (ha : Squarefree a) (hb : Squarefree b)
    (h : a * b = m ^ 2) : a = b := by
  have ha0 : a ≠ 0 := by rintro rfl; exact not_squarefree_zero ha
  have hg : 0 < Int.gcd a b := Int.gcd_pos_of_ne_zero_left _ ha0
  obtain ⟨g, a', b', hg0, hab, rfl, rfl⟩ := Int.exists_gcd_one' hg
  have hgz : (g : ℤ) ≠ 0 := by exact_mod_cast hg0.ne'
  have hdvd : (g : ℤ) ^ 2 ∣ m ^ 2 := ⟨a' * b', by rw [← h]; ring⟩
  obtain ⟨k, rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).1 hdvd
  have hk : a' * b' = k ^ 2 := by
    have : (g : ℤ) ^ 2 * (a' * b') = (g : ℤ) ^ 2 * k ^ 2 := by linear_combination h
    exact mul_left_cancel₀ (pow_ne_zero 2 hgz) this
  obtain ⟨s, hs⟩ := Int.sq_of_gcd_eq_one hab hk
  obtain ⟨t, ht⟩ := Int.sq_of_gcd_eq_one (by rw [Int.gcd_comm]; exact hab)
    (by rw [mul_comm]; exact hk)
  have ha' := eq_one_or_neg_one_of_sq (ha.of_mul_left) hs
  have hb' := eq_one_or_neg_one_of_sq (hb.of_mul_left) ht
  have hk0 : 0 ≤ a' * b' := by rw [hk]; positivity
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> first | rfl | norm_num at hk0

/-- **Distinct squarefree integers have distinct classes in `ℚˣ/(ℚˣ)²`.** -/
theorem eq_of_sqClass_eq {a b : ℤ} (ha : Squarefree a) (hb : Squarefree b)
    (h : sqClass (a : ℚ) = sqClass (b : ℚ)) : a = b := by
  have ha0 : a ≠ 0 := by rintro rfl; exact not_squarefree_zero ha
  have hb0 : b ≠ 0 := by rintro rfl; exact not_squarefree_zero hb
  have h1 := (SelTest.sqClass_int_eq_iff (F := ℚ) ha0 hb0).1 (by simpa using h)
  have hab : (((a * b : ℤ) : ℚ) : ℚ) ≠ 0 := by simpa using mul_ne_zero ha0 hb0
  obtain ⟨r, hr⟩ := (sqClass_eq_one_iff hab).1 h1
  obtain ⟨m, rfl⟩ := Rat.exists_int_of_sq_eq_int hr
  exact eq_of_mul_eq_sq ha hb (by exact_mod_cast hr.symm)

end BsdB.SqfreeInj
