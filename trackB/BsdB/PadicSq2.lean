import BsdB.PadicSq
import BsdB.Selmer2
import BsdB.GoodPrime
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Square classes in `ℚ_[2]`

* `PadicSq2.sqClass_eq_of_val`: if `v(x - y) ≥ v(y) + 3` then `x, y` have the same square class
  (a `2`-adic unit `≡ 1 mod 8` is a square).
* `PadicSq2.val_sub_pos`: two `2`-adic units differ by an element of positive valuation.
-/

open Polynomial BSDTrackA

namespace BsdB.PadicSq2

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

lemma norm_two_int : ‖(2 : ℤ_[2])‖ = 1 / 2 := by
  have h := PadicInt.norm_p (p := 2)
  have e : ((2 : ℕ) : ℤ_[2]) = 2 := by norm_num
  rw [e] at h
  rw [h]; norm_num

/-- A `2`-adic integer `≡ 1 mod 8` is a square. -/
lemma exists_sq_of_norm_sub_one_lt {u : ℤ_[2]} (hu : ‖u - 1‖ < 1 / 4) :
    ∃ z : ℤ_[2], z ^ 2 = u := by
  have hnorm : ‖(X ^ 2 - C u : ℤ_[2][X]).aeval (1 : ℤ_[2])‖ <
      ‖(Polynomial.derivative (X ^ 2 - C u : ℤ_[2][X])).aeval (1 : ℤ_[2])‖ ^ 2 := by
    have e1 : aeval (1 : ℤ_[2]) (X ^ 2 - C u) = 1 - u := by simp
    have e2 : aeval (1 : ℤ_[2]) (Polynomial.derivative (X ^ 2 - C u)) = 2 := by
      simp; norm_num
    rw [e1, e2, norm_two_int, norm_sub_rev]
    norm_num; linarith
  obtain ⟨z, hz, -⟩ := hensels_lemma hnorm
  refine ⟨z, ?_⟩
  simp only [map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at hz
  exact sub_eq_zero.1 hz

lemma sqClass_eq_of_norm_sub_lt {x y : ℚ_[2]} (hxy : ‖x - y‖ < ‖y‖ / 4) :
    sqClass x = sqClass y := by
  have hy : y ≠ 0 := by
    rintro rfl; simp at hxy; exact absurd hxy (not_lt.2 (norm_nonneg _))
  have hypos : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hq : ‖x / y - 1‖ < 1 / 4 := by
    rw [show x / y - 1 = (x - y) / y by field_simp, norm_div, div_lt_iff₀ hypos]
    linarith
  have hle : ‖x / y‖ ≤ 1 := by
    have hmax := Padic.nonarchimedean (x / y - 1) 1
    rw [norm_one, show x / y - 1 + 1 = x / y by ring] at hmax
    exact le_trans hmax (max_le (by linarith) le_rfl)
  set u : ℤ_[2] := ⟨x / y, (PadicInt.mem_subring_iff 2).2 hle⟩
  have hu : ‖u - 1‖ < 1 / 4 := by
    rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_one]
    exact hq
  obtain ⟨z, hz⟩ := exists_sq_of_norm_sub_one_lt hu
  have hz' : ((z : ℚ_[2])) ^ 2 = x / y := by
    have := congrArg (fun w : ℤ_[2] => (w : ℚ_[2])) hz
    simpa [u] using this
  have hz0 : (z : ℚ_[2]) ≠ 0 := by
    intro h0
    rw [h0] at hz'
    have hx : x = 0 := by
      have : x / y = 0 := by rw [← hz']; ring
      rcases div_eq_zero_iff.1 this with h | h
      · exact h
      · exact absurd h hy
    rw [hx, zero_sub, norm_neg] at hxy
    linarith
  have : x = y * (z : ℚ_[2]) ^ 2 := by rw [hz']; field_simp
  rw [this, sqClass_mul_sq hy hz0]

/-- Valuation form: `v(x - y) ≥ v(y) + 3` forces equal square classes. -/
lemma sqClass_eq_of_val {x y : ℚ_[2]} (hy : y ≠ 0)
    (h : x = y ∨ y.valuation + 3 ≤ (x - y).valuation) : sqClass x = sqClass y := by
  rcases h with rfl | h
  · rfl
  by_cases hxy : x - y = 0
  · rw [sub_eq_zero.1 hxy]
  apply sqClass_eq_of_norm_sub_lt
  rw [Padic.norm_eq_zpow_neg_valuation hxy, Padic.norm_eq_zpow_neg_valuation hy]
  have h2 : (2 : ℝ) ^ (-(x - y).valuation) ≤ (2 : ℝ) ^ (-(y.valuation + 3)) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h3 : (2 : ℝ) ^ (-(y.valuation + 3)) = (2 : ℝ) ^ (-y.valuation) / 8 := by
    rw [neg_add, zpow_add₀ (by norm_num)]; norm_num; ring
  have h4 : 0 < (2 : ℝ) ^ (-y.valuation) := by positivity
  push_cast
  linarith

/-- Two `2`-adic units (valuation `0`) differ by an element of positive valuation. -/
lemma val_sub_pos {a b : ℚ_[2]} (ha : a.valuation = 0) (hb : b.valuation = 0) (ha0 : a ≠ 0)
    (hb0 : b ≠ 0) (hab : a ≠ b) : 0 < (a - b).valuation := by
  have hna : ‖a‖ = 1 := by rw [Padic.norm_eq_zpow_neg_valuation ha0, ha]; simp
  have hnb : ‖b‖ = 1 := by rw [Padic.norm_eq_zpow_neg_valuation hb0, hb]; simp
  set A : ℤ_[2] := ⟨a, (PadicInt.mem_subring_iff 2).2 hna.le⟩
  set B : ℤ_[2] := ⟨b, (PadicInt.mem_subring_iff 2).2 hnb.le⟩
  have hA : PadicInt.toZMod A ≠ 0 := (GoodPrime.norm_eq_one_iff_toZMod_ne_zero A).1 hna
  have hB : PadicInt.toZMod B ≠ 0 := (GoodPrime.norm_eq_one_iff_toZMod_ne_zero B).1 hnb
  have h1 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  have hAB : PadicInt.toZMod (A - B) = 0 := by rw [map_sub, h1 _ hA, h1 _ hB, sub_self]
  have hlt : ‖A - B‖ < 1 := (GoodPrime.toZMod_eq_zero_iff _).1 hAB
  rw [PadicInt.norm_def, PadicInt.coe_sub] at hlt
  have hab0 : a - b ≠ 0 := sub_ne_zero.2 hab
  change ‖a - b‖ < 1 at hlt
  rw [Padic.norm_eq_zpow_neg_valuation hab0] at hlt
  by_contra hc
  have : (1 : ℝ) ≤ (2 : ℝ) ^ (-(a - b).valuation) :=
    one_le_zpow₀ (by norm_num) (by omega)
  push_cast at hlt
  linarith

end BsdB.PadicSq2
