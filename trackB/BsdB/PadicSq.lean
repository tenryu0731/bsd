import BSDTrackA.SqClass
import Mathlib.NumberTheory.Padics.Hensel

/-!
# Square classes in `ℚ_[p]` for odd `p`

* `PadicInt.exists_sq_of_norm_sub_one_lt`: a `p`-adic integer `≡ 1 (mod p)` is a square (`p` odd).
* `sqClass_eq_of_norm_sub_lt`: if `‖x - y‖ < ‖y‖` in `ℚ_[p]` (`p` odd), then `x` and `y` have the same
  square class. This is the Hensel step used to compute local descent images.
-/

open Polynomial BSDTrackA

namespace BsdB.PadicSq

variable {p : ℕ} [hp : Fact p.Prime]

lemma norm_two_eq_one (hp2 : p ≠ 2) : ‖(2 : ℤ_[p])‖ = 1 := by
  have h : ¬ (p : ℤ) ∣ 2 := by
    intro hd
    have := Int.le_of_dvd (by norm_num) hd
    have h2 := hp.out.two_le
    have : p ≤ 2 := by exact_mod_cast this
    omega
  have := PadicInt.norm_int_lt_one_iff_dvd (p := p) 2
  have hle := PadicInt.norm_le_one (2 : ℤ_[p])
  have : ¬ ‖((2 : ℤ) : ℤ_[p])‖ < 1 := fun hlt => h (this.1 hlt)
  push_cast at this
  exact le_antisymm hle (not_lt.1 this)

/-- A `p`-adic integer congruent to `1` mod `p` is a square, for odd `p`. -/
lemma PadicInt.exists_sq_of_norm_sub_one_lt (hp2 : p ≠ 2) {u : ℤ_[p]} (hu : ‖u - 1‖ < 1) :
    ∃ z : ℤ_[p], z ^ 2 = u := by
  have hnorm : ‖(X ^ 2 - C u : ℤ_[p][X]).aeval (1 : ℤ_[p])‖ <
      ‖(Polynomial.derivative (X ^ 2 - C u : ℤ_[p][X])).aeval (1 : ℤ_[p])‖ ^ 2 := by
    have e1 : aeval (1 : ℤ_[p]) (X ^ 2 - C u) = 1 - u := by simp
    have e2 : aeval (1 : ℤ_[p]) (Polynomial.derivative (X ^ 2 - C u)) = 2 := by
      simp; norm_num
    rw [e1, e2, norm_two_eq_one hp2, one_pow, norm_sub_rev]
    exact hu
  obtain ⟨z, hz, -⟩ := hensels_lemma hnorm
  refine ⟨z, ?_⟩
  simp only [map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at hz
  exact sub_eq_zero.1 hz

/-- **Hensel for square classes**: if `‖x - y‖ < ‖y‖` in `ℚ_[p]`, `p` odd, then `x` and `y` lie in
the same square class. -/
lemma sqClass_eq_of_norm_sub_lt (hp2 : p ≠ 2) {x y : ℚ_[p]} (hxy : ‖x - y‖ < ‖y‖) :
    sqClass x = sqClass y := by
  have hy : y ≠ 0 := by
    rintro rfl; simp at hxy; exact absurd hxy (not_lt.2 (norm_nonneg _))
  have hq : ‖x / y - 1‖ < 1 := by
    rw [show x / y - 1 = (x - y) / y by field_simp, norm_div]
    exact (div_lt_one (norm_pos_iff.2 hy)).2 hxy
  have hle : ‖x / y‖ ≤ 1 := by
    have hmax := Padic.nonarchimedean (x / y - 1) 1
    rw [norm_one, show x / y - 1 + 1 = x / y by ring] at hmax
    exact le_trans hmax (max_le hq.le le_rfl)
  set u : ℤ_[p] := ⟨x / y, hle⟩ with hu_def
  have hu : ‖u - 1‖ < 1 := by
    rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_one]
    exact hq
  obtain ⟨z, hz⟩ := PadicInt.exists_sq_of_norm_sub_one_lt hp2 hu
  have hz' : ((z : ℚ_[p])) ^ 2 = x / y := by
    have := congrArg (fun w : ℤ_[p] => (w : ℚ_[p])) hz
    simpa [u] using this
  have hz0 : (z : ℚ_[p]) ≠ 0 := by
    intro h0
    rw [h0] at hz'
    have : x = 0 := by
      have : x / y = 0 := by rw [← hz']; ring
      rcases div_eq_zero_iff.1 this with h | h
      · exact h
      · exact absurd h hy
    rw [this, zero_sub, norm_neg] at hxy
    exact lt_irrefl _ hxy
  have : x = y * (z : ℚ_[p]) ^ 2 := by rw [hz']; field_simp
  rw [this, sqClass_mul_sq hy hz0]

end BsdB.PadicSq
