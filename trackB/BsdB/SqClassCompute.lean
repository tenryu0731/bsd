import BsdB.ECNSelmer

/-!
# Computing square classes of integers in `ℚ_p`

* `sqClass_padic_unit_eq_one_iff`: for odd `p ∤ w`, `[w] = 1` in `ℚ_p` iff `w` is a square mod `p`.
* `sqClass_padic_pow_mul`: `[p^(2k) w] = [w]`.
* `not_sqClass_eq_one_of_odd_val`: an element of odd valuation is not a square.
* `sqClass_two_adic_eq_one_iff`: for odd `w`, `[w] = 1` in `ℚ_2` iff `w ≡ 1 (mod 8)`.
These turn the Selmer conditions of `ECNSelmer.ECN_mem_selmer2_iff` into Legendre-symbol and
congruence conditions.
-/

open BSDTrackA

namespace BsdB.SqClassCompute

lemma sqClass_padic_unit_eq_one_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {w : ℤ}
    (hw : ¬ (p : ℤ) ∣ w) : sqClass ((w : ℚ) : ℚ_[p]) = 1 ↔ IsSquare ((w : ZMod p)) := by
  have hn := ECNSelmer.norm_intCast_eq_one (p := p) hw
  have hw0 : ((w : ℚ) : ℚ_[p]) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  have hnz : ‖((w : ℤ_[p]))‖ = 1 := by
    rw [PadicInt.norm_def]; simpa using hn
  rw [sqClass_eq_one_iff hw0]
  have := GoodPrime.isSquare_iff_toZMod hp2 hnz
  rw [map_intCast] at this
  have e : ((w : ℤ_[p]) : ℚ_[p]) = ((w : ℚ) : ℚ_[p]) := by push_cast; rfl
  rw [e] at this
  rw [this]
  constructor
  · rintro ⟨s, hs⟩; exact ⟨s, by rw [← hs]; ring⟩
  · rintro ⟨s, hs⟩; exact ⟨s, by rw [hs]; ring⟩

lemma sqClass_pow_two_mul {F : Type*} [Field F] {c w : F} (hc : c ≠ 0) (hw : w ≠ 0) (k : ℕ) :
    sqClass (c ^ (2 * k) * w) = sqClass w := by
  rw [mul_comm, pow_mul', sqClass_mul_sq hw (pow_ne_zero _ hc)]

lemma not_sqClass_eq_one_of_odd_val {p : ℕ} [Fact p.Prime] {x : ℚ_[p]} (hx : x ≠ 0)
    (hodd : Odd x.valuation) : sqClass x ≠ 1 := by
  intro h
  obtain ⟨r, hr⟩ := (sqClass_eq_one_iff hx).1 h
  have hr0 : r ≠ 0 := by rintro rfl; exact hx (by rw [← hr]; ring)
  have := congrArg Padic.valuation hr
  rw [Padic.valuation_pow] at this
  obtain ⟨k, hk⟩ := hodd
  push_cast at this
  omega

lemma sqClass_two_adic_eq_one_iff {w : ℤ} (hw : Odd w) :
    sqClass ((w : ℚ) : ℚ_[2]) = 1 ↔ w % 8 = 1 := by
  have hw0 : w ≠ 0 := by rintro rfl; exact absurd hw (by decide)
  have hw0' : ((w : ℚ) : ℚ_[2]) ≠ 0 := by exact_mod_cast hw0
  constructor
  · intro h
    obtain ⟨r, hr⟩ := (sqClass_eq_one_iff hw0').1 h
    have hnw : ‖((w : ℚ) : ℚ_[2])‖ = 1 :=
      ECNSelmer.norm_intCast_eq_one (p := 2) (by
        rintro ⟨k, hk⟩; rw [hk] at hw; exact absurd hw (by simp [Int.not_odd_iff_even]))
    have hr1 : ‖r‖ ≤ 1 := by
      have : ‖r‖ ^ 2 = 1 := by rw [← norm_pow, hr, hnw]
      nlinarith [norm_nonneg r]
    set R : ℤ_[2] := ⟨r, (PadicInt.mem_subring_iff 2).2 hr1⟩
    have hR : R ^ 2 = (w : ℤ_[2]) := by
      ext; rw [PadicInt.coe_pow]; simpa using hr
    have hm := congrArg (PadicInt.toZModPow (p := 2) 3) hR
    rw [map_pow, map_intCast] at hm
    have key : ∀ s : ZMod (2 ^ 3), s ^ 2 = ((0 : ℤ) : ZMod (2 ^ 3)) ∨
        s ^ 2 = ((1 : ℤ) : ZMod (2 ^ 3)) ∨ s ^ 2 = ((4 : ℤ) : ZMod (2 ^ 3)) := by decide
    obtain ⟨k, hk⟩ := hw
    rcases key (PadicInt.toZModPow 3 R) with h0 | h0 | h0 <;> rw [hm,
      ZMod.intCast_eq_intCast_iff'] at h0 <;> push_cast at h0 <;> omega
  · intro h
    rw [← GoodPrime.sqClass_one' (F := ℚ_[2])]
    apply CNTwo.cls one_ne_zero
    intro hne
    rw [Padic.valuation_one, zero_add]
    have h8 : (8 : ℤ) ∣ w - 1 := by omega
    obtain ⟨k, hk⟩ := h8
    have e : ((w : ℚ) : ℚ_[2]) - 1 = 8 * ((k : ℚ) : ℚ_[2]) := by
      have : (w : ℚ) - 1 = 8 * k := by exact_mod_cast hk
      rw [← Rat.cast_one, ← Rat.cast_sub, this]; push_cast; ring
    rw [e] at hne ⊢
    have hk0 : ((k : ℚ) : ℚ_[2]) ≠ 0 := right_ne_zero_of_mul hne
    rw [CNTwo.v_mul (by norm_num) hk0, CNTwo.v_eight]
    have : 0 ≤ (((k : ℚ) : ℚ_[2])).valuation := by
      rw [Rat.cast_intCast, Padic.valuation_intCast]; exact Nat.cast_nonneg _
    omega

end BsdB.SqClassCompute
