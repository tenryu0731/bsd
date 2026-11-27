import BsdB.SumSqUnique

/-!
# Track B: conics `aX² + bY² = cZ²` without rational points, by a congruence modulo `m`

If every solution modulo `m` has `X, Y, Z` all divisible by a prime-like `p ∣ m` (`1 < p`),
then infinite descent shows there is no rational solution with `Z ≠ 0`. The hypothesis is a
finite check, discharged by `decide`.
-/

namespace BsdB

lemma dvd_of_val_zmod {m p : ℕ} [NeZero m] (hpm : p ∣ m) {X : ℤ} (h : p ∣ (X : ZMod m).val) :
    (p : ℤ) ∣ X := by
  have hv := ZMod.val_intCast (n := m) X
  obtain ⟨k, hk⟩ := h
  have e : ((X : ZMod m).val : ℤ) = p * k := by exact_mod_cast hk
  obtain ⟨l, hl⟩ := hpm
  have hX := Int.emod_add_mul_ediv X m
  refine ⟨k + l * (X / m), ?_⟩
  rw [hv] at e
  subst hl
  push_cast at hX e ⊢
  linear_combination -hX + e

lemma no_conic_mod (m p : ℕ) [NeZero m] (hpm : p ∣ m) (hp : 1 < p) (a b c : ℤ)
    (hdec : ∀ X Y Z : ZMod m, (a : ZMod m) * X ^ 2 + (b : ZMod m) * Y ^ 2 = (c : ZMod m) * Z ^ 2 →
      p ∣ X.val ∧ p ∣ Y.val ∧ p ∣ Z.val) :
    ∀ n : ℕ, ∀ X Y Z : ℤ, Z.natAbs = n → Z ≠ 0 → a * X ^ 2 + b * Y ^ 2 = c * Z ^ 2 → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X Y Z hn hZ h
    have hc := congrArg (Int.cast : ℤ → ZMod m) h
    push_cast at hc
    have hm := hdec X Y Z hc
    obtain ⟨x1, rfl⟩ := dvd_of_val_zmod hpm hm.1
    obtain ⟨y1, rfl⟩ := dvd_of_val_zmod hpm hm.2.1
    obtain ⟨z1, rfl⟩ := dvd_of_val_zmod hpm hm.2.2
    have hz1 : z1 ≠ 0 := by rintro rfl; simp at hZ
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
    refine ih z1.natAbs ?_ x1 y1 z1 rfl hz1 ?_
    · rw [← hn, Int.natAbs_mul, Int.natAbs_natCast]
      have := Int.natAbs_pos.mpr hz1
      nlinarith
    · have : ((p : ℤ) ^ 2) * (a * x1 ^ 2 + b * y1 ^ 2) = (p : ℤ) ^ 2 * (c * z1 ^ 2) := by
        linear_combination h
      exact mul_left_cancel₀ (pow_ne_zero 2 hp0) this

lemma no_conic_mod_rat (m p : ℕ) [NeZero m] (hpm : p ∣ m) (hp : 1 < p) (a b c : ℤ)
    (hdec : ∀ X Y Z : ZMod m, (a : ZMod m) * X ^ 2 + (b : ZMod m) * Y ^ 2 = (c : ZMod m) * Z ^ 2 →
      p ∣ X.val ∧ p ∣ Y.val ∧ p ∣ Z.val)
    (t s : ℚ) (h : (a : ℚ) * t ^ 2 + (b : ℚ) * s ^ 2 = c) : False := by
  have ht : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_nz
  have hs : (s.den : ℚ) ≠ 0 := by exact_mod_cast s.den_nz
  have e : (a : ℚ) * ((t.num * s.den : ℤ) : ℚ) ^ 2 + b * ((s.num * t.den : ℤ) : ℚ) ^ 2 =
      c * ((t.den * s.den : ℤ) : ℚ) ^ 2 := by
    push_cast
    rw [← Rat.mul_den_eq_num t, ← Rat.mul_den_eq_num s]
    linear_combination ((t.den : ℚ) * s.den) ^ 2 * h
  have e' : a * (t.num * s.den) ^ 2 + b * (s.num * t.den) ^ 2 = c * (t.den * s.den : ℤ) ^ 2 := by
    exact_mod_cast e
  exact no_conic_mod m p hpm hp a b c hdec _ _ _ _ rfl (by simp [t.den_nz, s.den_nz]) e'

example : ∀ X Y Z : ZMod 16, ((2 : ℤ) : ZMod 16) * X ^ 2 + ((-10 : ℤ) : ZMod 16) * Y ^ 2 =
    ((5 : ℤ) : ZMod 16) * Z ^ 2 → 2 ∣ X.val ∧ 2 ∣ Y.val ∧ 2 ∣ Z.val := by decide

end BsdB
