import BsdB.SumSqUnique

/-!
# Track B: conics `aX² + bY² = cZ²` without rational points, by a congruence modulo `m`

If every solution modulo `m` has `X, Y, Z` all divisible by a prime-like `p ∣ m` (`1 < p`),
then infinite descent shows there is no rational solution with `Z ≠ 0`. The same works for a
pair of conics sharing the variable `T` (`no_pair_mod_rat`), which is needed when each conic
separately is locally solvable. The hypothesis is a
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

lemma no_pair_mod (m p : ℕ) [NeZero m] (hpm : p ∣ m) (hp : 1 < p) (a b c d e : ℤ)
    (hdec : ∀ T S R U : ZMod m, (a : ZMod m) * T ^ 2 + (b : ZMod m) * S ^ 2 = (c : ZMod m) * U ^ 2 →
      (d : ZMod m) * R ^ 2 + (e : ZMod m) * T ^ 2 = (c : ZMod m) * U ^ 2 →
      p ∣ T.val ∧ p ∣ S.val ∧ p ∣ R.val ∧ p ∣ U.val) :
    ∀ n : ℕ, ∀ T S R U : ℤ, U.natAbs = n → U ≠ 0 → a * T ^ 2 + b * S ^ 2 = c * U ^ 2 →
      d * R ^ 2 + e * T ^ 2 = c * U ^ 2 → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T S R U hn hU h1 h2
    have hc1 := congrArg (Int.cast : ℤ → ZMod m) h1
    have hc2 := congrArg (Int.cast : ℤ → ZMod m) h2
    push_cast at hc1 hc2
    have hm := hdec T S R U hc1 hc2
    obtain ⟨t1, rfl⟩ := dvd_of_val_zmod hpm hm.1
    obtain ⟨s1, rfl⟩ := dvd_of_val_zmod hpm hm.2.1
    obtain ⟨r1, rfl⟩ := dvd_of_val_zmod hpm hm.2.2.1
    obtain ⟨u1, rfl⟩ := dvd_of_val_zmod hpm hm.2.2.2
    have hu1 : u1 ≠ 0 := by rintro rfl; simp at hU
    have hp0 : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast (show p ≠ 0 by omega))
    refine ih u1.natAbs ?_ t1 s1 r1 u1 rfl hu1 ?_ ?_
    · rw [← hn, Int.natAbs_mul, Int.natAbs_natCast]
      have := Int.natAbs_pos.mpr hu1
      nlinarith
    · exact mul_left_cancel₀ hp0 (by linear_combination h1)
    · exact mul_left_cancel₀ hp0 (by linear_combination h2)

lemma no_pair_mod_rat (m p : ℕ) [NeZero m] (hpm : p ∣ m) (hp : 1 < p) (a b c d e : ℤ)
    (hdec : ∀ T S R U : ZMod m, (a : ZMod m) * T ^ 2 + (b : ZMod m) * S ^ 2 = (c : ZMod m) * U ^ 2 →
      (d : ZMod m) * R ^ 2 + (e : ZMod m) * T ^ 2 = (c : ZMod m) * U ^ 2 →
      p ∣ T.val ∧ p ∣ S.val ∧ p ∣ R.val ∧ p ∣ U.val)
    (t s r : ℚ) (h1 : (a : ℚ) * t ^ 2 + (b : ℚ) * s ^ 2 = c)
    (h2 : (d : ℚ) * r ^ 2 + (e : ℚ) * t ^ 2 = c) : False := by
  have ht : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_nz
  have hs : (s.den : ℚ) ≠ 0 := by exact_mod_cast s.den_nz
  have hr : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have et := Rat.mul_den_eq_num t
  have es := Rat.mul_den_eq_num s
  have er := Rat.mul_den_eq_num r
  have e1 : (a : ℚ) * ((t.num * s.den * r.den : ℤ) : ℚ) ^ 2 +
      b * ((s.num * t.den * r.den : ℤ) : ℚ) ^ 2 = c * ((t.den * s.den * r.den : ℤ) : ℚ) ^ 2 := by
    push_cast
    rw [← et, ← es]
    linear_combination ((t.den : ℚ) * s.den * r.den) ^ 2 * h1
  have e2 : (d : ℚ) * ((r.num * t.den * s.den : ℤ) : ℚ) ^ 2 +
      e * ((t.num * s.den * r.den : ℤ) : ℚ) ^ 2 = c * ((t.den * s.den * r.den : ℤ) : ℚ) ^ 2 := by
    push_cast
    rw [← et, ← er]
    linear_combination ((t.den : ℚ) * s.den * r.den) ^ 2 * h2
  have e1' : a * (t.num * s.den * r.den) ^ 2 + b * (s.num * t.den * r.den) ^ 2 =
      c * (t.den * s.den * r.den : ℤ) ^ 2 := by exact_mod_cast e1
  have e2' : d * (r.num * t.den * s.den) ^ 2 + e * (t.num * s.den * r.den) ^ 2 =
      c * (t.den * s.den * r.den : ℤ) ^ 2 := by exact_mod_cast e2
  exact no_pair_mod m p hpm hp a b c d e hdec _ _ _ _ _ rfl
    (by simp [t.den_nz, s.den_nz, r.den_nz]) e1' e2'

end BsdB
