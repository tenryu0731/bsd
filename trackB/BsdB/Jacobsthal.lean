import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Track B: Jacobsthal sums

For a finite field `F` of odd characteristic in which `-1` is a square, and
`φ(a) = ∑ₓ χ(x) χ(x² + a)` (`χ` the quadratic character), we prove
`φ(1)² + φ(b)² = 4 #F` for any non-square `b` (Jacobsthal's identity).
-/

namespace BsdB

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

local notation "χ" => quadraticChar F

/-- The Jacobsthal sum `φ(a) = ∑ₓ χ(x) χ(x² + a)`. -/
def jac (a : F) : ℤ := ∑ x : F, χ x * χ (x ^ 2 + a)

lemma jac_mul_sq (a : F) {t : F} (ht : t ≠ 0) : jac (a * t ^ 2) = χ t * jac a := by
  unfold jac
  rw [← Fintype.sum_equiv (Equiv.mulLeft₀ t ht) (fun y => χ (t * y) * χ ((t * y) ^ 2 + a * t ^ 2))
    _ (fun _ => rfl), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [show (t * y) ^ 2 + a * t ^ 2 = t ^ 2 * (y ^ 2 + a) by ring, map_mul, map_mul,
    quadraticChar_sq_one' ht]
  ring

lemma sum_quadraticChar_sq (hF : ringChar F ≠ 2) :
    ∑ x : F, χ x ^ 2 = Fintype.card F - 1 := by
  have : ∀ x : F, χ x ^ 2 = if x = 0 then 0 else 1 := by
    intro x
    split_ifs with h
    · simp [h]
    · exact quadraticChar_sq_one h
  simp only [this, Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one, zero_add]
  rw [Finset.filter_ne' univ (0 : F), Finset.card_erase_of_mem (mem_univ _), card_univ]
  have : 0 < Fintype.card F := Fintype.card_pos
  push_cast [Nat.cast_sub this]
  ring

/-- `∑ₐ χ(a (a + d)) = -1` for `d ≠ 0`. -/
lemma sum_quadraticChar_mul_shift (hF : ringChar F ≠ 2) {d : F} (hd : d ≠ 0) :
    ∑ a : F, χ (a * (a + d)) = -1 := by
  have h1 : ∀ a : F, χ (a * (a + d)) = χ (1 + d * a⁻¹) - if a = 0 then 1 else 0 := by
    intro a
    split_ifs with ha
    · simp [ha]
    · rw [show a * (a + d) = a ^ 2 * (1 + d * a⁻¹) by field_simp, map_mul,
        quadraticChar_sq_one' ha, one_mul, sub_zero]
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', mem_univ, if_true]
  have h2 : ∑ a : F, χ (1 + d * a⁻¹) = ∑ b : F, χ (1 + d * b) :=
    Fintype.sum_equiv (Function.Involutive.toPerm _ (inv_involutive (G := F))) _ _ (fun _ => rfl)
  have h3 : ∑ b : F, χ (1 + d * b) = ∑ z : F, χ z :=
    Fintype.sum_equiv ((Equiv.mulLeft₀ d hd).trans (Equiv.addLeft 1)) _ _ (fun _ => rfl)
  rw [h2, h3, quadraticChar_sum_zero hF]
  ring

/-- `∑ₐ χ((a + u)(a + w)) = p [u = w] - 1`. -/
lemma sum_quadraticChar_shift_shift (hF : ringChar F ≠ 2) (u w : F) :
    ∑ a : F, χ ((a + u) * (a + w)) = (if u = w then (Fintype.card F : ℤ) else 0) - 1 := by
  have hsh : ∑ a : F, χ ((a + u) * (a + w)) = ∑ a : F, χ (a * (a + (w - u))) :=
    Fintype.sum_equiv (Equiv.addRight u) _ _ (fun a => by
      simp only [Equiv.coe_addRight]; congr 1; ring)
  rw [hsh]
  split_ifs with h
  · subst h
    simp only [sub_self, add_zero]
    have : ∀ a : F, χ (a * a) = χ a ^ 2 := fun a => by rw [map_mul, sq]
    simp only [this, sum_quadraticChar_sq hF]
  · rw [sum_quadraticChar_mul_shift hF (sub_ne_zero.mpr (Ne.symm h))]
    ring

lemma quadraticChar_neg_of_isSquare (hm : IsSquare (-1 : F)) (x : F) : χ (-x) = χ x := by
  by_cases hx : (-1 : F) = 0
  · simp_all
  rw [show -x = -1 * x by ring, map_mul, (quadraticChar_one_iff_isSquare hx).mpr hm, one_mul]

/-- `∑ₐ φ(a)² = 2 q (q - 1)` when `-1` is a square. -/
theorem sum_jac_sq (hF : ringChar F ≠ 2) (hm : IsSquare (-1 : F)) :
    ∑ a : F, jac a ^ 2 = 2 * Fintype.card F * (Fintype.card F - 1) := by
  have expand : ∀ a : F, jac a ^ 2 =
      ∑ x : F, ∑ y : F, χ x * χ y * χ ((a + x ^ 2) * (a + y ^ 2)) := by
    intro a
    rw [jac, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [map_mul, add_comm a, add_comm a]; ring
  simp only [expand]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans ?_
  simp_rw [← Finset.mul_sum, sum_quadraticChar_shift_shift hF]
  -- now: ∑ x, ∑ y, χx χy ([x² = y²] q - 1)
  have hinner : ∀ x : F, ∑ y : F, χ x * χ y *
      ((if x ^ 2 = y ^ 2 then (Fintype.card F : ℤ) else 0) - 1)
      = 2 * Fintype.card F * χ x ^ 2 - χ x * ∑ y : F, χ y := by
    intro x
    have hsq : ∀ y : F, x ^ 2 = y ^ 2 ↔ y = x ∨ y = -x := by
      intro y
      constructor
      · intro h
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp h.symm with h | h
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h) <;> subst h <;> ring
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, mul_ite, mul_zero]
    rw [← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_filter]
    by_cases hx : x = 0
    · subst hx; simp
    · have hne : x ≠ -x := by
        intro h
        have : (2 : F) * x = 0 := by linear_combination h
        rcases mul_eq_zero.mp this with h2 | h2
        · exact Ring.two_ne_zero hF h2
        · exact hx h2
      have : ({y ∈ univ | x ^ 2 = y ^ 2} : Finset F) = {x, -x} := by
        ext y; simp [hsq]
      rw [this, Finset.sum_pair hne, quadraticChar_neg_of_isSquare hm]
      ring
  simp only [hinner, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    quadraticChar_sum_zero hF, sum_quadraticChar_sq hF]
  ring

lemma jac_zero (hF : ringChar F ≠ 2) : jac (0 : F) = 0 := by
  unfold jac
  have : ∀ x : F, χ x * χ (x ^ 2 + 0) = χ x := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · rw [add_zero, quadraticChar_sq_one' hx, mul_one]
  simp only [this, quadraticChar_sum_zero hF]

/-- **Jacobsthal's identity**: `φ(1)² + φ(b)² = 4 q` for a non-square `b`, when `-1` is a square. -/
theorem jacobsthal (hF : ringChar F ≠ 2) (hm : IsSquare (-1 : F)) {b : F} (hb : χ b = -1) :
    jac (1 : F) ^ 2 + jac b ^ 2 = 4 * Fintype.card F := by
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  -- pointwise: 2 φ(a)² = (1 + χ a) φ(1)² + (1 - χ a) φ(b)² for a ≠ 0
  have hpt : ∀ a : F, 2 * jac a ^ 2 = (1 + χ a) * jac (1 : F) ^ 2 + (1 - χ a) * jac b ^ 2
      - (if a = 0 then jac (1 : F) ^ 2 + jac b ^ 2 else 0) := by
    intro a
    split_ifs with ha
    · subst ha; simp [jac_zero hF]
    · rcases quadraticChar_dichotomy ha with h | h
      · obtain ⟨t, rfl⟩ := (quadraticChar_one_iff_isSquare ha).mp h
        have ht : t ≠ 0 := by rintro rfl; simp at ha
        have : jac (t * t) = χ t * jac (1 : F) := by
          rw [show t * t = 1 * t ^ 2 by ring, jac_mul_sq 1 ht]
        rw [this, h, mul_pow, quadraticChar_sq_one ht]; ring
      · -- a / b is a square
        have hab : χ (a / b) = 1 := by
          have := map_mul χ (a / b) b
          rw [div_mul_cancel₀ a hb0, h, hb] at this; linarith
        have hab0 : a / b ≠ 0 := div_ne_zero ha hb0
        obtain ⟨t, ht⟩ := (quadraticChar_one_iff_isSquare hab0).mp hab
        have ht0 : t ≠ 0 := by rintro rfl; exact hab0 (by rw [ht]; ring)
        have ha' : a = b * t ^ 2 := by
          rw [sq, ← ht]; field_simp
        have : jac a = χ t * jac b := by rw [ha', jac_mul_sq b ht0]
        rw [this, h, mul_pow, quadraticChar_sq_one ht0]; ring
  have hsum := congrArg (fun f => 2 * f) (sum_jac_sq hF hm)
  rw [Finset.mul_sum] at hsum
  simp only [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_ite_eq', mem_univ, if_true] at hsum
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, card_univ,
    nsmul_eq_mul, mul_one, quadraticChar_sum_zero hF] at hsum
  have hq : (1 : ℤ) < Fintype.card F := by
    have := Fintype.one_lt_card (α := F); exact_mod_cast this
  have : ((Fintype.card F : ℤ) - 1) * (jac (1 : F) ^ 2 + jac b ^ 2) =
      ((Fintype.card F : ℤ) - 1) * (4 * Fintype.card F) := by linear_combination hsum
  exact mul_left_cancel₀ (by linarith) this

end BsdB
