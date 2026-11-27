import BsdB.PointCount

/-!
# Track B: `8 ∣ #E(F)` for `E : y² = x³ - x` when `-1` is a square in `F`

The point `Q = (i, 1 - i)` (`i² = -1`) satisfies `2Q = (0,0)`, so `⟨Q, (1,0)⟩ ≅ ℤ/4 × ℤ/2`
embeds in `E(F)`.
-/

namespace BsdB

open WeierstrassCurve WeierstrassCurve.Affine

variable {F : Type*} [Field F] [DecidableEq F]

/-- `y² = x³ - x` in affine coordinates. -/
abbrev EF (F : Type*) [Field F] : Affine F := (Ecx (-1 : F)).toAffine

lemma Ecx_neg_one_ns (hF : ringChar F ≠ 2) {x y : F} (h : y ^ 2 = x ^ 3 - x) :
    (EF F).Nonsingular x y := by
  have := Ecx_isElliptic (F := F) hF (c := -1) (by norm_num)
  exact equation_iff_nonsingular.mp ((Ecx_equation_iff (-1) x y).mpr (by rw [h]; ring))

lemma hQ {i : F} (hi : i ^ 2 = -1) : (1 - i) ^ 2 = i ^ 3 - i := by
  have : i ^ 3 = i * i ^ 2 := by ring
  rw [this, hi]; linear_combination hi

lemma one_sub_i_ne (hF : ringChar F ≠ 2) {i : F} (hi : i ^ 2 = -1) : (1 : F) - i ≠ 0 := by
  intro h
  have : i = 1 := by linear_combination -h
  rw [this] at hi
  have : (2 : F) = 0 := by linear_combination hi
  exact Ring.two_ne_zero hF this

/-- `Q = (i, 1 - i)`. -/
noncomputable def ptQ (hF : ringChar F ≠ 2) {i : F} (hi : i ^ 2 = -1) : (EF F).Point :=
  .some i (1 - i) (Ecx_neg_one_ns hF (hQ hi))

/-- `T₀ = (0,0)`. -/
noncomputable def ptT0 (hF : ringChar F ≠ 2) : (EF F).Point :=
  .some 0 0 (Ecx_neg_one_ns hF (by ring))

/-- `T₁ = (1,0)`. -/
noncomputable def ptT1 (hF : ringChar F ≠ 2) : (EF F).Point :=
  .some 1 0 (Ecx_neg_one_ns hF (by ring))

lemma two_Q (hF : ringChar F ≠ 2) {i : F} (hi : i ^ 2 = -1) :
    ptQ hF hi + ptQ hF hi = ptT0 hF := by
  have h1 := one_sub_i_ne hF hi
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hy : (1 - i) ≠ (EF F).negY i (1 - i) := by
    simp only [negY, Ecx]
    intro h
    have : (2 : F) * (1 - i) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h | h
    · exact h2 h
    · exact h1 h
  unfold ptQ ptT0
  rw [Point.add_self_of_Y_ne hy]
  have hsl : (EF F).slope i i (1 - i) (1 - i) = -(1 + i) := by
    rw [slope_of_Y_ne rfl hy, div_eq_iff (sub_ne_zero.mpr hy)]
    simp only [negY, Ecx]
    linear_combination hi
  simp only [Point.some.injEq, addY, addX, negAddY, negY, hsl]
  simp only [Ecx]
  constructor
  · linear_combination hi
  · linear_combination i * hi

lemma neg_T0 (hF : ringChar F ≠ 2) : -ptT0 hF = ptT0 hF := by
  simp [ptT0, Ecx]

lemma neg_T1 (hF : ringChar F ≠ 2) : -ptT1 hF = ptT1 hF := by
  simp [ptT1, Ecx]

lemma two_T1 (hF : ringChar F ≠ 2) : ptT1 hF + ptT1 hF = 0 := by
  nth_rewrite 1 [← neg_T1 hF]
  exact neg_add_cancel (ptT1 hF)

lemma two_T0 (hF : ringChar F ≠ 2) : ptT0 hF + ptT0 hF = 0 := by
  nth_rewrite 1 [← neg_T0 hF]
  exact neg_add_cancel (ptT0 hF)

lemma four_Q (hF : ringChar F ≠ 2) {i : F} (hi : i ^ 2 = -1) : (4 : ℤ) • ptQ hF hi = 0 := by
  rw [show (4 : ℤ) = 2 + 2 by norm_num, add_smul, two_zsmul, two_Q, two_T0]

lemma T0_ne_zero (hF : ringChar F ≠ 2) : ptT0 hF ≠ 0 := by simp [ptT0]

/-- No point `R` with `2R = 0` equals `Q`, because `2Q = T₀ ≠ 0`. -/
lemma Q_ne_of_two (hF : ringChar F ≠ 2) {i : F} (hi : i ^ 2 = -1) {R : (EF F).Point}
    (hR : R + R = 0) : ptQ hF hi ≠ R := by
  intro h
  apply T0_ne_zero hF
  rw [← two_Q hF hi, h, hR]

lemma two_neg {G : Type*} [AddCommGroup G] {R : G} (hR : R + R = 0) : -R + -R = 0 := by
  rw [← neg_add, hR, neg_zero]

/-- The embedding `ℤ/4 × ℤ/2 → E(F)`, `(k, l) ↦ k Q + l T₁`. -/
noncomputable def embHom (hF : ringChar F ≠ 2) {i : F} (hi : i ^ 2 = -1) :
    ZMod 4 × ZMod 2 →+ (EF F).Point :=
  (ZMod.lift 4 ⟨zmultiplesHom _ (ptQ hF hi), by simpa using four_Q hF hi⟩).coprod
    (ZMod.lift 2 ⟨zmultiplesHom _ (ptT1 hF), by simp [two_zsmul, two_T1]⟩)

lemma embHom_apply (hF : ringChar F ≠ 2) {i : F} (hi : i ^ 2 = -1) (k : ZMod 4) (l : ZMod 2) :
    embHom hF hi (k, l) = (k.val : ℤ) • ptQ hF hi + (l.val : ℤ) • ptT1 hF := by
  conv_lhs => rw [← ZMod.natCast_zmod_val k, ← ZMod.natCast_zmod_val l]
  simp only [embHom, AddMonoidHom.coprod_apply]
  rw [show ((k.val : ℕ) : ZMod 4) = ((k.val : ℤ) : ZMod 4) by simp,
    show ((l.val : ℕ) : ZMod 2) = ((l.val : ℤ) : ZMod 2) by simp, ZMod.lift_coe, ZMod.lift_coe]
  simp

lemma embHom_injective (hF : ringChar F ≠ 2) {i : F} (hi : i ^ 2 = -1) :
    Function.Injective (embHom hF hi) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨k, l⟩ h
  rw [embHom_apply] at h
  have hT1 := two_T1 hF
  have hT0 := two_T0 hF
  have hQ2 := two_Q hF hi
  have hk := ZMod.val_lt k
  have hl := ZMod.val_lt l
  suffices hs : k.val = 0 ∧ l.val = 0 by
    rw [ZMod.val_eq_zero, ZMod.val_eq_zero] at hs
    rw [hs.1, hs.2]; rfl
  generalize k.val = a at h hk ⊢
  generalize l.val = b at h hl ⊢
  interval_cases a <;> interval_cases b <;>
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_smul, one_smul, add_zero,
      zero_add, true_and, and_true, one_ne_zero, OfNat.ofNat_ne_zero, and_false, false_and,
      and_self, not_false_eq_true] at h ⊢
  · -- (0,1): T1 = 0
    simp [ptT1] at h
  · -- (1,0): Q = 0
    exact Q_ne_of_two hF hi (R := 0) (by simp) h
  · -- (1,1): Q + T1 = 0
    exact Q_ne_of_two hF hi (two_neg hT1) (eq_neg_of_add_eq_zero_left h)
  · -- (2,0)
    rw [two_zsmul, hQ2] at h; exact T0_ne_zero hF h
  · -- (2,1): T0 + T1 = 0
    rw [two_zsmul, hQ2] at h
    have := eq_neg_of_add_eq_zero_left h
    rw [neg_T1] at this
    simp [ptT0, ptT1] at this
  · -- (3,0): 3Q = T0 + Q = 0
    rw [show (3 : ℤ) = 2 + 1 by norm_num, add_smul, two_zsmul, hQ2, one_smul] at h
    exact Q_ne_of_two hF hi (two_neg hT0) (eq_neg_of_add_eq_zero_right h)
  · -- (3,1)
    rw [show (3 : ℤ) = 2 + 1 by norm_num, add_smul, two_zsmul, hQ2, one_smul] at h
    have h' : ptQ hF hi = -(ptT0 hF + ptT1 hF) := by
      rw [eq_neg_iff_add_eq_zero, ← h]; abel
    refine Q_ne_of_two hF hi (two_neg ?_) h'
    rw [show ptT0 hF + ptT1 hF + (ptT0 hF + ptT1 hF) = (ptT0 hF + ptT0 hF) + (ptT1 hF + ptT1 hF)
      by abel, hT0, hT1, add_zero]

/-- **`8 ∣ #E(F)`** for `y² = x³ - x` when `-1` is a square. -/
theorem eight_dvd_card (hF : ringChar F ≠ 2) {i : F} (hi : i ^ 2 = -1) :
    8 ∣ Nat.card (EF F).Point := by
  have := AddSubgroup.card_dvd_of_injective (embHom hF hi) (embHom_injective hF hi)
  rwa [Nat.card_prod, Nat.card_zmod, Nat.card_zmod] at this

end BsdB
