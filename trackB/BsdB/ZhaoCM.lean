import BsdB.ZhaoPhi
import BsdB.ZhaoOdd
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.Finite.Basic

/-!
# Complex multiplication by `i` on `y² = x³ - x`, and Zhao's lemma for all odd orders

Track B, Zhao route.  On `W : y² = x³ - x` over a field `K` with `i² = -1` and `2 ≠ 0`:

* `iota`: the automorphism `[i](x, y) = (-x, iy)` as an additive group homomorphism of points;
* `psi = 1 + [i]` satisfies `psi ∘ psi = 2[i]`, hence `psi⁴ = -4`;
* the x-coordinate of `psi P` is `phi (x P)`, so x-coordinates of points of odd order are
  periodic for `phi`;
* main theorem `av_sub_i_pow_four_of_odd_order`: **for every point `P = (x, y)` of odd order
  and every nonarchimedean absolute value with `|2| < 1`, `|x - i|⁴ = |2|³`**
  (`v₂(℘ - i) = 3/4`, the key 2-adic input of Zhao's method), for all odd orders at once.
-/

namespace BsdB.Zhao

open WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type*} [Field K] [DecidableEq K]

/-- `y² = x³ - x` in affine coordinates. -/
abbrev EK (K : Type*) [Field K] : Affine K := (Wi K).toAffine


omit [DecidableEq K] in
lemma Wi_equation {x y : K} : (EK K).Equation x y ↔ y ^ 2 = x ^ 3 - x := by
  rw [Affine.equation_iff]; simp [Wi]; constructor <;> intro h <;> linear_combination h

omit [DecidableEq K] in
lemma Wi_nonsingular {x y : K} : (EK K).Nonsingular x y ↔
    y ^ 2 = x ^ 3 - x ∧ (3 * x ^ 2 - 1 ≠ 0 ∨ 2 * y ≠ 0) := by
  rw [Affine.nonsingular_iff', Wi_equation]
  simp only [Wi, zero_mul, zero_sub, mul_zero, add_zero, neg_ne_zero, ← sub_eq_add_neg]

variable {i : K} (hi : i ^ 2 = -1)
include hi

omit [DecidableEq K] in
lemma i_ne_zero : i ≠ 0 := by rintro rfl; norm_num at hi

omit [DecidableEq K] in
lemma nonsingular_iota {x y : K} (h : (EK K).Nonsingular x y) : (EK K).Nonsingular (-x) (i * y) := by
  rw [Wi_nonsingular] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨by linear_combination (-1 : K) * h1 + y ^ 2 * hi, ?_⟩
  rcases h2 with h2 | h2
  · left; ring_nf; ring_nf at h2; exact h2
  · right; intro h'; apply h2
    have : i * (2 * y) = 0 := by linear_combination h'
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (i_ne_zero hi)
    · exact h

/-- `[i](x, y) = (-x, iy)` on points. -/
def iotaFun : (EK K).Point → (EK K).Point
  | 0 => 0
  | .some x y h => .some (-x) (i * y) (nonsingular_iota hi h)

lemma slope_iota {x₁ x₂ y₁ y₂ : K} (h₁ : (EK K).Equation x₁ y₁) (h₂ : (EK K).Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (EK K).negY x₂ y₂)) :
    (EK K).slope (-x₁) (-x₂) (i * y₁) (i * y₂) = -i * (EK K).slope x₁ x₂ y₁ y₂ := by
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ (EK K).negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
    have hy' : i * y₁ ≠ (EK K).negY (-x₁) (i * y₂) := by
      intro h; apply hy; simp [Wi] at h ⊢
      have : i * (y₁ + y₂) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h4 | h4
      · exact absurd h4 (i_ne_zero hi)
      · linear_combination h4
    have hy12 : y₁ + y₂ ≠ 0 := fun h => hy (by simp [Wi]; linear_combination h)
    have he : (y₁ - y₂) * (y₁ + y₂) = 0 := by
      rw [Wi_equation] at h₁ h₂; linear_combination h₁ - h₂
    have hyy : y₁ = y₂ := by
      rcases mul_eq_zero.mp he with h | h
      · linear_combination h
      · exact absurd h hy12
    subst hyy
    have h2y : 2 * y₁ ≠ 0 := by intro h; apply hy12; linear_combination h
    have h20 : (2 : K) ≠ 0 := left_ne_zero_of_mul h2y
    have hy0 : y₁ ≠ 0 := right_ne_zero_of_mul h2y
    have hi0 := i_ne_zero hi
    rw [slope_of_Y_ne rfl hy, slope_of_Y_ne rfl hy']
    simp only [negY, Wi, EK]
    have hinv : i⁻¹ = -i := by
      rw [inv_eq_iff_eq_inv, ← one_div, eq_div_iff (neg_ne_zero.mpr hi0)]
      linear_combination -hi
    field_simp
    ring_nf
    rw [hinv]
    ring
  · rw [slope_of_X_ne hx, slope_of_X_ne (fun h => hx (neg_inj.mp h))]
    have : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have : -x₁ - -x₂ ≠ 0 := by intro h; apply this; linear_combination -h
    field_simp
    ring

/-- `[i]` as an additive endomorphism of the group of points. -/
def iota : (EK K).Point →+ (EK K).Point where
  toFun := iotaFun hi
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    by_cases hxy : x₁ = x₂ ∧ y₁ = (EK K).negY x₂ y₂
    · rw [Point.add_of_Y_eq hxy.1 hxy.2]
      simp only [iotaFun]
      rw [Point.add_of_Y_eq (by rw [hxy.1]) (by rw [hxy.2]; simp [Wi])]
    · have hxy' : ¬(-x₁ = -x₂ ∧ i * y₁ = (EK K).negY (-x₂) (i * y₂)) := by
        rintro ⟨h1, h2⟩
        apply hxy
        refine ⟨neg_inj.mp h1, ?_⟩
        simp [Wi] at h2 ⊢
        have : i * (y₁ + y₂) = 0 := by linear_combination h2
        rcases mul_eq_zero.mp this with h4 | h4
        · exact absurd h4 (i_ne_zero hi)
        · linear_combination h4
      rw [Point.add_some hxy]
      simp only [iotaFun]
      rw [Point.add_some hxy', Point.some.injEq, slope_iota hi h₁.1 h₂.1 hxy]
      generalize (EK K).slope x₁ x₂ y₁ y₂ = L
      constructor
      · simp only [addX, Wi, EK]
        linear_combination -L ^ 2 * hi
      · simp only [addY, negAddY, addX, negY, Wi, EK]
        linear_combination -i * L ^ 3 * hi

lemma iota_some {x y : K} (h : (EK K).Nonsingular x y) :
    iota hi (.some x y h) = .some (-x) (i * y) (nonsingular_iota hi h) := rfl

lemma iota_iota (P : (EK K).Point) : iota hi (iota hi P) = -P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · rw [iota_some, iota_some, Point.neg_some, Point.some.injEq]
    simp only [negY, Wi, EK]
    constructor
    · ring
    · linear_combination y * hi

/-- `[1+i] = 1 + [i]`. -/
def psi : (EK K).Point →+ (EK K).Point := AddMonoidHom.id _ + iota hi

lemma psi_apply (P : (EK K).Point) : psi hi P = P + iota hi P := rfl

lemma psi_psi (P : (EK K).Point) : psi hi (psi hi P) = 2 • iota hi P := by
  rw [psi_apply, psi_apply, map_add, iota_iota]
  abel

lemma psi_four (P : (EK K).Point) : (psi hi)^[4] P = -(4 • P) := by
  show psi hi (psi hi (psi hi (psi hi P))) = _
  rw [psi_psi, psi_psi, map_nsmul]
  erw [iota_iota]
  simp only [smul_neg, smul_smul]
  norm_num

lemma psi_eight (P : (EK K).Point) : (psi hi)^[8] P = 16 • P := by
  rw [show 8 = 4 + 4 by rfl, Function.iterate_add_apply, psi_four, psi_four, smul_neg, neg_neg,
    smul_smul]
  norm_num

lemma psi_iterate_eight_mul (P : (EK K).Point) (t : ℕ) :
    (psi hi)^[8 * t] P = (16 ^ t) • P := by
  induction t generalizing P with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, psi_eight, ih, smul_smul, pow_succ]

omit hi in
/-- The x-coordinate of a point (`0` for the point at infinity). -/
def xc : (EK K).Point → K
  | 0 => 0
  | .some x _ _ => x

/-- The x-coordinate of `[1+i](x, y)` is `φ(x)`. -/
lemma psi_some {x y : K} (h : (EK K).Nonsingular x y) (hx : x ≠ 0) (h20 : (2 : K) ≠ 0) :
    xc (psi hi (.some x y h)) = phi i x := by
  have hxx : x ≠ -x := by
    intro h'; apply hx
    have : 2 * x = 0 := by linear_combination h'
    exact (mul_eq_zero.mp this).resolve_left h20
  have hxy : ¬(x = -x ∧ y = (EK K).negY (-x) (i * y)) := fun h' => hxx h'.1
  rw [psi_apply, iota_some, Point.add_some hxy]
  simp only [xc]
  have he := (Wi_equation.mp h.1)
  rw [slope_of_X_ne hxx]
  simp only [addX, Wi, EK, phi]
  have h2x0 : 2 * x ≠ 0 := mul_ne_zero h20 hx
  have key : ((y - i * y) / (2 * x)) ^ 2 = -i * (x ^ 2 - 1) / (2 * x) := by
    rw [div_pow, div_eq_div_iff (pow_ne_zero 2 h2x0) h2x0]
    linear_combination 2 * x * y ^ 2 * hi + (-4 * i * x) * he
  rw [show x - -x = 2 * x by ring]
  linear_combination key

omit [DecidableEq K] hi in
lemma nsmul_eq_of_modEq {A : Type*} [AddCommGroup A] {P : A} {m a b : ℕ} (hP : m • P = 0)
    (h : a ≡ b [MOD m]) : a • P = b • P := by
  rw [← Nat.mod_add_div a m, ← Nat.mod_add_div b m, add_nsmul, add_nsmul,
    mul_comm m (a / m), mul_comm m (b / m), ← smul_smul, ← smul_smul, hP, smul_zero, smul_zero,
    show a % m = b % m from h]

omit [DecidableEq K] hi in
lemma eq_zero_of_odd_of_two {A : Type*} [AddCommGroup A] {P : A} {m : ℕ} (hm : Odd m)
    (hP : m • P = 0) (h2 : 2 • P = 0) : P = 0 := by
  obtain ⟨k, rfl⟩ := hm
  rw [add_nsmul, one_nsmul, mul_comm, ← smul_smul, h2, smul_zero, zero_add] at hP
  exact hP

omit hi in
/-- Nonzero points killed by an odd `m` have nonzero x-coordinate (they are not `(0, 0)`). -/
lemma xc_ne_zero_of_odd {m : ℕ} (hm : Odd m) (R : (EK K).Point) (hR : m • R = 0) (hR0 : R ≠ 0) :
    xc R ≠ 0 := by
  rcases R with _ | ⟨x', y', h'⟩
  · exact absurd rfl hR0
  · intro hx'
    simp only [xc] at hx'
    subst hx'
    have he := Wi_equation.mp h'.1
    have hy' : y' = 0 := by
      have : y' ^ 2 = 0 := by rw [he]; ring
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    subst hy'
    apply hR0
    apply eq_zero_of_odd_of_two hm hR
    rw [two_nsmul]
    exact Point.add_self_of_Y_eq (by simp [Wi])

lemma psi_ne_zero_of_odd {m : ℕ} (hm : Odd m) (R : (EK K).Point) (hR : m • R = 0)
    (hR0 : R ≠ 0) : psi hi R ≠ 0 := by
  intro hpsi
  rw [psi_apply] at hpsi
  have h1 : iota hi R = -R := eq_neg_of_add_eq_zero_right hpsi
  have h2' : iota hi (iota hi R) = R := by rw [h1, map_neg, h1, neg_neg]
  rw [iota_iota] at h2'
  apply hR0
  apply eq_zero_of_odd_of_two hm hR
  rw [two_nsmul]
  nth_rewrite 1 [← h2']
  exact neg_add_cancel R

lemma psi_nsmul_eq_zero {m : ℕ} (R : (EK K).Point) (hR : m • R = 0) : m • psi hi R = 0 := by
  rw [← map_nsmul, hR, map_zero]

lemma xc_psi_of_odd {m : ℕ} (hm : Odd m) (h20 : (2 : K) ≠ 0) (R : (EK K).Point)
    (hR : m • R = 0) (hR0 : R ≠ 0) : xc (psi hi R) = phi i (xc R) := by
  rcases R with _ | ⟨x', y', h'⟩
  · exact absurd rfl hR0
  · exact psi_some hi h' (xc_ne_zero_of_odd hm _ hR hR0) h20

/-- The x-coordinate of a point of odd order `m` is a nonzero periodic point of `φ`, with
period `8 φ(m)`. -/
theorem periodic_of_odd_order (h20 : (2 : K) ≠ 0)
    {x y : K} (h : (EK K).Nonsingular x y) {m : ℕ} (hm : Odd m)
    (hP : m • (Point.some x y h : (EK K).Point) = 0) :
    x ≠ 0 ∧ 0 < 8 * Nat.totient m ∧ (phi i)^[8 * Nat.totient m] x = x := by
  set P : (EK K).Point := .some x y h with hPdef
  have hP0 : P ≠ 0 := by rw [hPdef]; exact Point.some_ne_zero h
  have iter : ∀ k, (m • (psi hi)^[k] P = 0 ∧ (psi hi)^[k] P ≠ 0) ∧
      xc ((psi hi)^[k] P) = (phi i)^[k] x := by
    intro k
    induction k with
    | zero => exact ⟨⟨hP, hP0⟩, rfl⟩
    | succ k ih =>
      obtain ⟨⟨h1, h2⟩, h3⟩ := ih
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← h3]
      exact ⟨⟨psi_nsmul_eq_zero hi _ h1, psi_ne_zero_of_odd hi hm _ h1 h2⟩,
        xc_psi_of_odd hi hm h20 _ h1 h2⟩
  have hm0 : 0 < m := hm.pos
  have ht : 0 < Nat.totient m := Nat.totient_pos.mpr hm0
  have hcop : Nat.Coprime 16 m := by
    have := (Nat.coprime_two_left.mpr hm).pow_left 4
    norm_num at this; exact this
  have hper : (psi hi)^[8 * Nat.totient m] P = P := by
    rw [psi_iterate_eight_mul, nsmul_eq_of_modEq hP (Nat.ModEq.pow_totient hcop), one_nsmul]
  refine ⟨xc_ne_zero_of_odd hm P hP hP0, by omega, ?_⟩
  rw [← (iter (8 * Nat.totient m)).2, hper]; rfl

/-- **Zhao's lemma for all odd orders.**  Let `W : y² = x³ - x` over a field `K` with `2 ≠ 0`
containing `i` with `i² = -1`.  For every point `P = (x, y)` of odd order and every
nonarchimedean absolute value with `|2| < 1`, `|x - i|⁴ = |2|³`, i.e. `v₂(x(P) - i) = 3/4`. -/
theorem av_sub_i_pow_four_of_odd_order (v : AbsoluteValue K ℝ)
    (hv : ∀ a b, v (a + b) ≤ max (v a) (v b)) (h2 : v 2 < 1) (h20 : (2 : K) ≠ 0)
    {x y : K} (h : (EK K).Nonsingular x y) {m : ℕ} (hm : Odd m)
    (hP : m • (Point.some x y h : (EK K).Point) = 0) :
    v (x - i) ^ 4 = v 2 ^ 3 := by
  obtain ⟨hx0, hn, hper⟩ := periodic_of_odd_order hi h20 h hm hP
  exact av_sub_i_pow_four_of_periodic v hv h2 hi hx0 hn hper

end BsdB.Zhao
