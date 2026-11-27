import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import BSDTrackA.SqClass

/-!
# Complete 2-descent: the algebraic part

Let `F` be a field with `2 ≠ 0` and let `W : y² = (x - e₁)(x - e₂)(x - e₃)` with distinct
`eᵢ ∈ F`. For each root `e` (with the other roots `e'`, `e''`) we define
`δₑ : W(F) → Fˣ/(Fˣ)²`,
* `O ↦ 1`,
* `(x, y) ↦ [x - e]` if `x ≠ e`,
* `(e, 0) ↦ [(e - e')(e - e'')]`,

and prove:
* `δₑ` is a group homomorphism (`deltaHom`);
* if `δ_{e₁}(P) = δ_{e₂}(P) = 1` then `P ∈ 2 W(F)` (`exists_add_self_eq`).

Consequently `W(F) / 2W(F)` injects into a product of two copies of `Fˣ/(Fˣ)²`
restricted to the image (`finiteIndex_two_of_finite_range`).
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace BSDTrackA

variable {F : Type*} [Field F]

/-- The Weierstrass curve `y² = (x - e₁)(x - e₂)(x - e₃)`. -/
def ofRoots (e₁ e₂ e₃ : F) : WeierstrassCurve F where
  a₁ := 0
  a₂ := -(e₁ + e₂ + e₃)
  a₃ := 0
  a₄ := e₁ * e₂ + e₁ * e₃ + e₂ * e₃
  a₆ := -(e₁ * e₂ * e₃)

/-- `W` has `a₁ = a₃ = 0` and `x³ + a₂x² + a₄x + a₆ = (x - e)(x - e')(x - e'')`. -/
structure IsRoots (W : WeierstrassCurve F) (e e' e'' : F) : Prop where
  ha₁ : W.a₁ = 0
  ha₃ : W.a₃ = 0
  ha₂ : W.a₂ = -(e + e' + e'')
  ha₄ : W.a₄ = e * e' + e * e'' + e' * e''
  ha₆ : W.a₆ = -(e * e' * e'')

lemma isRoots_ofRoots (e₁ e₂ e₃ : F) : IsRoots (ofRoots e₁ e₂ e₃) e₁ e₂ e₃ :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

variable {W : WeierstrassCurve F} {e e' e'' : F}

lemma IsRoots.swap₁₂ (h : IsRoots W e e' e'') : IsRoots W e' e e'' :=
  ⟨h.ha₁, h.ha₃, by rw [h.ha₂]; ring, by rw [h.ha₄]; ring, by rw [h.ha₆]; ring⟩

lemma IsRoots.swap₂₃ (h : IsRoots W e e' e'') : IsRoots W e e'' e' :=
  ⟨h.ha₁, h.ha₃, by rw [h.ha₂]; ring, by rw [h.ha₄]; ring, by rw [h.ha₆]; ring⟩

lemma IsRoots.equation_iff (h : IsRoots W e e' e'') (x y : F) :
    W.toAffine.Equation x y ↔ y ^ 2 = (x - e) * (x - e') * (x - e'') := by
  rw [Affine.equation_iff, h.ha₁, h.ha₃, h.ha₂, h.ha₄, h.ha₆]
  constructor <;> intro hh <;> linear_combination hh

lemma IsRoots.Δ_eq (h : IsRoots W e e' e'') :
    W.Δ = 16 * ((e - e') * (e - e'') * (e' - e'')) ^ 2 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, h.ha₁, h.ha₃, h.ha₂, h.ha₄, h.ha₆]
  ring

lemma IsRoots.Δ_ne_zero (h : IsRoots W e e' e'') (h2 : (2 : F) ≠ 0) (h₁ : e ≠ e')
    (h₂ : e ≠ e'') (h₃ : e' ≠ e'') : W.Δ ≠ 0 := by
  rw [h.Δ_eq]
  have h16 : (16 : F) = 2 ^ 4 := by norm_num
  refine mul_ne_zero (by rw [h16]; exact pow_ne_zero _ h2) (pow_ne_zero _ ?_)
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 h₁) (sub_ne_zero.2 h₂)) (sub_ne_zero.2 h₃)

lemma IsRoots.addPolynomial_eq (h : IsRoots W e e' e'') (x y ℓ : F) :
    W.toAffine.addPolynomial x y ℓ =
      (C ℓ * X + C (y - ℓ * x)) ^ 2 - (X - C e) * (X - C e') * (X - C e'') := by
  rw [Affine.addPolynomial, Affine.linePolynomial, Affine.polynomial, h.ha₁, h.ha₃, h.ha₂,
    h.ha₄, h.ha₆]
  simp only [map_neg, map_add, map_mul, map_sub, map_zero, zero_mul, zero_add, add_zero]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_neg, eval_zero]
  ring

/-! ### The local descent map attached to one root -/

open Classical in
/-- `δₑ` on `x`-coordinates. -/
noncomputable def delta (e e' e'' x : F) : SqClass F :=
  if x = e then sqClass ((e - e') * (e - e'')) else sqClass (x - e)

lemma delta_self : delta e e' e'' e = sqClass ((e - e') * (e - e'')) := by
  unfold delta; simp

lemma delta_of_ne {x : F} (hx : x ≠ e) : delta e e' e'' x = sqClass (x - e) := by
  unfold delta; simp [hx]

lemma delta_triple_aux (he' : e ≠ e') (he'' : e ≠ e'') {ℓ m x₂ x₃ : F}
    (hid : (X - C e) * (X - C e') * (X - C e'') - (C ℓ * X + C m) ^ 2 =
      (X - C e) * (X - C x₂) * (X - C x₃)) :
    delta e e' e'' e * delta e e' e'' x₂ * delta e e' e'' x₃ = 1 := by
  have hev := congrArg (eval e) hid
  simp only [eval_sub, eval_mul, eval_X, eval_C, eval_pow, eval_add, sub_self, zero_mul,
    zero_sub, neg_eq_zero] at hev
  have hm : m = -(ℓ * e) := by linear_combination pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hev
  have hL : C ℓ * X + C m = C ℓ * (X - C e) := by
    rw [hm]; simp only [map_neg, map_mul]; ring
  rw [hL] at hid
  have h0 : (X - C e) * ((X - C e') * (X - C e'') - C ℓ ^ 2 * (X - C e) -
      (X - C x₂) * (X - C x₃)) = 0 := by linear_combination hid
  have h1 := (mul_eq_zero.1 h0).resolve_left (X_sub_C_ne_zero e)
  have hg := congrArg (eval e) h1
  simp only [eval_sub, eval_mul, eval_X, eval_C, eval_pow, sub_self, mul_zero, sub_zero,
    eval_zero] at hg
  have hne : (e - e') * (e - e'') ≠ 0 := mul_ne_zero (sub_ne_zero.2 he') (sub_ne_zero.2 he'')
  have hx₂ : x₂ ≠ e := by rintro rfl; apply hne; linear_combination hg
  have hx₃ : x₃ ≠ e := by rintro rfl; apply hne; linear_combination hg
  rw [delta_self, delta_of_ne hx₂, delta_of_ne hx₃]
  have : (e - e') * (e - e'') = (x₂ - e) * (x₃ - e) := by linear_combination hg
  rw [this, sqClass_mul (sub_ne_zero.2 hx₂) (sub_ne_zero.2 hx₃), mul_assoc]
  exact SqClass.mul_self _

/-- If the line `y = ℓx + m` meets `y² = (x-e)(x-e')(x-e'')` at `x₁, x₂, x₃`, then
`δₑ(x₁) δₑ(x₂) δₑ(x₃) = 1`. -/
lemma delta_triple (he' : e ≠ e') (he'' : e ≠ e'') {ℓ m x₁ x₂ x₃ : F}
    (hid : (X - C e) * (X - C e') * (X - C e'') - (C ℓ * X + C m) ^ 2 =
      (X - C x₁) * (X - C x₂) * (X - C x₃)) :
    delta e e' e'' x₁ * delta e e' e'' x₂ * delta e e' e'' x₃ = 1 := by
  by_cases h₁ : x₁ = e
  · subst h₁; exact delta_triple_aux he' he'' hid
  by_cases h₂ : x₂ = e
  · subst h₂
    have := delta_triple_aux he' he'' (x₂ := x₁) (x₃ := x₃) (by rw [hid]; ring)
    rw [← this]; ac_rfl
  by_cases h₃ : x₃ = e
  · subst h₃
    have := delta_triple_aux he' he'' (x₂ := x₁) (x₃ := x₂) (by rw [hid]; ring)
    rw [← this]; ac_rfl
  have hev := congrArg (eval e) hid
  simp only [eval_sub, eval_mul, eval_X, eval_C, eval_pow, eval_add, sub_self, zero_mul,
    zero_sub] at hev
  rw [delta_of_ne h₁, delta_of_ne h₂, delta_of_ne h₃,
    ← sqClass_mul (sub_ne_zero.2 h₁) (sub_ne_zero.2 h₂),
    ← sqClass_mul (mul_ne_zero (sub_ne_zero.2 h₁) (sub_ne_zero.2 h₂)) (sub_ne_zero.2 h₃)]
  have : (x₁ - e) * (x₂ - e) * (x₃ - e) = (ℓ * e + m) ^ 2 := by linear_combination hev
  rw [this, sqClass_sq]

/-! ### The descent map on points -/

variable (W e e' e'') in
/-- `δₑ : W(F) → Fˣ/(Fˣ)²`. -/
noncomputable def deltaPt : W.toAffine.Point → SqClass F
  | .zero => 1
  | .some x _ _ => delta e e' e'' x

@[simp] lemma deltaPt_zero : deltaPt W e e' e'' 0 = 1 := rfl

@[simp] lemma deltaPt_some {x y : F} (h : W.toAffine.Nonsingular x y) :
    deltaPt W e e' e'' (.some x y h) = delta e e' e'' x := rfl

variable [DecidableEq F]

lemma deltaPt_add (h : IsRoots W e e' e'') (he' : e ≠ e') (he'' : e ≠ e'')
    (P Q : W.toAffine.Point) :
    deltaPt W e e' e'' (P + Q) = deltaPt W e e' e'' P * deltaPt W e e' e'' Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · rw [← Point.zero_def, zero_add, deltaPt_zero, one_mul]
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rw [← Point.zero_def, add_zero, deltaPt_zero, mul_one]
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.1 hxy.2, deltaPt_zero, deltaPt_some, deltaPt_some, hxy.1,
      SqClass.mul_self]
  rw [Point.add_some hxy, deltaPt_some, deltaPt_some, deltaPt_some]
  have hid := addPolynomial_slope h₁.1 h₂.1 hxy
  rw [h.addPolynomial_eq] at hid
  set ℓ := W.toAffine.slope x₁ x₂ y₁ y₂
  set x₃ := W.toAffine.addX x₁ x₂ ℓ
  have hid' : (X - C e) * (X - C e') * (X - C e'') - (C ℓ * X + C (y₁ - ℓ * x₁)) ^ 2 =
      (X - C x₁) * (X - C x₂) * (X - C x₃) := by linear_combination -hid
  have t := delta_triple he' he'' hid'
  rw [eq_inv_of_mul_eq_one_right t, SqClass.inv_eq]

variable (W e e' e'') in
/-- `δₑ` as a homomorphism `W(F) →+ Additive (Fˣ/(Fˣ)²)`. -/
noncomputable def deltaHom (h : IsRoots W e e' e'') (he' : e ≠ e') (he'' : e ≠ e'') :
    W.toAffine.Point →+ Additive (SqClass F) where
  toFun P := Additive.ofMul (deltaPt W e e' e'' P)
  map_zero' := rfl
  map_add' P Q := by rw [deltaPt_add h he' he'']; rfl

/-! ### The kernel of `(δ_{e₁}, δ_{e₂})` is `2 W(F)` -/

variable {e₁ e₂ e₃ : F}

lemma exists_sqrt_of_delta_eq_one {x : F} (hx : x ≠ e) (h : delta e e' e'' x = 1) :
    ∃ r : F, r ^ 2 = x - e := by
  rw [delta_of_ne hx] at h
  exact (sqClass_eq_one_iff (sub_ne_zero.2 hx)).1 h

lemma exists_sqrt_of_delta_self_eq_one (he' : e ≠ e') (he'' : e ≠ e'')
    (h : delta e e' e'' e = 1) : ∃ r : F, r ^ 2 = (e - e') * (e - e'') := by
  rw [delta_self] at h
  exact (sqClass_eq_one_iff (mul_ne_zero (sub_ne_zero.2 he') (sub_ne_zero.2 he''))).1 h

lemma exists_sqrts (h : IsRoots W e₁ e₂ e₃) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    {x y : F} (hxy : W.toAffine.Equation x y)
    (hd₁ : delta e₁ e₂ e₃ x = 1) (hd₂ : delta e₂ e₁ e₃ x = 1) :
    ∃ r₁ r₂ r₃ : F, r₁ ^ 2 = x - e₁ ∧ r₂ ^ 2 = x - e₂ ∧ r₃ ^ 2 = x - e₃ := by
  have heq := (h.equation_iff x y).1 hxy
  by_cases hx₁ : x = e₁
  · subst hx₁
    obtain ⟨t, ht⟩ := exists_sqrt_of_delta_self_eq_one h₁₂ h₁₃ hd₁
    obtain ⟨s, hs⟩ := exists_sqrt_of_delta_eq_one h₁₂ hd₂
    have hs0 : s ≠ 0 := by rintro rfl; apply h₁₂; linear_combination -hs
    refine ⟨0, s, t / s, by ring, hs, ?_⟩
    rw [div_pow, ht, hs]
    field_simp [sub_ne_zero.2 h₁₂]
  by_cases hx₂ : x = e₂
  · subst hx₂
    obtain ⟨t, ht⟩ := exists_sqrt_of_delta_self_eq_one (Ne.symm h₁₂) h₂₃ hd₂
    obtain ⟨s, hs⟩ := exists_sqrt_of_delta_eq_one hx₁ hd₁
    have hs0 : s ≠ 0 := by rintro rfl; apply hx₁; linear_combination -hs
    refine ⟨s, 0, t / s, hs, by ring, ?_⟩
    rw [div_pow, ht, hs]
    field_simp [sub_ne_zero.2 hx₁]
  obtain ⟨r₁, hr₁⟩ := exists_sqrt_of_delta_eq_one hx₁ hd₁
  obtain ⟨r₂, hr₂⟩ := exists_sqrt_of_delta_eq_one hx₂ hd₂
  by_cases hx₃ : x = e₃
  · exact ⟨r₁, r₂, 0, hr₁, hr₂, by rw [hx₃]; ring⟩
  have hr₁0 : r₁ ≠ 0 := by rintro rfl; apply hx₁; linear_combination -hr₁
  have hr₂0 : r₂ ≠ 0 := by rintro rfl; apply hx₂; linear_combination -hr₂
  refine ⟨r₁, r₂, y / (r₁ * r₂), hr₁, hr₂, ?_⟩
  rw [div_pow, heq, mul_pow, hr₁, hr₂]
  field_simp [sub_ne_zero.2 hx₁, sub_ne_zero.2 hx₂]

lemma exists_sqrts' (h : IsRoots W e₁ e₂ e₃) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    {x y : F} (hxy : W.toAffine.Equation x y)
    (hd₁ : delta e₁ e₂ e₃ x = 1) (hd₂ : delta e₂ e₁ e₃ x = 1) :
    ∃ r₁ r₂ r₃ : F, r₁ ^ 2 = x - e₁ ∧ r₂ ^ 2 = x - e₂ ∧ r₃ ^ 2 = x - e₃ ∧ r₁ * r₂ * r₃ = y := by
  obtain ⟨r₁, r₂, r₃, h₁, h₂, h₃⟩ := exists_sqrts h h₁₂ h₁₃ h₂₃ hxy hd₁ hd₂
  have heq := (h.equation_iff x y).1 hxy
  have : (r₁ * r₂ * r₃) ^ 2 = y ^ 2 := by rw [mul_pow, mul_pow, h₁, h₂, h₃, heq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with h' | h'
  · exact ⟨r₁, r₂, r₃, h₁, h₂, h₃, h'⟩
  · exact ⟨r₁, r₂, -r₃, h₁, h₂, by rw [neg_sq, h₃], by linear_combination -h'⟩

/-- Explicit halving: if `x - eᵢ = rᵢ²` and `r₁r₂r₃ = y`, then `(x, y) = 2R` with
`R = (x + r₁r₂ + r₁r₃ + r₂r₃, (r₁+r₂)(r₁+r₃)(r₂+r₃))`. -/
lemma exists_add_self_eq_some (h : IsRoots W e₁ e₂ e₃) (h2 : (2 : F) ≠ 0) (h₁₂ : e₁ ≠ e₂)
    (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) {x y r₁ r₂ r₃ : F} (hxy : W.toAffine.Nonsingular x y)
    (hr₁ : r₁ ^ 2 = x - e₁) (hr₂ : r₂ ^ 2 = x - e₂) (hr₃ : r₃ ^ 2 = x - e₃)
    (hy : r₁ * r₂ * r₃ = y) :
    ∃ R : W.toAffine.Point, R + R = .some x y hxy := by
  have hΔ := h.Δ_ne_zero h2 h₁₂ h₁₃ h₂₃
  have n12 : r₁ + r₂ ≠ 0 := by
    intro h0; apply h₁₂
    linear_combination hr₁ - hr₂ - (r₁ - r₂) * h0
  have n13 : r₁ + r₃ ≠ 0 := by
    intro h0; apply h₁₃
    linear_combination hr₁ - hr₃ - (r₁ - r₃) * h0
  have n23 : r₂ + r₃ ≠ 0 := by
    intro h0; apply h₂₃
    linear_combination hr₂ - hr₃ - (r₂ - r₃) * h0
  set xR := x + r₁ * r₂ + r₁ * r₃ + r₂ * r₃ with hxR
  set yR := (r₁ + r₂) * (r₁ + r₃) * (r₂ + r₃) with hyR
  have hyR0 : yR ≠ 0 := mul_ne_zero (mul_ne_zero n12 n13) n23
  have he₁ : e₁ = x - r₁ ^ 2 := by linear_combination hr₁
  have he₂ : e₂ = x - r₂ ^ 2 := by linear_combination hr₂
  have he₃ : e₃ = x - r₃ ^ 2 := by linear_combination hr₃
  have hEq : W.toAffine.Equation xR yR := by
    rw [h.equation_iff, he₁, he₂, he₃, hxR, hyR]; ring
  have hR : W.toAffine.Nonsingular xR yR :=
    (W.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).1 hEq
  have hneg : W.toAffine.negY xR yR = -yR := by
    simp only [Affine.negY, h.ha₁, h.ha₃]; ring
  have hyne : yR ≠ W.toAffine.negY xR yR := by
    rw [hneg]; intro h0; apply hyR0
    have : (2 : F) * yR = 0 := by linear_combination h0
    exact (mul_eq_zero.1 this).resolve_left h2
  refine ⟨.some xR yR hR, ?_⟩
  rw [Point.add_self_of_Y_ne hyne]
  have hden : yR - W.toAffine.negY xR yR = 2 * yR := by rw [hneg]; ring
  have hℓ : W.toAffine.slope xR xR yR yR =
      (3 * xR ^ 2 + 2 * W.a₂ * xR + W.a₄ - W.a₁ * yR) / (2 * yR) := by
    rw [slope_of_Y_ne rfl hyne, hden]
  simp only [Point.some.injEq]
  have hx' : W.toAffine.addX xR xR (W.toAffine.slope xR xR yR yR) = x := by
    rw [hℓ]
    simp only [Affine.addX, h.ha₁, h.ha₂, h.ha₄]
    rw [he₁, he₂, he₃]
    field_simp
    rw [hxR, hyR]
    ring
  refine ⟨hx', ?_⟩
  simp only [Affine.addY, Affine.negY, Affine.negAddY, h.ha₁, h.ha₃]
  rw [hx', hℓ]
  simp only [h.ha₁, h.ha₂, h.ha₄]
  rw [he₁, he₂, he₃, ← hy]
  field_simp
  rw [hxR, hyR]
  ring

/-- If `δ_{e₁}(P) = δ_{e₂}(P) = 1` then `P = 2R` for some `R`. -/
lemma exists_add_self_eq (h : IsRoots W e₁ e₂ e₃) (h2 : (2 : F) ≠ 0) (h₁₂ : e₁ ≠ e₂)
    (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) (P : W.toAffine.Point)
    (hd₁ : deltaPt W e₁ e₂ e₃ P = 1) (hd₂ : deltaPt W e₂ e₁ e₃ P = 1) :
    ∃ R : W.toAffine.Point, R + R = P := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact ⟨0, by rw [add_zero]; rfl⟩
  obtain ⟨r₁, r₂, r₃, hr₁, hr₂, hr₃, hy⟩ := exists_sqrts' h h₁₂ h₁₃ h₂₃ hxy.1 hd₁ hd₂
  exact exists_add_self_eq_some h h2 h₁₂ h₁₃ h₂₃ hxy hr₁ hr₂ hr₃ hy

variable (W e₁ e₂ e₃) in
/-- The complete 2-descent map `W(F) → (Fˣ/(Fˣ)²)²`, `P ↦ (δ_{e₁}(P), δ_{e₂}(P))`. -/
noncomputable def descentHom (h : IsRoots W e₁ e₂ e₃) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃)
    (h₂₃ : e₂ ≠ e₃) : W.toAffine.Point →+ Additive (SqClass F) × Additive (SqClass F) :=
  (deltaHom W e₁ e₂ e₃ h h₁₂ h₁₃).prod (deltaHom W e₂ e₁ e₃ h.swap₁₂ (Ne.symm h₁₂) h₂₃)

lemma ker_descentHom_le (h : IsRoots W e₁ e₂ e₃) (h2 : (2 : F) ≠ 0) (h₁₂ : e₁ ≠ e₂)
    (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) :
    (descentHom W e₁ e₂ e₃ h h₁₂ h₁₃ h₂₃).ker ≤
      (nsmulAddMonoidHom 2 : W.toAffine.Point →+ W.toAffine.Point).range := by
  intro P hP
  rw [AddMonoidHom.mem_ker] at hP
  have hP₁ := congrArg Prod.fst hP
  have hP₂ := congrArg Prod.snd hP
  obtain ⟨R, hR⟩ := exists_add_self_eq h h2 h₁₂ h₁₃ h₂₃ P hP₁ hP₂
  exact ⟨R, by simp [two_nsmul, hR]⟩

/-- Abstract finiteness: if `φ` has finite range and `ker φ ⊆ 2G`, then `2G` has finite index. -/
lemma finiteIndex_two_of_finite_range {G H : Type*} [AddCommGroup G] [AddGroup H] (φ : G →+ H)
    (hker : φ.ker ≤ (nsmulAddMonoidHom 2 : G →+ G).range) (hfin : (Set.range φ).Finite) :
    (nsmulAddMonoidHom 2 : G →+ G).range.FiniteIndex := by
  haveI : Finite φ.range := by
    rw [← AddMonoidHom.coe_range] at hfin
    exact hfin.to_subtype
  exact AddSubgroup.finiteIndex_of_le hker

end BSDTrackA
