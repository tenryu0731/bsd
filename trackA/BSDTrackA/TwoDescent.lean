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

/-- The `2`-division polynomial `4x³ + b₂x² + 2b₄x + b₆` of `W` equals
`4(x - e)(x - e')(x - e'')`, i.e. `W` has full `2`-torsion with `x`-coordinates `e, e', e''`.
(No restriction on `a₁, a₃`.) -/
structure IsRoots (W : WeierstrassCurve F) (e e' e'' : F) : Prop where
  hb₂ : W.b₂ = -4 * (e + e' + e'')
  hb₄ : W.b₄ = 2 * (e * e' + e * e'' + e' * e'')
  hb₆ : W.b₆ = -4 * (e * e' * e'')

lemma isRoots_ofRoots (e₁ e₂ e₃ : F) : IsRoots (ofRoots e₁ e₂ e₃) e₁ e₂ e₃ := by
  constructor <;> simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    ofRoots] <;> ring

variable {W : WeierstrassCurve F} {e e' e'' : F}

lemma IsRoots.swap₁₂ (h : IsRoots W e e' e'') : IsRoots W e' e e'' :=
  ⟨by rw [h.hb₂]; ring, by rw [h.hb₄]; ring, by rw [h.hb₆]; ring⟩

lemma IsRoots.swap₂₃ (h : IsRoots W e e' e'') : IsRoots W e e'' e' :=
  ⟨by rw [h.hb₂]; ring, by rw [h.hb₄]; ring, by rw [h.hb₆]; ring⟩

lemma IsRoots.f₂ (h : IsRoots W e e' e'') : W.a₁ ^ 2 + 4 * W.a₂ = -4 * (e + e' + e'') := by
  rw [← h.hb₂]; rfl

lemma IsRoots.f₄ (h : IsRoots W e e' e'') :
    2 * W.a₄ + W.a₁ * W.a₃ = 2 * (e * e' + e * e'' + e' * e'') := by
  rw [← h.hb₄]; rfl

lemma IsRoots.f₆ (h : IsRoots W e e' e'') : W.a₃ ^ 2 + 4 * W.a₆ = -4 * (e * e' * e'') := by
  rw [← h.hb₆]; rfl

lemma IsRoots.equation_iff (h : IsRoots W e e' e'') (h2 : (2 : F) ≠ 0) (x y : F) :
    W.toAffine.Equation x y ↔
      (2 * y + W.a₁ * x + W.a₃) ^ 2 = 4 * ((x - e) * (x - e') * (x - e'')) := by
  rw [Affine.equation_iff]
  have f₂ := h.f₂; have f₄ := h.f₄; have f₆ := h.f₆
  constructor
  · intro hh
    linear_combination 4 * hh + x ^ 2 * f₂ + 2 * x * f₄ + f₆
  · intro hh
    have h4 : (4 : F) ≠ 0 := by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2
    apply mul_left_cancel₀ h4
    linear_combination hh - x ^ 2 * f₂ - 2 * x * f₄ - f₆

lemma IsRoots.Δ_eq (h : IsRoots W e e' e'') (h2 : (2 : F) ≠ 0) :
    W.Δ = 16 * ((e - e') * (e - e'') * (e' - e'')) ^ 2 := by
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have hrel := W.b_relation
  apply mul_left_cancel₀ h4
  rw [WeierstrassCurve.Δ]
  rw [h.hb₂, h.hb₄, h.hb₆] at hrel ⊢
  linear_combination (-(-4 * (e + e' + e'')) ^ 2) * hrel

lemma IsRoots.Δ_ne_zero (h : IsRoots W e e' e'') (h2 : (2 : F) ≠ 0) (h₁ : e ≠ e')
    (h₂ : e ≠ e'') (h₃ : e' ≠ e'') : W.Δ ≠ 0 := by
  rw [h.Δ_eq h2]
  have h16 : (16 : F) = 2 ^ 4 := by norm_num
  refine mul_ne_zero (by rw [h16]; exact pow_ne_zero _ h2) (pow_ne_zero _ ?_)
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 h₁) (sub_ne_zero.2 h₂)) (sub_ne_zero.2 h₃)

lemma IsRoots.addPolynomial_eq (h : IsRoots W e e' e'') (x y ℓ : F) :
    4 * W.toAffine.addPolynomial x y ℓ =
      (C (2 * ℓ + W.a₁) * X + C (2 * (y - ℓ * x) + W.a₃)) ^ 2 -
        4 * ((X - C e) * (X - C e') * (X - C e'')) := by
  rw [Affine.addPolynomial, Affine.linePolynomial, Affine.polynomial]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  have f₂ := congrArg C h.f₂; have f₄ := congrArg C h.f₄; have f₆ := congrArg C h.f₆
  simp only [map_add, map_mul, map_pow, map_neg, map_sub, map_ofNat] at f₂ f₄ f₆ ⊢
  linear_combination (-X ^ 2) * f₂ - 2 * X * f₄ - f₆

/-! ### The local descent map attached to one root -/

open Classical in
/-- `δₑ` on `x`-coordinates. -/
noncomputable def delta (e e' e'' x : F) : SqClass F :=
  if x = e then sqClass ((e - e') * (e - e'')) else sqClass (x - e)

lemma delta_self : delta e e' e'' e = sqClass ((e - e') * (e - e'')) := by
  unfold delta; simp

lemma delta_of_ne {x : F} (hx : x ≠ e) : delta e e' e'' x = sqClass (x - e) := by
  unfold delta; simp [hx]

lemma four_ne_zero' (h2 : (2 : F) ≠ 0) : (4 : F) ≠ 0 := by
  have : (4 : F) = 2 * 2 := by norm_num
  rw [this]; exact mul_ne_zero h2 h2

lemma delta_triple_aux (h2 : (2 : F) ≠ 0) (he' : e ≠ e') (he'' : e ≠ e'') {ℓ m x₂ x₃ : F}
    (hid : 4 * ((X - C e) * (X - C e') * (X - C e'')) - (C ℓ * X + C m) ^ 2 =
      4 * ((X - C e) * (X - C x₂) * (X - C x₃))) :
    delta e e' e'' e * delta e e' e'' x₂ * delta e e' e'' x₃ = 1 := by
  have hev := congrArg (eval e) hid
  simp only [eval_sub, eval_mul, eval_X, eval_C, eval_pow, eval_add, eval_ofNat, sub_self,
    zero_mul, mul_zero, zero_sub, neg_eq_zero] at hev
  have hm : m = -(ℓ * e) := by linear_combination pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hev
  have hL : C ℓ * X + C m = C ℓ * (X - C e) := by
    rw [hm]; simp only [map_neg, map_mul]; ring
  rw [hL] at hid
  have h0 : (X - C e) * (4 * ((X - C e') * (X - C e'')) - C ℓ ^ 2 * (X - C e) -
      4 * ((X - C x₂) * (X - C x₃))) = 0 := by linear_combination hid
  have h1 := (mul_eq_zero.1 h0).resolve_left (X_sub_C_ne_zero e)
  have hg := congrArg (eval e) h1
  simp only [eval_sub, eval_mul, eval_X, eval_C, eval_pow, eval_ofNat, sub_self, mul_zero,
    sub_zero, eval_zero] at hg
  have hg' : (e - e') * (e - e'') = (e - x₂) * (e - x₃) :=
    mul_left_cancel₀ (four_ne_zero' h2) (by linear_combination hg)
  have hne : (e - e') * (e - e'') ≠ 0 := mul_ne_zero (sub_ne_zero.2 he') (sub_ne_zero.2 he'')
  have hx₂ : x₂ ≠ e := by rintro rfl; apply hne; linear_combination hg'
  have hx₃ : x₃ ≠ e := by rintro rfl; apply hne; linear_combination hg'
  rw [delta_self, delta_of_ne hx₂, delta_of_ne hx₃]
  have : (e - e') * (e - e'') = (x₂ - e) * (x₃ - e) := by linear_combination hg'
  rw [this, sqClass_mul (sub_ne_zero.2 hx₂) (sub_ne_zero.2 hx₃), mul_assoc]
  exact SqClass.mul_self _

/-- If a line meets `(2y + a₁x + a₃)² = 4(x-e)(x-e')(x-e'')` at `x₁, x₂, x₃`, then
`δₑ(x₁) δₑ(x₂) δₑ(x₃) = 1`. -/
lemma delta_triple (h2 : (2 : F) ≠ 0) (he' : e ≠ e') (he'' : e ≠ e'') {ℓ m x₁ x₂ x₃ : F}
    (hid : 4 * ((X - C e) * (X - C e') * (X - C e'')) - (C ℓ * X + C m) ^ 2 =
      4 * ((X - C x₁) * (X - C x₂) * (X - C x₃))) :
    delta e e' e'' x₁ * delta e e' e'' x₂ * delta e e' e'' x₃ = 1 := by
  by_cases h₁ : x₁ = e
  · subst h₁; exact delta_triple_aux h2 he' he'' hid
  by_cases h₂ : x₂ = e
  · subst h₂
    have := delta_triple_aux h2 he' he'' (x₂ := x₁) (x₃ := x₃) (by rw [hid]; ring)
    rw [← this]; ac_rfl
  by_cases h₃ : x₃ = e
  · subst h₃
    have := delta_triple_aux h2 he' he'' (x₂ := x₁) (x₃ := x₂) (by rw [hid]; ring)
    rw [← this]; ac_rfl
  have hev := congrArg (eval e) hid
  simp only [eval_sub, eval_mul, eval_X, eval_C, eval_pow, eval_add, eval_ofNat, sub_self,
    zero_mul, mul_zero, zero_sub] at hev
  rw [delta_of_ne h₁, delta_of_ne h₂, delta_of_ne h₃,
    ← sqClass_mul (sub_ne_zero.2 h₁) (sub_ne_zero.2 h₂),
    ← sqClass_mul (mul_ne_zero (sub_ne_zero.2 h₁) (sub_ne_zero.2 h₂)) (sub_ne_zero.2 h₃)]
  have : (x₁ - e) * (x₂ - e) * (x₃ - e) = ((ℓ * e + m) / 2) ^ 2 := by
    rw [div_pow]
    field_simp
    linear_combination hev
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

lemma deltaPt_add (h : IsRoots W e e' e'') (h2 : (2 : F) ≠ 0) (he' : e ≠ e') (he'' : e ≠ e'')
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
  set ℓ := W.toAffine.slope x₁ x₂ y₁ y₂
  have h4 := h.addPolynomial_eq x₁ y₁ ℓ
  set x₃ := W.toAffine.addX x₁ x₂ ℓ
  have hid' : 4 * ((X - C e) * (X - C e') * (X - C e'')) -
      (C (2 * ℓ + W.a₁) * X + C (2 * (y₁ - ℓ * x₁) + W.a₃)) ^ 2 =
      4 * ((X - C x₁) * (X - C x₂) * (X - C x₃)) := by linear_combination h4 - 4 * hid
  have t := delta_triple h2 he' he'' hid'
  rw [eq_inv_of_mul_eq_one_right t, SqClass.inv_eq]

variable (W e e' e'') in
/-- `δₑ` as a homomorphism `W(F) →+ Additive (Fˣ/(Fˣ)²)`. -/
noncomputable def deltaHom (h : IsRoots W e e' e'') (h2 : (2 : F) ≠ 0) (he' : e ≠ e')
    (he'' : e ≠ e'') : W.toAffine.Point →+ Additive (SqClass F) where
  toFun P := Additive.ofMul (deltaPt W e e' e'' P)
  map_zero' := rfl
  map_add' P Q := by rw [deltaPt_add h h2 he' he'']; rfl

/-! ### The kernel of `(δ_{e₁}, δ_{e₂})` is `2 W(F)` -/

variable {e₁ e₂ e₃ : F}

omit [DecidableEq F] in
lemma exists_sqrt_of_delta_eq_one {x : F} (hx : x ≠ e) (h : delta e e' e'' x = 1) :
    ∃ r : F, r ^ 2 = x - e := by
  rw [delta_of_ne hx] at h
  exact (sqClass_eq_one_iff (sub_ne_zero.2 hx)).1 h

omit [DecidableEq F] in
lemma exists_sqrt_of_delta_self_eq_one (he' : e ≠ e') (he'' : e ≠ e'')
    (h : delta e e' e'' e = 1) : ∃ r : F, r ^ 2 = (e - e') * (e - e'') := by
  rw [delta_self] at h
  exact (sqClass_eq_one_iff (mul_ne_zero (sub_ne_zero.2 he') (sub_ne_zero.2 he''))).1 h

omit [DecidableEq F] in
lemma exists_sqrts (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    {x y : F} (heq : y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃))
    (hd₁ : delta e₁ e₂ e₃ x = 1) (hd₂ : delta e₂ e₁ e₃ x = 1) :
    ∃ r₁ r₂ r₃ : F, r₁ ^ 2 = x - e₁ ∧ r₂ ^ 2 = x - e₂ ∧ r₃ ^ 2 = x - e₃ := by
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

omit [DecidableEq F] in
lemma exists_sqrts' (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    {x y : F} (heq : y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃))
    (hd₁ : delta e₁ e₂ e₃ x = 1) (hd₂ : delta e₂ e₁ e₃ x = 1) :
    ∃ r₁ r₂ r₃ : F, r₁ ^ 2 = x - e₁ ∧ r₂ ^ 2 = x - e₂ ∧ r₃ ^ 2 = x - e₃ ∧ r₁ * r₂ * r₃ = y := by
  obtain ⟨r₁, r₂, r₃, h₁, h₂, h₃⟩ := exists_sqrts h₁₂ h₁₃ h₂₃ heq hd₁ hd₂
  have : (r₁ * r₂ * r₃) ^ 2 = y ^ 2 := by rw [mul_pow, mul_pow, h₁, h₂, h₃, heq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with h' | h'
  · exact ⟨r₁, r₂, r₃, h₁, h₂, h₃, h'⟩
  · exact ⟨r₁, r₂, -r₃, h₁, h₂, by rw [neg_sq, h₃], by linear_combination -h'⟩

/-- Explicit halving: if `x - eᵢ = rᵢ²` and `r₁r₂r₃ = y + (a₁x + a₃)/2`, then `(x, y) = 2R` with
`x(R) = x + r₁r₂ + r₁r₃ + r₂r₃`, `y(R) = (r₁+r₂)(r₁+r₃)(r₂+r₃) - (a₁ x(R) + a₃)/2`. -/
lemma exists_add_self_eq_some (h : IsRoots W e₁ e₂ e₃) (h2 : (2 : F) ≠ 0) (h₁₂ : e₁ ≠ e₂)
    (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) {x y r₁ r₂ r₃ : F} (hxy : W.toAffine.Nonsingular x y)
    (hr₁ : r₁ ^ 2 = x - e₁) (hr₂ : r₂ ^ 2 = x - e₂) (hr₃ : r₃ ^ 2 = x - e₃)
    (hy : r₁ * r₂ * r₃ = (2 * y + W.a₁ * x + W.a₃) / 2) :
    ∃ R : W.toAffine.Point, R + R = .some x y hxy := by
  have hΔ := h.Δ_ne_zero h2 h₁₂ h₁₃ h₂₃
  have h4 := four_ne_zero' h2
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
  set tR := (r₁ + r₂) * (r₁ + r₃) * (r₂ + r₃) with htR
  set yR := tR - (W.a₁ * xR + W.a₃) / 2 with hyR
  have htR0 : tR ≠ 0 := mul_ne_zero (mul_ne_zero n12 n13) n23
  have he₁ : e₁ = x - r₁ ^ 2 := by linear_combination hr₁
  have he₂ : e₂ = x - r₂ ^ 2 := by linear_combination hr₂
  have he₃ : e₃ = x - r₃ ^ 2 := by linear_combination hr₃
  have hy' : y = r₁ * r₂ * r₃ - (W.a₁ * x + W.a₃) / 2 := by
    rw [hy]; field_simp; ring
  have ha₂ : W.a₂ = -(e₁ + e₂ + e₃) - W.a₁ ^ 2 / 4 := by
    have := h.f₂; field_simp; linear_combination this
  have ha₄ : W.a₄ = (e₁ * e₂ + e₁ * e₃ + e₂ * e₃) - W.a₁ * W.a₃ / 2 := by
    have := h.f₄; field_simp; linear_combination this
  have hEq : W.toAffine.Equation xR yR := by
    rw [h.equation_iff h2, he₁, he₂, he₃, hyR, hxR, htR]; field_simp; ring
  have hR : W.toAffine.Nonsingular xR yR :=
    (W.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).1 hEq
  have hden : yR - W.toAffine.negY xR yR = 2 * tR := by
    simp only [Affine.negY, hyR]; field_simp; ring
  have hyne : yR ≠ W.toAffine.negY xR yR := by
    intro h0; apply htR0
    have : (2 : F) * tR = 0 := by rw [← hden]; exact sub_eq_zero.2 h0
    exact (mul_eq_zero.1 this).resolve_left h2
  refine ⟨.some xR yR hR, ?_⟩
  rw [Point.add_self_of_Y_ne hyne]
  have hℓ : W.toAffine.slope xR xR yR yR =
      (3 * xR ^ 2 + 2 * W.a₂ * xR + W.a₄ - W.a₁ * yR) / (2 * tR) := by
    rw [slope_of_Y_ne rfl hyne, hden]
  simp only [Point.some.injEq]
  have hx' : W.toAffine.addX xR xR (W.toAffine.slope xR xR yR yR) = x := by
    rw [hℓ]
    simp only [Affine.addX]
    rw [ha₂, ha₄, hyR, he₁, he₂, he₃]
    field_simp
    rw [hxR, htR]
    ring
  refine ⟨hx', ?_⟩
  simp only [Affine.addY, Affine.negY, Affine.negAddY]
  rw [hx', hℓ, ha₂, ha₄, hy', hyR, he₁, he₂, he₃]
  field_simp
  rw [hxR, htR]
  ring

/-- If `δ_{e₁}(P) = δ_{e₂}(P) = 1` then `P = 2R` for some `R`. -/
lemma exists_add_self_eq (h : IsRoots W e₁ e₂ e₃) (h2 : (2 : F) ≠ 0) (h₁₂ : e₁ ≠ e₂)
    (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) (P : W.toAffine.Point)
    (hd₁ : deltaPt W e₁ e₂ e₃ P = 1) (hd₂ : deltaPt W e₂ e₁ e₃ P = 1) :
    ∃ R : W.toAffine.Point, R + R = P := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact ⟨0, by rw [add_zero]; rfl⟩
  have heq := (h.equation_iff h2 x y).1 hxy.1
  have heq' : ((2 * y + W.a₁ * x + W.a₃) / 2) ^ 2 = (x - e₁) * (x - e₂) * (x - e₃) := by
    rw [div_pow, heq]; field_simp; ring
  obtain ⟨r₁, r₂, r₃, hr₁, hr₂, hr₃, hy⟩ := exists_sqrts' h₁₂ h₁₃ h₂₃ heq' hd₁ hd₂
  exact exists_add_self_eq_some h h2 h₁₂ h₁₃ h₂₃ hxy hr₁ hr₂ hr₃ hy

variable (W e₁ e₂ e₃) in
/-- The complete 2-descent map `W(F) → (Fˣ/(Fˣ)²)²`, `P ↦ (δ_{e₁}(P), δ_{e₂}(P))`. -/
noncomputable def descentHom (h : IsRoots W e₁ e₂ e₃) (h2 : (2 : F) ≠ 0) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃)
    (h₂₃ : e₂ ≠ e₃) : W.toAffine.Point →+ Additive (SqClass F) × Additive (SqClass F) :=
  (deltaHom W e₁ e₂ e₃ h h2 h₁₂ h₁₃).prod (deltaHom W e₂ e₁ e₃ h.swap₁₂ h2 (Ne.symm h₁₂) h₂₃)

lemma ker_descentHom_le (h : IsRoots W e₁ e₂ e₃) (h2 : (2 : F) ≠ 0) (h₁₂ : e₁ ≠ e₂)
    (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) :
    (descentHom W e₁ e₂ e₃ h h2 h₁₂ h₁₃ h₂₃).ker ≤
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
