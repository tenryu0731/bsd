import BsdB.ZhaoCM

/-!
# Every point of `y² = x³ - x` is nonsingular when `2 ≠ 0`

Small interface lemma for Track A's `weierstrass_point_equation`: the equation alone gives a
nonsingular point, so `(℘ z / c, ℘' z / (2cv))` is a point of `EK ℂ`.
-/

namespace BsdB.Zhao

open WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type*} [Field K]

theorem nonsingular_of_equation (h20 : (2 : K) ≠ 0) {x y : K} (h : (EK K).Equation x y) :
    (EK K).Nonsingular x y := by
  rw [Wi_nonsingular]
  have he := Wi_equation.mp h
  refine ⟨he, ?_⟩
  by_cases hy : y = 0
  · left
    subst hy
    have hx : x * (x - 1) * (x + 1) = 0 := by linear_combination -he
    intro h3
    rcases mul_eq_zero.mp hx with hx | hx
    · rcases mul_eq_zero.mp hx with hx | hx
      · rw [hx] at h3; norm_num at h3
      · have : x = 1 := by linear_combination hx
        rw [this] at h3; exact h20 (by linear_combination h3)
    · have : x = -1 := by linear_combination hx
      rw [this] at h3; exact h20 (by linear_combination h3)
  · right; exact mul_ne_zero h20 hy

end BsdB.Zhao
