import BSDTrackA.RatDescent

/-!
# Examples

The congruent number curve `y² = x³ - x = (x + 1) x (x - 1)` has finitely generated
Mordell–Weil group over `ℚ`.
-/

namespace BSDTrackA

/-- `y² = x³ - x` as a Weierstrass curve over `ℚ` (Mathlib's structure, coefficients given
directly). -/
def congruentNumberCurve : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

example : AddGroup.FG congruentNumberCurve.toAffine.Point :=
  mordellWeil (e₁ := -1) (e₂ := 0) (e₃ := 1)
    ⟨rfl, rfl, by norm_num [congruentNumberCurve], by norm_num [congruentNumberCurve],
      by norm_num [congruentNumberCurve]⟩ (by norm_num) (by norm_num) (by norm_num)

end BSDTrackA
