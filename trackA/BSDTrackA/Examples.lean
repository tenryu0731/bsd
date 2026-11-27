import BSDTrackA.RatDescent

/-!
# Examples

* The congruent number curve `y² = x³ - x = (x + 1) x (x - 1)`.
* The curve `y² + xy + y = x³ + x² - 10x - 10` (LMFDB 15.a1, Cremona 15a1), whose
  2-division polynomial `4x³ + 5x² - 38x - 39 = 4(x + 1)(x - 3)(x + 13/4)` splits over `ℚ`
  (here `a₁, a₃ ≠ 0`).

Both have finitely generated Mordell–Weil group over `ℚ`.
-/

namespace BSDTrackA

open WeierstrassCurve

/-- `y² = x³ - x`. -/
def congruentNumberCurve : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

example : AddGroup.FG congruentNumberCurve.toAffine.Point :=
  mordellWeil (e₁ := -1) (e₂ := 0) (e₃ := 1)
    (by constructor <;> simp [b₂, b₄, b₆, congruentNumberCurve])
    (by norm_num) (by norm_num) (by norm_num)

/-- `y² + xy + y = x³ + x² - 10x - 10` (LMFDB 15.a1). -/
def curve15a1 : WeierstrassCurve ℚ := ⟨1, 1, 1, -10, -10⟩

example : AddGroup.FG curve15a1.toAffine.Point :=
  mordellWeil (e₁ := -1) (e₂ := 3) (e₃ := -13 / 4)
    (by constructor <;> simp [b₂, b₄, b₆, curve15a1] <;> norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end BSDTrackA
