import BSDTrackA.FamilySymm

/-!
# Mod-8 tables for the even twists `y² = x³ - (2m)² x`

`e(k/8) = α k + β k · (√2/2) + i (γ k + δ k · (√2/2))`. The pairing identity for the dual of
the mod-8 primary weight `Φ8 = Φ₄ · χ₈(x₁² + x₂²)` is reduced to four integer identities over
`ZMod 8`, checked by `decide`.
-/

namespace BSDTrackA.Family

def α8 : ZMod 8 → ℤ := ![1, 0, 0, 0, -1, 0, 0, 0]
def β8 : ZMod 8 → ℤ := ![0, 1, 0, -1, 0, -1, 0, 1]
def γ8 : ZMod 8 → ℤ := ![0, 0, 1, 0, 0, 0, -1, 0]
def δ8 : ZMod 8 → ℤ := ![0, 1, 0, 1, 0, -1, 0, -1]

/-- `χ₈` table. -/
def ch8 : ZMod 8 → ℤ := ![0, 1, 0, -1, 0, -1, 0, 1]

/-- Reduction mod 4. -/
def r84 (a : ZMod 8) : ZMod 4 := (a.val : ZMod 4)

/-- The mod-8 primary weight `Φ₄ · χ₈(N)`. -/
def Φ8i (a b : ZMod 8) : ℤ := Φi (r84 a) (r84 b) * ch8 (a ^ 2 + b ^ 2)

/-- Its support: `+1` at `(1,0),(1,4),(5,0),(5,4)`, `-1` at `(3,2),(3,6),(7,2),(7,6)`. -/
def D8 (f : ZMod 8 → ℤ) (z1 z2 : ZMod 8) : ℤ :=
  f z1 + f (z1 + 4 * z2) + f (5 * z1) + f (5 * z1 + 4 * z2)
    - f (3 * z1 + 2 * z2) - f (3 * z1 + 6 * z2) - f (7 * z1 + 2 * z2) - f (7 * z1 + 6 * z2)

/-- Target weight: `[2 ∣ a, 4 ∣ b] χ₄(a/2)`. -/
def Q8 (a b : ZMod 8) : ℤ :=
  if a.val % 2 = 0 ∧ b.val % 4 = 0 then sn4 ((a.val / 2 : ℕ) : ZMod 4) else 0

lemma pair8_γ : ∀ a b c : ZMod 8, c.val % 2 = 1 →
    D8 γ8 (c * a) (c * b) - D8 γ8 (c * -a) (c * b) = 16 * sn4 (r84 c) * Q8 a b := by
  decide +kernel

lemma pair8_δ : ∀ a b c : ZMod 8, c.val % 2 = 1 →
    D8 δ8 (c * a) (c * b) - D8 δ8 (c * -a) (c * b) = 0 := by
  decide +kernel

lemma pair8_α : ∀ a b c : ZMod 8, c.val % 2 = 1 →
    D8 α8 (c * a) (c * b) - D8 α8 (c * -a) (c * b) = 0 := by
  decide +kernel

lemma pair8_β : ∀ a b c : ZMod 8, c.val % 2 = 1 →
    D8 β8 (c * a) (c * b) - D8 β8 (c * -a) (c * b) = 0 := by
  decide +kernel

end BSDTrackA.Family
