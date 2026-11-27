import BSDTrackA.ThetaZMod
import BSDTrackA.TwistCRT
import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-!
# The dual weight of the twisted level-`32 n²` theta kernel

For `N = 4 n` (`n` odd squarefree) and `Ψ = Φ₄ ⊗ jw n`, where `Φ₄` cuts out the primary residues
`α ≡ 1 mod (2 + 2i)` and `jw n x = J(x₁² + x₂² | n)`, the 2D dual weight is
`dual2 Ψ y = (e₄(c y₁) + e₄(3 c y₁ + 2 c y₂)) · n · jw n y` with `c = n⁻¹ mod 4`. After pairing
`y` with `(-y₁, y₂)`, the weight `(-i y₁) · dual2 Ψ y` becomes `2 n χ₄(n) y₁ χ₄(y₁) χ₄(y₂)² jw n y`.
-/

open Complex

namespace BSDTrackA.Family

open ThetaZMod TwistCRT

lemma dual2_eq_dftN {N : ℕ} [NeZero N] (Ψ : ZMod N × ZMod N → ℂ) (y : ℤ × ℤ) :
    dual2 Ψ y = dftN N Ψ ((y.1 : ZMod N), (y.2 : ZMod N)) := by
  unfold dual2 dftN
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  rw [show p.1 * (y.1 : ZMod N) + p.2 * (y.2 : ZMod N) =
      (((p.1.val : ℤ) * y.1 + (p.2.val : ℤ) * y.2 : ℤ) : ZMod N) by push_cast; simp,
    stdAddChar_intCast, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Primary residues mod 4: `(1, 0)` and `(3, 2)`. -/
noncomputable def Φ₄ (r : ZMod 4 × ZMod 4) : ℂ :=
  (if r = (1, 0) then 1 else 0) + (if r = (3, 2) then 1 else 0)

/-- The standard character of `ZMod 4`. -/
lemma e4_eq (k : ZMod 4) : ZMod.stdAddChar k = I ^ k.val := by
  have hk : k = ((k.val : ℤ) : ZMod 4) := by simp
  conv_lhs => rw [hk]
  rw [stdAddChar_intCast, show 2 * (Real.pi : ℂ) * I * ((k.val : ℤ) : ℂ) / ((4 : ℕ) : ℂ) =
    (k.val : ℕ) * ((Real.pi : ℂ) / 2 * I) by push_cast; ring, Complex.exp_natCast_mul,
    exp_pi_div_two_mul_I]

/-- Cosine and sine tables on `ZMod 4`; `sn4` is also `χ₄`. -/
def cs4 : ZMod 4 → ℤ := ![1, 0, -1, 0]
def sn4 : ZMod 4 → ℤ := ![0, 1, 0, -1]

lemma e4_cs (k : ZMod 4) : ZMod.stdAddChar k = (cs4 k : ℂ) + I * (sn4 k : ℂ) := by
  rw [e4_eq]
  fin_cases k <;> simp [cs4, sn4, ZMod.val, pow_succ, Complex.I_mul_I]

lemma χ₄_eq (k : ZMod 4) : ZMod.χ₄ k = sn4 k := by
  fin_cases k <;> rfl

lemma dftN_Φ₄ (z : ZMod 4 × ZMod 4) :
    dftN 4 Φ₄ z = ZMod.stdAddChar z.1 + ZMod.stdAddChar (3 * z.1 + 2 * z.2) := by
  simp [dftN, Φ₄, add_mul, Finset.sum_add_distrib, ite_mul]

/-- The pointwise pairing identity mod 4. -/
lemma pair_mod4 (a b c m : ZMod 4) (hcm : c * m = 1) :
    -I * (ZMod.stdAddChar (c * a) + ZMod.stdAddChar (3 * (c * a) + 2 * (c * b))) +
      I * (ZMod.stdAddChar (c * -a) + ZMod.stdAddChar (3 * (c * -a) + 2 * (c * b))) =
    4 * (ZMod.χ₄ m : ℂ) * (ZMod.χ₄ a : ℂ) * (ZMod.χ₄ b : ℂ) ^ 2 := by
  have h1 : ∀ a b c m : ZMod 4, c * m = 1 → sn4 (c * a) + sn4 (3 * (c * a) + 2 * (c * b)) -
      sn4 (c * -a) - sn4 (3 * (c * -a) + 2 * (c * b)) = 4 * sn4 m * sn4 a * sn4 b ^ 2 := by
    decide
  have h2 : ∀ a b c m : ZMod 4, c * m = 1 → cs4 (c * -a) + cs4 (3 * (c * -a) + 2 * (c * b)) -
      cs4 (c * a) - cs4 (3 * (c * a) + 2 * (c * b)) = 0 := by
    decide
  have e1 := h1 a b c m hcm
  have e2 := h2 a b c m hcm
  have e1' : ((sn4 (c * a) : ℤ) : ℂ) + (sn4 (3 * (c * a) + 2 * (c * b)) : ℤ) -
      (sn4 (c * -a) : ℤ) - (sn4 (3 * (c * -a) + 2 * (c * b)) : ℤ) =
      4 * (sn4 m : ℤ) * (sn4 a : ℤ) * ((sn4 b : ℤ) : ℂ) ^ 2 := by exact_mod_cast e1
  have e2' : ((cs4 (c * -a) : ℤ) : ℂ) + (cs4 (3 * (c * -a) + 2 * (c * b)) : ℤ) -
      (cs4 (c * a) : ℤ) - (cs4 (3 * (c * a) + 2 * (c * b)) : ℤ) = 0 := by exact_mod_cast e2
  simp only [e4_cs, χ₄_eq]
  linear_combination (norm := skip) e1' + I * e2'
  ring_nf
  simp only [Complex.I_sq]
  ring_nf

end BSDTrackA.Family
