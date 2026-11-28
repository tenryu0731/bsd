import BSDTrackA.ZhaoCotZeta

/-!
# `L(E_n, 1)` as a finite sum of Weierstrass `ζ` division values of `ℤ[i]`

For odd squarefree `n`, `N = 4n` and `z_p = (p₁ + p₂ i)/N`:
`Ln n 1 = (π/N) Σ_p Ψn n p · (Re ζ(z_p) - π p₁/N) / π`.
-/

open Complex PeriodPair
open scoped Real

noncomputable section

namespace BSDTrackA.KronZ

open BSDTrackA.Zhao BSDTrackA.ZhaoW BSDTrackA.WZeta ThetaZMod Family CM32

variable {n : ℕ}

lemma fst_ne_zero_of_Ψn [NeZero n] {p : ZMod (4 * n) × ZMod (4 * n)} (h : Ψn n p ≠ 0) :
    p.1 ≠ 0 := by
  rintro h0
  apply h
  simp [Ψn, Φ₄, h0, map_zero, show (0 : ZMod 4) ≠ 1 by decide, show (0 : ZMod 4) ≠ 3 by decide]

lemma not_int_of_ne_zero [NeZero n] {x : ZMod (4 * n)} (hx : x ≠ 0) (k : ℤ) :
    (x.val : ℝ) / ((4 * n : ℕ) : ℝ) ≠ k := by
  have hN : 0 < 4 * n := by have := NeZero.ne n; omega
  have : NeZero (4 * n) := ⟨hN.ne'⟩
  have h1 : 0 < x.val := (ZMod.val_pos).2 hx
  have h2 : x.val < 4 * n := ZMod.val_lt x
  have hN' : (0 : ℝ) < ((4 * n : ℕ) : ℝ) := by exact_mod_cast hN
  intro h
  rw [div_eq_iff hN'.ne'] at h
  have h1' : (0 : ℝ) < x.val := by exact_mod_cast h1
  have h2' : (x.val : ℝ) < ((4 * n : ℕ) : ℝ) := by exact_mod_cast h2
  rcases le_or_gt k 0 with hk | hk
  · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    nlinarith
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith

/-- **`L(E_n, 1)` via `ζ` of `ℤ[i]`.** -/
theorem Ln_one_eq_sum_zeta (hsq : Squarefree n) (hn : Odd n) :
    haveI : NeZero n := ⟨by rintro rfl; simp at hn⟩
    Ln n hsq hn 1 = ((π / ((4 * n : ℕ) : ℝ) : ℝ) : ℂ) *
      ∑ p : ZMod (4 * n) × ZMod (4 * n), Ψn n p *
        ((((zeta Lg ((((p.1.val : ℝ) / ((4 * n : ℕ) : ℝ) : ℝ) : ℂ) +
            ((p.2.val : ℝ) / ((4 * n : ℕ) : ℝ) : ℝ) * I)).re -
          π * ((p.1.val : ℝ) / ((4 * n : ℕ) : ℝ))) / π : ℝ) : ℂ) := by
  have : NeZero n := ⟨by rintro rfl; simp at hn⟩
  rw [Ln_one_eq_sum_classes hsq hn]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h : Ψn n p = 0
  · rw [h, zero_mul, zero_mul]
  · congr 1
    have ha := not_int_of_ne_zero (fst_ne_zero_of_Ψn h)
    rw [cl1, cl2, Zc_one_eq_zeta ha]

end BSDTrackA.KronZ
