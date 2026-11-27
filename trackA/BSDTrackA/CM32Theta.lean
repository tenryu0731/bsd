import Mathlib.NumberTheory.LSeries.HurwitzZetaOdd
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven

/-!
# Theta functions for the CM newform of level 32

We work on the imaginary axis `τ = i t`. Put
* `thA x = ∑_{k ∈ ℤ} (4k+1) e^{-π (4k+1)² x}` (`= 4 · oddKernel (1/4) (16x)`),
* `thB x = ∑_{m ∈ ℤ} (-1)^m e^{-π m² x}` (`= cosKernel (1/2) x`),
* `thC x = ∑_{n ∈ ℤ} e^{-π (2n+1)² x / 4}` (`= evenKernel (1/2) x`).

The weight-2 newform `f = η(4τ)²η(8τ)²` of level 32 (attached to `y² = x³ - x`) satisfies
`f(it) = thA (2t) · thB (8t)`. Here we prove the one-variable functional equations
* `thA (1 / (16 t)) = 8 t^{3/2} thA t`,
* `thB (1 / (4 t)) = 2 √t · thC (4 t)`.
-/

open Real Complex Set Filter HurwitzZeta

namespace BSDTrackA.CM32

/-- `thA x = 4 · oddKernel (1/4) (16 x) = ∑_{k ∈ ℤ} (4k+1) e^{-π (4k+1)² x}`. -/
noncomputable def thA (x : ℝ) : ℝ := 4 * oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (16 * x)

/-- `thB x = cosKernel (1/2) x = ∑_{m ∈ ℤ} (-1)^m e^{-π m² x}`. -/
noncomputable def thB (x : ℝ) : ℝ := cosKernel ((1 / 2 : ℝ) : UnitAddCircle) x

/-- `thC x = evenKernel (1/2) x = ∑_{n ∈ ℤ} e^{-π (n + 1/2)² x}`. -/
noncomputable def thC (x : ℝ) : ℝ := evenKernel ((1 / 2 : ℝ) : UnitAddCircle) x

lemma hasSum_thA {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℤ ↦ (4 * k + 1 : ℝ) * rexp (-π * (4 * k + 1) ^ 2 * x)) (thA x) := by
  have := (hasSum_int_oddKernel (1 / 4 : ℝ) (by positivity : 0 < 16 * x)).mul_left 4
  refine this.congr_fun fun k ↦ ?_
  rw [← mul_assoc]
  congr 2 <;> ring

lemma hasSum_thC {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℤ ↦ rexp (-π * (2 * n + 1) ^ 2 * x / 4)) (thC x) := by
  refine (hasSum_int_evenKernel (1 / 2 : ℝ) hx).congr_fun fun n ↦ ?_
  congr 1; ring

lemma neg_one_zpow_natAbs (m : ℤ) : ((-1 : ℂ) ^ m) = (-1) ^ m.natAbs := by
  rcases Int.natAbs_eq m with h | h
  · conv_lhs => rw [h]
    rw [zpow_natCast]
  · conv_lhs => rw [h]
    rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]

lemma hasSum_thB {x : ℝ} (hx : 0 < x) :
    HasSum (fun m : ℤ ↦ ((-1 : ℝ) ^ m.natAbs) * rexp (-π * m ^ 2 * x)) (thB x) := by
  rw [← hasSum_ofReal]
  refine (hasSum_int_cosKernel (1 / 2 : ℝ) hx).congr_fun fun m ↦ ?_
  simp only [ofReal_mul, ofReal_pow, ofReal_neg, ofReal_one]
  congr 1
  have : 2 * ↑π * I * ((1 / 2 : ℝ) : ℂ) * (m : ℂ) = (m : ℂ) * (π * I) := by push_cast; ring
  rw [this, Complex.exp_intCast_mul, Complex.exp_pi_mul_I, neg_one_zpow_natAbs]

/-- `sinKernel (1/4) t = 2 · thA t`, by reindexing odd integers as `|4k+1|`. -/
lemma sinKernel_quarter {t : ℝ} (ht : 0 < t) :
    sinKernel ((1 / 4 : ℝ) : UnitAddCircle) t = 2 * thA t := by
  have hs := hasSum_nat_sinKernel (1 / 4 : ℝ) ht
  set g : ℤ → ℕ := fun k ↦ (4 * k + 1).natAbs
  have hg : Function.Injective g := by
    intro a b hab
    simp only [g] at hab
    rcases Int.natAbs_eq_natAbs_iff.1 hab with h | h <;> omega
  have hsin : ∀ n : ℕ, Real.sin (2 * π * (1 / 4) * n) =
      if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0 := by
    intro n
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = r + 4 * q := ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num),
      (Nat.mod_add_div n 4).symm⟩
    have : 2 * π * (1 / 4) * ((r + 4 * q : ℕ) : ℝ) = r * (π / 2) + q * (2 * π) := by
      push_cast; ring
    rw [this, Real.sin_add_nat_mul_two_pi]
    interval_cases r <;> simp [Real.sin_pi_div_two, show (3 : ℝ) * (π / 2) = π / 2 + π by ring,
      Real.sin_add_pi, show (2 : ℝ) * (π / 2) = π by ring]
  have hvan : ∀ n ∉ Set.range g,
      2 * (n : ℝ) * Real.sin (2 * π * (1 / 4) * n) * rexp (-π * n ^ 2 * t) = 0 := by
    intro n hn
    rw [hsin n]
    split_ifs with h1 h3
    · exfalso; apply hn
      exact ⟨(n / 4 : ℕ), by simp only [g]; omega⟩
    · exfalso; apply hn
      exact ⟨-((n / 4 : ℕ) : ℤ) - 1, by simp only [g]; omega⟩
    · simp
  have h2 := (hg.hasSum_iff hvan).2 hs
  have h3 := (hasSum_thA ht).mul_left 2
  refine h2.unique (h3.congr_fun fun k ↦ ?_)
  simp only [g, Function.comp]
  rw [hsin]
  have hcast : ((4 * k + 1).natAbs : ℝ) ^ 2 = (4 * k + 1 : ℝ) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]; push_cast; ring
  rw [hcast]
  rcases le_or_gt 0 k with hk | hk
  · have e : (4 * k + 1).natAbs % 4 = 1 := by omega
    have e' : (((4 * k + 1).natAbs : ℕ) : ℝ) = 4 * k + 1 := by
      have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
      rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; rw [abs_of_nonneg (by linarith)]
    simp only [e, ite_true, e']; ring
  · have e : (4 * k + 1).natAbs % 4 = 3 := by omega
    have e' : (((4 * k + 1).natAbs : ℕ) : ℝ) = -(4 * k + 1) := by
      have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      rw [Nat.cast_natAbs, Int.cast_abs]; push_cast
      rw [abs_of_neg (by linarith)]
    simp only [e, e', show (3 : ℕ) ≠ 1 by norm_num, ite_false, ite_true]; ring

/-- Functional equation of `thA`: `thA (1 / (16 t)) = 8 t^{3/2} thA t`. -/
theorem thA_functional_equation {t : ℝ} (ht : 0 < t) :
    thA (1 / (16 * t)) = 8 * t ^ (3 / 2 : ℝ) * thA t := by
  have h := oddKernel_functional_equation ((1 / 4 : ℝ) : UnitAddCircle) (1 / t)
  rw [one_div_one_div, sinKernel_quarter ht] at h
  have e : (1 / t) ^ (3 / 2 : ℝ) = 1 / t ^ (3 / 2 : ℝ) := by
    rw [Real.div_rpow zero_le_one ht.le, Real.one_rpow]
  rw [e, one_div_one_div] at h
  show 4 * oddKernel _ (16 * (1 / (16 * t))) = _
  rw [show 16 * (1 / (16 * t)) = 1 / t by field_simp, h]
  ring

/-- Functional equation of `thB`: `thB (1 / (4 t)) = 2 √t · thC (4 t)`. -/
theorem thB_functional_equation {t : ℝ} (ht : 0 < t) :
    thB (1 / (4 * t)) = 2 * t ^ (1 / 2 : ℝ) * thC (4 * t) := by
  have h := evenKernel_functional_equation ((1 / 2 : ℝ) : UnitAddCircle) (4 * t)
  rw [thC, h, thB, ← mul_assoc, Real.mul_rpow (by norm_num) ht.le,
    show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num]
  have : (2 * t ^ (1 / 2 : ℝ)) ≠ 0 := by positivity
  field_simp

end BSDTrackA.CM32
