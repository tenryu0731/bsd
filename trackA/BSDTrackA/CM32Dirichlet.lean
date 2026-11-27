import BSDTrackA.CM32FE
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable

/-!
# `Lk` as a lattice Dirichlet series

For `Re s > 3/2`,
`Lk s = ∑_{(p,q) ∈ ℤ²} aco (p,q) / (p² + q²)^s`,
where `aco (p,q) = p` if `p` is odd and `p + q ≡ 1 (mod 4)`, and `0` otherwise. Equivalently
`aco` is supported on `α = p + qi ≡ 1 (mod 2+2i)` and `∑_{N α = n} aco = ∑_{N α = n} α`.
-/

open Real Set Filter Complex

namespace BSDTrackA.CM32

/-- Coefficient attached to `α = p + q i`. -/
def aco (x : ℤ × ℤ) : ℤ := if x.1 % 2 = 0 then 0 else if (x.1 + x.2) % 4 = 1 then x.1 else 0

/-- `N(p + qi) = p² + q²`. -/
def nrm (x : ℤ × ℤ) : ℤ := x.1 ^ 2 + x.2 ^ 2

lemma nrm_nonneg (x : ℤ × ℤ) : 0 ≤ nrm x := by unfold nrm; positivity

lemma aco_eq_zero_or_nrm_pos (x : ℤ × ℤ) : aco x = 0 ∨ 0 < nrm x := by
  by_cases h : x.1 = 0
  · left; simp [aco, h]
  · right; unfold nrm; have : 0 < x.1 ^ 2 := by positivity
    nlinarith [sq_nonneg x.2]

lemma abs_aco_le (x : ℤ × ℤ) : |(aco x : ℝ)| ≤ |(x.1 : ℝ)| := by
  unfold aco; split_ifs <;> simp

/-- The `t`-expansion of `Gk`. -/
lemma hasSum_Gk {t : ℝ} (ht : 0 < t) :
    HasSum (fun x : ℤ × ℤ ↦ (aco x : ℂ) * rexp (-(2 * π * nrm x / c32) * t)) (Gk t : ℂ) := by
  have h := hasSum_uodd_AB (div_pos ht c32_pos)
  rw [← hasSum_ofReal] at h
  refine h.congr_fun fun x ↦ ?_
  simp only [ufun, gw, aco, nrm]
  split_ifs <;> push_cast <;> [simp; skip; simp]
  congr 2; ring

/-- Absolute convergence of the lattice series for `σ > 3/2`. -/
lemma summable_aco_div {σ : ℝ} (hσ : 3 / 2 < σ) :
    Summable (fun x : ℤ × ℤ ↦ ‖(aco x : ℂ)‖ / (2 * π * nrm x / c32) ^ σ) := by
  have hc := c32_pos
  set K := (2 * π / c32) ^ (-σ)
  have hE := EisensteinSeries.summable_one_div_norm_rpow (k := 2 * σ - 1) (by linarith)
  have hE' : Summable (fun x : ℤ × ℤ ↦ (max x.1.natAbs x.2.natAbs : ℝ) ^ (-(2 * σ - 1))) := by
    have := hE.comp_injective (finTwoArrowEquiv ℤ).symm.injective
    refine this.congr fun x ↦ ?_
    simp [EisensteinSeries.norm_eq_max_natAbs]
  refine Summable.of_nonneg_of_le (fun x ↦ by
      have := nrm_nonneg x
      have : (0 : ℝ) ≤ nrm x := by exact_mod_cast this
      positivity) (fun x ↦ ?_) (hE'.mul_left K)
  rcases aco_eq_zero_or_nrm_pos x with h0 | hpos
  · simp only [h0, Int.cast_zero, norm_zero, zero_div]; positivity
  set M : ℝ := max x.1.natAbs x.2.natAbs
  have hN : (0 : ℝ) < nrm x := by exact_mod_cast hpos
  have hM1 : 1 ≤ M := by
    have : x ≠ 0 := by rintro rfl; simp [nrm] at hpos
    have : x.1 ≠ 0 ∨ x.2 ≠ 0 := by
      by_contra h; push Not at h; exact this (Prod.ext h.1 h.2)
    rcases this with h | h
    · exact le_trans (show (1 : ℝ) ≤ x.1.natAbs by exact_mod_cast Int.natAbs_pos.2 h)
        (le_max_left _ _)
    · exact le_trans (show (1 : ℝ) ≤ x.2.natAbs by exact_mod_cast Int.natAbs_pos.2 h)
        (le_max_right _ _)
  have hM0 : 0 < M := by linarith
  have h1 : ‖(aco x : ℂ)‖ ≤ M := by
    rw [Complex.norm_intCast]
    refine (abs_aco_le x).trans ?_
    have : |(x.1 : ℝ)| = (x.1.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [this]
    exact le_max_left _ _
  have h2 : M ^ 2 ≤ nrm x := by
    simp only [nrm]; push_cast
    rcases le_total x.1.natAbs x.2.natAbs with h | h
    · rw [show M = x.2.natAbs from max_eq_right (by exact_mod_cast h)]
      have : ((x.2.natAbs : ℝ)) ^ 2 = (x.2 : ℝ) ^ 2 := by
        rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
      nlinarith [sq_nonneg (x.1 : ℝ)]
    · rw [show M = x.1.natAbs from max_eq_left (by exact_mod_cast h)]
      have : ((x.1.natAbs : ℝ)) ^ 2 = (x.1 : ℝ) ^ 2 := by
        rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
      nlinarith [sq_nonneg (x.2 : ℝ)]
  -- `‖a‖ / (λ N)^σ ≤ M / (λ M²)^σ = K · M^{1 - 2σ}`
  have hlam : 0 < 2 * π / c32 := by positivity
  rw [show 2 * π * (nrm x : ℝ) / c32 = (2 * π / c32) * nrm x by ring,
    Real.mul_rpow hlam.le hN.le, div_le_iff₀ (by positivity)]
  have h3 : M ^ (2 * σ) ≤ (nrm x : ℝ) ^ σ := by
    rw [show M ^ (2 * σ) = (M ^ 2) ^ σ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]; norm_num]
    exact Real.rpow_le_rpow (by positivity) h2 (by linarith)
  have h4 : K * M ^ (-(2 * σ - 1)) * ((2 * π / c32) ^ σ * M ^ (2 * σ)) = M := by
    simp only [K]
    rw [show K * M ^ (-(2 * σ - 1)) * ((2 * π / c32) ^ σ * M ^ (2 * σ)) =
      ((2 * π / c32) ^ (-σ) * (2 * π / c32) ^ σ) * (M ^ (-(2 * σ - 1)) * M ^ (2 * σ)) by
        simp only [K]; ring]
    rw [← Real.rpow_add hlam, ← Real.rpow_add hM0]
    norm_num
  calc ‖(aco x : ℂ)‖ ≤ M := h1
    _ = K * M ^ (-(2 * σ - 1)) * ((2 * π / c32) ^ σ * M ^ (2 * σ)) := h4.symm
    _ ≤ K * M ^ (-(2 * σ - 1)) * ((2 * π / c32) ^ σ * (nrm x : ℝ) ^ σ) := by
      gcongr

/-- **`Lk` is the lattice Dirichlet series** for `Re s > 3/2`. -/
theorem hasSum_Lk {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun x : ℤ × ℤ ↦ (aco x : ℂ) / (nrm x : ℂ) ^ s) (Lk s) := by
  have hc := c32_pos
  have hs0 : 0 < s.re := by linarith
  have hM := hasSum_mellin (a := fun x ↦ (aco x : ℂ)) (p := fun x ↦ 2 * π * nrm x / c32)
    (F := fun t ↦ (Gk t : ℂ)) (s := s)
    (fun x ↦ (aco_eq_zero_or_nrm_pos x).imp (fun h ↦ by simp [h]) fun h ↦ by
      have : (0 : ℝ) < nrm x := by exact_mod_cast h
      positivity)
    hs0 (fun t ht ↦ hasSum_Gk ht) (summable_aco_div hs)
  have hΛ : mellin (fun t ↦ (Gk t : ℂ)) s = Λk s := by
    rw [Λk, isStrong_fePair.Λ_eq]; rfl
  rw [hΛ] at hM
  have hΓ := Complex.Gamma_ne_zero_of_re_pos hs0
  have := hM.mul_left (((2 * π / c32 : ℝ) : ℂ) ^ s * (Complex.Gamma s)⁻¹)
  convert this using 1
  · funext x
    rcases aco_eq_zero_or_nrm_pos x with h0 | hpos
    · simp [h0]
    have hN : (0 : ℝ) ≤ nrm x := by exact_mod_cast hpos.le
    have hlam : (0 : ℝ) ≤ 2 * π / c32 := by positivity
    rw [show ((2 * π * nrm x / c32 : ℝ) : ℂ) = ((2 * π / c32 : ℝ) : ℂ) * ((nrm x : ℝ) : ℂ) by
      push_cast; ring, Complex.mul_cpow_ofReal_nonneg hlam hN]
    have h1 : ((2 * π / c32 : ℝ) : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; exfalso
      exact (by positivity : (2 * π / c32 : ℝ) ≠ 0) (by exact_mod_cast h)
    rw [Complex.ofReal_intCast]
    field_simp
  · rw [Lk]; ring

end BSDTrackA.CM32
