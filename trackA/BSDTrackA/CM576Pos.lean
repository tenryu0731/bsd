import BSDTrackA.CM576Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# `Λ₆'(1) > 0`: the analytic rank of `y² = x³ - 36x` is exactly `1`

With `E = e^{-πx/12}` we show `G₆ x ≥ E - 7E⁵` for `x ≥ 1` (explicit tail bounds for the theta
functions), hence, using `0 ≤ log x ≤ x - 1` and `log x ≥ 1` for `x ≥ 3`,
`∫_{1}^{∞} log x · G₆ x dx ≥ e^{-3c}/c - 7 e^{-5c}/(5c)² > 0` with `c = π/12`.
-/

open Real Set Filter Asymptotics MeasureTheory HurwitzZeta

namespace BSDTrackA.CM576

open CM32 CM64

/-! ### Numerical constants -/

lemma exp_neg_pi_half_le : rexp (-(π / 2)) ≤ 27 / 100 := by
  have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ π / 2 by positivity)
  have hπ := Real.pi_gt_d2
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  nlinarith

lemma exp_neg_pi_third_le : rexp (-(π / 3)) ≤ 39 / 100 := by
  have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ π / 3 by positivity)
  have hπ := Real.pi_gt_d2
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  nlinarith

lemma exp_neg_pi_le : rexp (-π) ≤ 6 / 100 := by
  have h := exp_neg_pi_third_le
  have h0 := (Real.exp_pos (-(π / 3))).le
  have : rexp (-π) = rexp (-(π / 3)) ^ 3 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [this]
  calc rexp (-(π / 3)) ^ 3 ≤ (39 / 100) ^ 3 := pow_le_pow_left₀ h0 h 3
    _ ≤ 6 / 100 := by norm_num

/-! ### Tail bounds -/

/-- `|thA t - q| ≤ 4.7 q⁹` with `q = e^{-πt}`, as soon as `e^{-6πt} ≤ 0.27`. -/
lemma thA_tail {t : ℝ} (ht : 0 < t) (hu : rexp (-(6 * π * t)) ≤ 27 / 100) :
    |thA t - rexp (-π * t)| ≤ 47 / 10 * rexp (-π * t) ^ 9 := by
  set q := rexp (-π * t)
  set u := rexp (-(6 * π * t))
  have hu0 : 0 < u := Real.exp_pos _
  have hs := (hasSum_nat_sinKernel (1 / 4 : ℝ) ht).mul_left (1 / 2)
  rw [sinKernel_quarter ht, show 1 / 2 * (2 * thA t) = thA t by ring] at hs
  set f : ℕ → ℝ := fun n ↦ 1 / 2 * (2 * n * Real.sin (2 * π * (1 / 4) * n) * rexp (-π * n ^ 2 * t))
  have hf1 : f 1 = q := by
    simp only [f, q]
    rw [show 2 * π * (1 / 4) * ((1 : ℕ) : ℝ) = π / 2 by push_cast; ring, Real.sin_pi_div_two]
    push_cast; ring_nf
  have hb := hasSum_ite_sub_hasSum hs 1
  rw [hf1] at hb
  set g : ℕ → ℝ := fun n ↦ if n < 3 then 0 else n * rexp (-π * t) ^ 9 * u ^ (n - 3)
  have hbound : ∀ n, ‖(if n = 1 then 0 else f n)‖ ≤ g n := by
    intro n
    simp only [g]
    by_cases h1 : n = 1
    · subst h1; simp
    rw [if_neg h1]
    by_cases h3 : n < 3
    · -- `n = 0` or `n = 2`
      rw [if_pos h3]
      have : n = 0 ∨ n = 2 := by omega
      rcases this with rfl | rfl
      · simp [f]
      · simp only [f]
        rw [show 2 * π * (1 / 4) * ((2 : ℕ) : ℝ) = π by push_cast; ring, Real.sin_pi]
        simp
    · rw [if_neg h3]
      push Not at h3
      simp only [f, Real.norm_eq_abs]
      have hn : (3 : ℝ) ≤ n := by exact_mod_cast h3
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hsin := Real.abs_sin_le_one (2 * π * (1 / 4) * n)
      have hexp : rexp (-π * n ^ 2 * t) ≤ q ^ 9 * u ^ (n - 3) := by
        simp only [q, u, ← Real.exp_natCast_mul, ← Real.exp_add]
        apply Real.exp_le_exp.2
        rw [Nat.cast_sub h3]
        push_cast
        have : 0 ≤ π * t * ((n : ℝ) - 3) ^ 2 := by positivity
        nlinarith
      have h2 : |(1 / 2 : ℝ)| * (|(2 : ℝ)| * |(n : ℝ)|) = n := by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ n)]
        ring
      calc |(1 / 2 : ℝ)| * (|(2 : ℝ)| * |(n : ℝ)| * |Real.sin (2 * π * (1 / 4) * n)| *
            rexp (-π * n ^ 2 * t))
          = n * |Real.sin (2 * π * (1 / 4) * n)| * rexp (-π * n ^ 2 * t) := by
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ n)]
            ring
        _ ≤ n * 1 * (q ^ 9 * u ^ (n - 3)) := by
            gcongr
        _ = n * q ^ 9 * u ^ (n - 3) := by ring
  -- `∑ g = q⁹ (3/(1-u) + u/(1-u)²)`
  have hu1 : u < 1 := by linarith
  have hgeo : HasSum (fun m : ℕ ↦ ((m : ℝ) + 3) * u ^ m) (u / (1 - u) ^ 2 + 3 * (1 - u)⁻¹) := by
    have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := u)
      (by rw [Real.norm_eq_abs, abs_of_pos hu0]; exact hu1)
    have h2 := (hasSum_geometric_of_lt_one hu0.le hu1).mul_left 3
    convert h1.add h2 using 1
    funext m; ring
  have hg : HasSum g (q ^ 9 * (u / (1 - u) ^ 2 + 3 * (1 - u)⁻¹)) := by
    rw [← hasSum_nat_add_iff' 3]
    simp only [g, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    convert hgeo.mul_left (q ^ 9) using 1
    funext m
    simp only [q, neg_mul]
    ring
  have hsumb : Summable (fun n ↦ ‖(if n = 1 then 0 else f n)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hg.summable
  have htail : |thA t - q| ≤ q ^ 9 * (u / (1 - u) ^ 2 + 3 * (1 - u)⁻¹) := by
    rw [← hb.tsum_eq, ← Real.norm_eq_abs, ← hg.tsum_eq]
    exact (norm_tsum_le_tsum_norm hsumb).trans (hsumb.tsum_le_tsum hbound hg.summable)
  refine htail.trans ?_
  have hq9 : 0 ≤ q ^ 9 := by positivity
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hq9
  have h1u : 73 / 100 ≤ 1 - u := by linarith
  have e1 : u / (1 - u) ^ 2 ≤ (27 / 100) / (73 / 100) ^ 2 :=
    div_le_div₀ (by norm_num) hu (by positivity) (pow_le_pow_left₀ (by norm_num) h1u 2)
  have e2 : (1 - u)⁻¹ ≤ (73 / 100)⁻¹ := inv_anti₀ (by norm_num) h1u
  nlinarith

/-- `0 ≤ thD t - 1 ≤ 2.13 e^{-πt}` as soon as `e^{-3πt} ≤ 0.06`. -/
lemma thD_tail {t : ℝ} (ht : 0 < t) (hv : rexp (-(3 * π * t)) ≤ 6 / 100) :
    0 ≤ thD t - 1 ∧ thD t - 1 ≤ 213 / 100 * rexp (-π * t) := by
  set v := rexp (-(3 * π * t))
  have hv0 : 0 < v := Real.exp_pos _
  have hs := hasSum_nat_cosKernel₀ (0 : ℝ) ht
  rw [← thD_eq_cosKernel] at hs
  simp only [mul_zero, zero_mul, Real.cos_zero, mul_one] at hs
  have h0 : 0 ≤ thD t - 1 := by
    refine HasSum.nonneg (fun n ↦ ?_) hs
    positivity
  refine ⟨h0, ?_⟩
  have hgeo := (hasSum_geometric_of_lt_one hv0.le (by linarith : v < 1)).mul_left
    (2 * rexp (-π * t))
  have hle := hasSum_le (fun n : ℕ ↦ show 2 * rexp (-π * (n + 1) ^ 2 * t) ≤
      2 * rexp (-π * t) * v ^ n by
    rw [show 2 * rexp (-π * t) * v ^ n = 2 * (rexp (-π * t) * v ^ n) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2)
    simp only [v, ← Real.exp_natCast_mul, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · nlinarith [(Nat.one_le_cast (α := ℝ)).2 h]
    have h2 : 0 ≤ π * t * ((n : ℝ) ^ 2 - n) := mul_nonneg (by positivity) (by linarith)
    nlinarith) hs hgeo
  refine hle.trans ?_
  have h1v : 94 / 100 ≤ 1 - v := by linarith
  have : (1 - v)⁻¹ ≤ (94 / 100)⁻¹ := inv_anti₀ (by norm_num) h1v
  have hq := (Real.exp_pos (-π * t)).le
  nlinarith

/-! ### Pointwise lower bound for `G₆` -/

theorem G₆_lower {x : ℝ} (hx : 1 ≤ x) :
    rexp (-π * (x / 12)) - 7 * rexp (-π * (x / 12)) ^ 5 ≤ G₆ x := by
  have hx0 : 0 < x := by linarith
  set E := rexp (-π * (x / 12)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : E ≤ 1 := by rw [hE, Real.exp_le_one_iff]; nlinarith [Real.pi_pos]
  have hpow : ∀ (n : ℕ) (a : ℝ), a = n * (x / 12) → rexp (-π * a) = E ^ n := by
    intro n a ha; rw [hE, ← Real.exp_natCast_mul, ha]; congr 1; ring
  have hE4 : E ^ 4 ≤ 39 / 100 := by
    rw [← hpow 4 (x / 3) (by push_cast; ring)]
    refine le_trans (Real.exp_le_exp.2 ?_) exp_neg_pi_third_le
    nlinarith [Real.pi_pos]
  -- tail hypotheses
  have hu : ∀ t, 1 / 12 ≤ t → rexp (-(6 * π * t)) ≤ 27 / 100 := fun t ht ↦
    le_trans (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])) exp_neg_pi_half_le
  have hv : ∀ t, 1 / 3 ≤ t → rexp (-(3 * π * t)) ≤ 6 / 100 := fun t ht ↦
    le_trans (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])) exp_neg_pi_le
  have hA1 := thA_tail (t := 1 / 12 * x) (by positivity) (hu _ (by linarith))
  have hA2 := thA_tail (t := 3 / 4 * x) (by positivity) (hu _ (by linarith))
  have hD1 := thD_tail (t := 1 / 3 * x) (by positivity) (hv _ (by linarith))
  have hD2 := thD_tail (t := 3 * x) (by positivity) (hv _ (by linarith))
  rw [hpow 1 _ (by push_cast; ring), pow_one] at hA1
  rw [hpow 9 _ (by push_cast; ring)] at hA2
  rw [hpow 4 _ (by push_cast; ring)] at hD1
  set a1 := thA (1 / 12 * x)
  set a2 := thA (3 / 4 * x)
  set D1 := thD (1 / 3 * x)
  set D2 := thD (3 * x)
  have ha1 : 0 < a1 := thA_pos (by positivity)
  have ha2 : 0 < a2 := thA_pos (by positivity)
  rw [G₆_eq]
  -- reduce to `D2 = 1`
  have hG : a1 * (1 - (D1 - 1)) + 3 * a2 * (1 - 2 * (D1 - 1)) ≤
      -(a1 * D1) + 9 * (a2 * D2) - 6 * (a2 * D1) + 2 * (a1 * D2) := by
    nlinarith [hD2.1]
  refine le_trans ?_ hG
  set d1 := D1 - 1
  have hd1 : d1 ≤ 213 / 100 * E ^ 4 := hD1.2
  have hd10 : 0 ≤ d1 := hD1.1
  have hd11 : d1 ≤ 1 := by nlinarith
  -- first term
  have hlow1 : E - 47 / 10 * E ^ 9 ≤ a1 := by linarith [(abs_le.1 hA1).1]
  have hT1 : (E - 47 / 10 * E ^ 9) * (1 - d1) ≤ a1 * (1 - d1) :=
    mul_le_mul_of_nonneg_right hlow1 (by linarith)
  have hE9 : E ^ 9 = E ^ 5 * E ^ 4 := by ring
  have hE5 : 0 ≤ E ^ 5 := by positivity
  have hEd : E * d1 ≤ 213 / 100 * E ^ 5 := by
    calc E * d1 ≤ E * (213 / 100 * E ^ 4) := mul_le_mul_of_nonneg_left hd1 hE0.le
      _ = 213 / 100 * E ^ 5 := by ring
  have hE9' : E ^ 9 ≤ 39 / 100 * E ^ 5 := by
    rw [hE9]; nlinarith
  have hT1' : E - 213 / 100 * E ^ 5 - 47 / 10 * (39 / 100 * E ^ 5) ≤
      (E - 47 / 10 * E ^ 9) * (1 - d1) := by
    have : 0 ≤ E ^ 9 * d1 := by positivity
    nlinarith
  -- second term
  have hE81 : E ^ 81 ≤ E ^ 9 * (39 / 100) ^ 18 := by
    rw [show E ^ 81 = E ^ 9 * (E ^ 4) ^ 18 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hE4 18) (by positivity)
  have hup2 : a2 ≤ 1001 / 1000 * E ^ 9 := by
    have := (abs_le.1 hA2).2
    have h9 : (E ^ 9) ^ 9 = E ^ 81 := by ring
    rw [h9] at this
    have : (47 / 10 : ℝ) * (39 / 100) ^ 18 ≤ 1 / 1000 := by norm_num
    have h90 : 0 ≤ E ^ 9 := by positivity
    nlinarith
  have hT2 : -(6 * a2 * d1) ≤ 3 * a2 * (1 - 2 * d1) := by nlinarith
  have hE13 : E ^ 13 ≤ (39 / 100) ^ 2 * E ^ 5 := by
    rw [show E ^ 13 = E ^ 5 * (E ^ 4) ^ 2 by ring]
    have := pow_le_pow_left₀ (by positivity) hE4 2
    nlinarith
  have hT2' : 6 * a2 * d1 ≤ 6 * (1001 / 1000) * (213 / 100) * ((39 / 100) ^ 2 * E ^ 5) := by
    have h1 : a2 * d1 ≤ (1001 / 1000 * E ^ 9) * (213 / 100 * E ^ 4) :=
      mul_le_mul hup2 hd1 hd10 (by positivity)
    have h2 : (1001 / 1000 * E ^ 9) * (213 / 100 * E ^ 4) = 1001 / 1000 * (213 / 100) * E ^ 13 := by
      ring
    nlinarith
  nlinarith

/-! ### The integral -/

lemma one_le_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

lemma integral_exp_Ioi_three (c : ℝ) (hc : 0 < c) :
    ∫ x in Ioi (1 : ℝ), (Ici (3 : ℝ)).indicator (fun x ↦ rexp (-c * x)) x = rexp (-c * 3) / c := by
  rw [setIntegral_indicator measurableSet_Ici,
    show Ioi (1 : ℝ) ∩ Ici 3 = Ici 3 by
      ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ici]; constructor
      · exact fun h ↦ h.2
      · exact fun h ↦ ⟨by linarith, h⟩,
    integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (by linarith)]
  field_simp

lemma integrableOn_exp_Ioi_three (c : ℝ) (hc : 0 < c) :
    IntegrableOn ((Ici (3 : ℝ)).indicator (fun x ↦ rexp (-c * x))) (Ioi 1) := by
  exact (exp_neg_integrableOn_Ioi 1 hc).indicator measurableSet_Ici

/-- `∫_{1}^{∞} (x - 1) e^{-ax} dx = e^{-a}/a²`. -/
lemma integral_sub_one_mul_exp (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun x ↦ (x - 1) * rexp (-a * x)) (Ioi 1) ∧
      ∫ x in Ioi (1 : ℝ), (x - 1) * rexp (-a * x) = rexp (-a) / a ^ 2 := by
  set F : ℝ → ℝ := fun x ↦ -((x - 1) / a + 1 / a ^ 2) * rexp (-a * x)
  have hF : ∀ x, HasDerivAt F ((x - 1) * rexp (-a * x)) x := by
    intro x
    have h1 : HasDerivAt (fun x ↦ -((x - 1) / a + 1 / a ^ 2)) (-(1 / a)) x :=
      (((hasDerivAt_id' x).sub_const 1).div_const a).add_const (1 / a ^ 2) |>.neg
    have h2 : HasDerivAt (fun x ↦ rexp (-a * x)) (rexp (-a * x) * (-a)) x := by
      have := ((hasDerivAt_id' x).const_mul (-a)).exp
      convert this using 1; ring
    convert h1.mul h2 using 1
    field_simp
    ring
  have hlim : Tendsto F atTop (nhds 0) := by
    have t1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a ha
    have t0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 a ha
    have := (t1.const_mul (-(1 / a))).add (t0.const_mul (1 / a - 1 / a ^ 2))
    simp only [mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [F, Real.rpow_one, Real.rpow_zero]
    ring
  have hnn : ∀ x ∈ Ioi (1 : ℝ), 0 ≤ (x - 1) * rexp (-a * x) := fun x (hx : 1 < x) ↦
    mul_nonneg (by linarith) (Real.exp_pos _).le
  have hint := integrableOn_Ioi_deriv_of_nonneg' (fun x _ ↦ hF x) hnn hlim
  refine ⟨hint, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hF x) hint hlim]
  simp only [F]
  ring_nf

/-- **`∫_{1}^{∞} log x · G₆ x dx > 0`.** -/
theorem integral_hG_pos : 0 < ∫ x in Ioi 1, hG x := by
  set c := π / 12
  have hc : 0 < c := by positivity
  set φ : ℝ → ℝ := fun x ↦ (Ici (3 : ℝ)).indicator (fun x ↦ rexp (-c * x)) x -
    7 * ((x - 1) * rexp (-(5 * c) * x))
  have hI2 := integral_sub_one_mul_exp (5 * c) (by positivity)
  have hφint : IntegrableOn φ (Ioi 1) :=
    (integrableOn_exp_Ioi_three c hc).sub (hI2.1.const_mul 7)
  have hφ : ∫ x in Ioi (1 : ℝ), φ x = rexp (-c * 3) / c - 7 * (rexp (-(5 * c)) / (5 * c) ^ 2) := by
    rw [integral_sub (integrableOn_exp_Ioi_three c hc) (hI2.1.const_mul 7), integral_const_mul,
      integral_exp_Ioi_three c hc, hI2.2]
  have hle : ∫ x in Ioi (1 : ℝ), φ x ≤ ∫ x in Ioi 1, hG x := by
    refine setIntegral_mono_on hφint (integrableOn_hG.mono_set (Ioi_subset_Ioi zero_le_one))
      measurableSet_Ioi fun x (hx : 1 < x) ↦ ?_
    have hG6 := G₆_lower hx.le
    have hE : rexp (-π * (x / 12)) = rexp (-c * x) := by congr 1; ring
    have hE5 : rexp (-π * (x / 12)) ^ 5 = rexp (-(5 * c) * x) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [hE5, hE] at hG6
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx.le
    have hlog1 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have e1 := (Real.exp_pos (-c * x)).le
    have e5 := (Real.exp_pos (-(5 * c) * x)).le
    simp only [φ, hG]
    have hind : (Ici (3 : ℝ)).indicator (fun x ↦ rexp (-c * x)) x ≤ Real.log x * rexp (-c * x) := by
      by_cases h3 : 3 ≤ x
      · rw [indicator_of_mem (show x ∈ Ici (3 : ℝ) from h3)]
        have := one_le_log_of_three_le h3
        nlinarith
      · rw [indicator_of_notMem (show x ∉ Ici (3 : ℝ) from h3)]
        positivity
    have h1 : Real.log x * (rexp (-c * x) - 7 * rexp (-(5 * c) * x)) ≤ Real.log x * G₆ x :=
      mul_le_mul_of_nonneg_left hG6 hlog0
    have h2 : Real.log x * rexp (-(5 * c) * x) ≤ (x - 1) * rexp (-(5 * c) * x) :=
      mul_le_mul_of_nonneg_right hlog1 e5
    nlinarith
  refine lt_of_lt_of_le ?_ hle
  rw [hφ]
  -- `e^{-3c}/c > 7 e^{-5c} / (25 c²)` iff `25 c e^{2c} > 7`
  have hπ := Real.pi_gt_d2
  have hexp : rexp (-c * 3) = rexp (-(5 * c)) * rexp (2 * c) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2c : 1 + 2 * c ≤ rexp (2 * c) := by linarith [Real.add_one_le_exp (2 * c)]
  have he5 := Real.exp_pos (-(5 * c))
  rw [hexp]
  have hc' : 314 / 1200 < c := by simp only [c]; linarith
  rw [sub_pos, lt_div_iff₀ hc]
  have : 7 * c < 25 * c ^ 2 * (1 + 2 * c) := by nlinarith
  calc 7 * (rexp (-(5 * c)) / (5 * c) ^ 2) * c
      = rexp (-(5 * c)) * (7 * c) / (25 * c ^ 2) := by ring
    _ < rexp (-(5 * c)) * (25 * c ^ 2 * (1 + 2 * c)) / (25 * c ^ 2) := by
        gcongr
    _ = rexp (-(5 * c)) * (1 + 2 * c) := by field_simp
    _ ≤ rexp (-(5 * c)) * rexp (2 * c) := by gcongr

/-- `L₆'(1) = (2π/24) · Λ₆'(1)`. -/
theorem hasDerivAt_L₆_one :
    HasDerivAt L₆ (((2 * π / 24 : ℝ) : ℂ) * ((2 * ∫ x in Ioi 1, hG x : ℝ) : ℂ)) 1 := by
  set K : ℂ := ((2 * π / 24 : ℝ) : ℂ)
  have hK0 : K ≠ 0 := by
    simp only [K]; exact_mod_cast (by positivity : (2 * π / 24 : ℝ) ≠ 0)
  have hK : HasDerivAt (fun s : ℂ ↦ K ^ s) (deriv (fun s : ℂ ↦ K ^ s) 1) 1 :=
    ((differentiable_id.const_cpow (Or.inl hK0)) 1).hasDerivAt
  have hΓ : HasDerivAt (fun s : ℂ ↦ (Complex.Gamma s)⁻¹)
      (deriv (fun s : ℂ ↦ (Complex.Gamma s)⁻¹) 1) 1 :=
    (Complex.differentiable_one_div_Gamma 1).hasDerivAt
  have h := (hK.mul hasDerivAt_Λ₆_one).mul hΓ
  convert h using 1
  · funext s; simp only [L₆, Pi.mul_apply, K]
  · simp only [Pi.mul_apply, Λ₆_one, Complex.Gamma_one, inv_one, Complex.cpow_one, mul_zero,
      zero_mul, zero_add, add_zero, mul_one]

/-- **Analytic rank 1**: `L₆` vanishes to order exactly `1` at `s = 1`. -/
theorem analyticOrderAt_L₆_one : analyticOrderAt L₆ 1 = 1 := by
  refine (differentiable_L₆.analyticAt 1).analyticOrderAt_eq_one_of_zero_deriv_ne_zero L₆_one ?_
  rw [hasDerivAt_L₆_one.deriv]
  have := integral_hG_pos
  exact mul_ne_zero (by exact_mod_cast (by positivity : (2 * π / 24 : ℝ) ≠ 0))
    (by exact_mod_cast (by positivity : (2 * ∫ x in Ioi 1, hG x : ℝ) ≠ 0))

end BSDTrackA.CM576
