import BSDTrackA.ZhaoSplit
import BSDTrackA.ZhaoBessel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# Kronecker step 1: the class value `Zc a b 1` as a Lambert-type sum

`∫_{x>0} oddKernel a x · e^{-π c² x} dx = Σ_{n ≥ 1} 2 sin(2π a n) e^{-2π n |c|}` for `c ≠ 0`.
-/

open Real Set Filter MeasureTheory HurwitzZeta

namespace BSDTrackA.Kron

open BSDTrackA.Bessel

/-- The `n`-th term of `oddKernel a x · e^{-π c² x}` after the theta transformation. -/
noncomputable def fn (a c : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  2 * n * Real.sin (2 * π * a * n) * (1 / (x * √x) * rexp (-(π * n ^ 2 / x + π * c ^ 2 * x)))

lemma rpow_three_halves {x : ℝ} (hx : 0 < x) : x ^ (3 / 2 : ℝ) = x * √x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
    Real.sqrt_eq_rpow]

lemma hasSum_fn (a c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n ↦ fn a c n x) (oddKernel a x * rexp (-π * c ^ 2 * x)) := by
  rw [oddKernel_functional_equation, rpow_three_halves hx]
  have h := (hasSum_nat_sinKernel a (one_div_pos.2 hx)).mul_left
    (1 / (x * √x) * rexp (-π * c ^ 2 * x))
  convert h using 1
  · funext n
    rw [fn, show -(π * n ^ 2 / x + π * c ^ 2 * x) = -π * n ^ 2 * (1 / x) + -π * c ^ 2 * x by ring,
      Real.exp_add]
    ring
  · ring

lemma fn_eq_Pi' (a c : ℝ) (n : ℕ) (x : ℝ) :
    fn a c n x = 2 * n * Real.sin (2 * π * a * n) * Pi' (π * n ^ 2) (π * c ^ 2) x := by
  rw [fn, Pi', Ef]

lemma sqrt_AB {c : ℝ} (n : ℕ) : √(π * n ^ 2 * (π * c ^ 2)) = π * n * |c| := by
  rw [show π * n ^ 2 * (π * c ^ 2) = (π * n * |c|) ^ 2 by rw [mul_pow, mul_pow, sq_abs]; ring]
  exact sqrt_sq (by positivity)

lemma integral_Pi'_n {c : ℝ} (hc : c ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    ∫ x in Ioi 0, Pi' (π * n ^ 2) (π * c ^ 2) x = 1 / n * rexp (-(2 * π * n * |c|)) := by
  have hA : 0 < π * n ^ 2 := by positivity
  have hB : 0 < π * c ^ 2 := by positivity
  have := integral_bessel hA hB
  change ∫ x in Ioi 0, 1 / (x * √x) * rexp (-(π * n ^ 2 / x + π * c ^ 2 * x)) = _
  rw [this, sqrt_AB, show π / (π * n ^ 2) = (1 / n) ^ 2 by field_simp]
  rw [sqrt_sq (by positivity)]; ring_nf

lemma integrable_fn {c : ℝ} (hc : c ≠ 0) (a : ℝ) (n : ℕ) :
    IntegrableOn (fn a c n) (Ioi 0) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have : fn a c 0 = 0 := by funext x; simp [fn]
    rw [this]; exact integrableOn_zero
  · have hA : 0 < π * n ^ 2 := by positivity
    have hB : 0 < π * c ^ 2 := by positivity
    rw [funext (fn_eq_Pi' a c n)]
    exact (integrableOn_PQ hA hB).1.const_mul _

lemma integral_fn {c : ℝ} (hc : c ≠ 0) (a : ℝ) (n : ℕ) :
    ∫ x in Ioi 0, fn a c n x = 2 * Real.sin (2 * π * a * n) * rexp (-(2 * π * n * |c|)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [fn]
  · simp only [fn_eq_Pi']
    rw [integral_const_mul, integral_Pi'_n hc hn]
    field_simp

lemma integral_norm_fn {c : ℝ} (hc : c ≠ 0) (a : ℝ) (n : ℕ) :
    ∫ x in Ioi 0, ‖fn a c n x‖ = 2 * |Real.sin (2 * π * a * n)| * rexp (-(2 * π * n * |c|)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [fn]
  · have : ∀ x ∈ Ioi (0 : ℝ), ‖fn a c n x‖ =
        2 * n * |Real.sin (2 * π * a * n)| * Pi' (π * n ^ 2) (π * c ^ 2) x := by
      intro x hx
      rw [fn_eq_Pi', Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Pi'_nonneg hx),
        abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * n)]
    rw [setIntegral_congr_fun measurableSet_Ioi this, integral_const_mul, integral_Pi'_n hc hn]
    field_simp

/-- **Lambert form.** For `c ≠ 0`, `∫ oddKernel a x e^{-π c² x} = Σ_n 2 sin(2π a n) e^{-2π n |c|}`. -/
theorem hasSum_integral_oddKernel {c : ℝ} (hc : c ≠ 0) (a : ℝ) :
    HasSum (fun n : ℕ ↦ 2 * Real.sin (2 * π * a * n) * rexp (-(2 * π * n * |c|)))
      (∫ x in Ioi 0, oddKernel a x * rexp (-π * c ^ 2 * x)) := by
  have hq : rexp (-(2 * π * |c|)) < 1 := Real.exp_lt_one_iff.2 (by
    have := abs_pos.2 hc; nlinarith [Real.pi_pos])
  have hsum : Summable fun n : ℕ ↦ ∫ x in Ioi 0, ‖fn a c n x‖ := by
    simp only [integral_norm_fn hc]
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (Real.exp_pos _).le hq).mul_left 2)
    rw [← Real.exp_natCast_mul, show (n : ℝ) * -(2 * π * |c|) = -(2 * π * n * |c|) by ring]
    have := Real.abs_sin_le_one (2 * π * a * n)
    have := Real.exp_pos (-(2 * π * n * |c|))
    nlinarith
  have h := hasSum_integral_of_summable_integral_norm (fun n ↦ integrable_fn hc a n) hsum
  simp only [integral_fn hc] at h
  convert h using 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  exact (hasSum_fn a c hx).tsum_eq.symm

/-- Lambert series of `Re cot` in the upper half plane. -/
theorem hasSum_re_cot {c : ℝ} (hc : 0 < c) (a : ℝ) :
    HasSum (fun n : ℕ ↦ 2 * Real.sin (2 * π * a * n) * rexp (-(2 * π * n * c)))
      (Complex.cot (π * (a + c * Complex.I))).re := by
  let z : UpperHalfPlane := ⟨a + c * Complex.I, by simpa using hc⟩
  have hz : (z : ℂ) = a + c * Complex.I := rfl
  have e := pi_mul_cot_pi_q_exp z
  have hg := (hasSum_geometric_of_norm_lt_one (UpperHalfPlane.norm_exp_two_pi_I_lt_one z))
  rw [hg.tsum_eq, hz] at e
  have h2 := ((hg.mul_left (-2 * π * Complex.I)).mapL Complex.reCLM)
  have hre : (Complex.cot (π * (a + c * Complex.I))).re =
      Complex.reCLM (-2 * π * Complex.I * (1 - Complex.exp (2 * π * Complex.I * z))⁻¹) / π := by
    rw [Complex.reCLM_apply, ← hz]
    have := congrArg Complex.re e
    rw [show (π : ℂ) * Complex.cot (π * z) = ((π : ℝ) : ℂ) * Complex.cot (π * z) from rfl,
      Complex.re_ofReal_mul] at this
    rw [eq_div_iff Real.pi_ne_zero.symm.symm, mul_comm, this]
    simp [Complex.mul_re, Complex.sub_re, hz]
  rw [hre]
  convert h2.div_const π using 1
  funext n
  rw [Complex.reCLM_apply, ← Complex.exp_natCast_mul, hz]
  have : (n : ℂ) * (2 * π * Complex.I * (a + c * Complex.I)) =
      ((-(2 * π * n * c) : ℝ) : ℂ) + ((2 * π * a * n : ℝ) : ℂ) * Complex.I := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [this, Complex.exp_add, ← Complex.ofReal_exp]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.re_ofNat, Complex.im_ofNat]
  field_simp
  ring

lemma integrableOn_oddKernel (a : UnitAddCircle) : IntegrableOn (oddKernel a) (Ioi 0) := by
  have h := ((isStrong_hurwitzOddFEPair a).hasMellin 1).1
  unfold MellinConvergent at h
  have h' : IntegrableOn (fun t : ℝ ↦ ((oddKernel a t : ℝ) : ℂ)) (Ioi 0) := by
    refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp [hurwitzOddFEPair]
  simpa using h'.re

lemma continuousAt_G (a : UnitAddCircle) :
    ContinuousAt (fun c : ℝ ↦ ∫ x in Ioi 0, oddKernel a x * rexp (-π * c ^ 2 * x)) 0 := by
  refine continuousAt_of_dominated (bound := fun x ↦ |oddKernel a x|) ?_ ?_
    (integrableOn_oddKernel a).abs ?_
  · refine Eventually.of_forall fun c ↦ ?_
    exact ((continuousOn_oddKernel a).mul (by fun_prop : Continuous fun x : ℝ ↦
      rexp (-π * c ^ 2 * x)).continuousOn).aestronglyMeasurable measurableSet_Ioi
  · refine Eventually.of_forall fun c ↦ ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx ↦ ?_)
    have hx : 0 < x := hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have : rexp (-π * c ^ 2 * x) ≤ 1 := Real.exp_le_one_iff.2 (by
      have hp := Real.pi_pos; have hc2 := sq_nonneg c
      nlinarith [mul_nonneg (mul_nonneg hp.le hc2) hx.le])
    nlinarith [abs_nonneg (oddKernel a x)]
  · exact Eventually.of_forall fun x ↦ by fun_prop

lemma sin_pi_ne_zero {a : ℝ} (ha : ∀ k : ℤ, a ≠ k) : Complex.sin (π * a) ≠ 0 := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, Complex.ofReal_ne_zero]
  intro h
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h
  exact ha k (by field_simp at hk; linarith [hk])

lemma continuousAt_F {a : ℝ} (ha : ∀ k : ℤ, a ≠ k) :
    ContinuousAt (fun c : ℝ ↦ (Complex.cot (π * (a + c * Complex.I))).re) 0 := by
  have hs : Complex.sin (π * (a + ((0 : ℝ) : ℂ) * Complex.I)) ≠ 0 := by
    simpa using sin_pi_ne_zero ha
  have h1 : ContinuousAt (fun c : ℝ ↦ π * (a + c * Complex.I)) 0 := by fun_prop
  have h2 : ContinuousAt (fun w ↦ Complex.cos w / Complex.sin w) (π * (a + ((0 : ℝ) : ℂ) * Complex.I)) :=
    Complex.continuous_cos.continuousAt.div Complex.continuous_sin.continuousAt hs
  have h3 := Complex.continuous_re.continuousAt.comp (h2.comp (f := fun c : ℝ ↦ π * (a + c * Complex.I)) h1)
  refine h3.congr (Eventually.of_forall fun c ↦ ?_)
  simp [Complex.cot_eq_cos_div_sin]

lemma re_cot_neg (a c : ℝ) :
    (Complex.cot (π * (a + (-c : ℝ) * Complex.I))).re = (Complex.cot (π * (a + c * Complex.I))).re := by
  have : (π : ℂ) * (a + (-c : ℝ) * Complex.I) = (starRingEnd ℂ) (π * (a + c * Complex.I)) := by
    simp [map_mul, map_add, Complex.conj_ofReal]
  rw [this, Complex.cot_conj, Complex.conj_re]

/-- **Class kernel integral.** For `a ∉ ℤ` and every `c`,
`∫_{x>0} oddKernel a x · e^{-π c² x} dx = Re cot(π(a + i c))`. -/
theorem integral_oddKernel_mul_exp {a : ℝ} (ha : ∀ k : ℤ, a ≠ k) (c : ℝ) :
    ∫ x in Ioi 0, oddKernel a x * rexp (-π * c ^ 2 * x) =
      (Complex.cot (π * (a + c * Complex.I))).re := by
  have key : ∀ c : ℝ, c ≠ 0 → ∫ x in Ioi 0, oddKernel a x * rexp (-π * c ^ 2 * x) =
      (Complex.cot (π * (a + c * Complex.I))).re := by
    intro c hc
    rw [(hasSum_integral_oddKernel hc a).unique (hasSum_re_cot (abs_pos.2 hc) a)]
    rcases abs_choice c with h | h <;> rw [h]
    exact re_cot_neg a c
  rcases eq_or_ne c 0 with rfl | hc
  · have h1 := (continuousAt_G a).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have h2 := (continuousAt_F ha).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with c hc
    exact (key c hc).symm
  · exact key c hc

open BSDTrackA.Zhao in
lemma integrableOn_oddEven (a b : UnitAddCircle) :
    IntegrableOn (fun x ↦ oddKernel a x * evenKernel b x) (Ioi 0) := by
  have h := (hasMellin_Zc a b 1).1
  unfold MellinConvergent at h
  have h' : IntegrableOn (fun t : ℝ ↦ ((oddKernel a t * evenKernel b t : ℝ) : ℂ)) (Ioi 0) := by
    refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp [fK]
  simpa using h'.re

open BSDTrackA.Zhao in
lemma Zc_one_eq_integral (a b : UnitAddCircle) :
    Zc a b 1 = ((∫ x in Ioi 0, oddKernel a x * evenKernel b x : ℝ) : ℂ) := by
  rw [← (hasMellin_Zc a b 1).2, mellin,
    ← integral_complex_ofReal (f := fun x ↦ oddKernel a x * evenKernel b x)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp [fK]

/-- **Kronecker step 1.** For `a ∉ ℤ`,
`∫_{x>0} oddKernel a · evenKernel b = Σ_{m ∈ ℤ} Re cot(π(a + i(m+b)))`. -/
theorem hasSum_oddEven {a : ℝ} (ha : ∀ k : ℤ, a ≠ k) (b : ℝ) :
    HasSum (fun m : ℤ ↦ (Complex.cot (π * (a + ((m + b : ℝ) : ℂ) * Complex.I))).re)
      (∫ x in Ioi 0, oddKernel a x * evenKernel b x) := by
  have hF : ∀ m : ℤ, ∫ x in Ioi 0, oddKernel a x * rexp (-π * (m + b) ^ 2 * x) =
      (Complex.cot (π * (a + ((m + b : ℝ) : ℂ) * Complex.I))).re :=
    fun m ↦ integral_oddKernel_mul_exp ha _
  simp only [← hF]
  refine hasSum_integral_of_dominated_convergence
    (fun m x ↦ |oddKernel a x| * rexp (-π * (m + b) ^ 2 * x)) (fun m ↦ ?_) (fun m ↦ ?_) ?_ ?_ ?_
  · exact ((continuousOn_oddKernel _).mul (by fun_prop : Continuous fun x : ℝ ↦
      rexp (-π * (m + b) ^ 2 * x)).continuousOn).aestronglyMeasurable measurableSet_Ioi
  · refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx ↦ ?_)
    exact ((hasSum_int_evenKernel b hx).mul_left _).summable
  · refine ((integrableOn_oddEven a b).abs).congr ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx ↦ ?_)
    dsimp only
    rw [((hasSum_int_evenKernel b hx).mul_left |oddKernel a x|).tsum_eq, abs_mul,
      abs_of_nonneg ((hasSum_int_evenKernel b hx).nonneg fun _ ↦ (Real.exp_pos _).le)]
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx ↦ ?_)
    exact (hasSum_int_evenKernel b hx).mul_left _

end BSDTrackA.Kron
