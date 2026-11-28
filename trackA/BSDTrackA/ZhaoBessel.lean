import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# A Bessel-type integral

For `A, B > 0`:  `∫_{x>0} x^{-3/2} exp(-A/x - B x) dx = √(π/A) · exp(-2√(AB))`.

Proof: with `u = √B √x - √A/√x` one has `u² = A/x + Bx - 2√(AB)` and
`du = (√A x^{-3/2} + √B x^{-1/2})/2 dx`, mapping `(0,∞)` bijectively onto `ℝ`; the
substitution `x ↦ A/(Bx)` exchanges the two halves of `du`.
-/

open Real Set MeasureTheory

namespace BSDTrackA.Bessel

variable {A B : ℝ}

noncomputable def uf (A B x : ℝ) : ℝ := √B * √x - √A / √x
noncomputable def uf' (A B x : ℝ) : ℝ := √B / (2 * √x) + √A / (2 * x * √x)

lemma uf_sq (hA : 0 < A) (hB : 0 < B) {x : ℝ} (hx : 0 < x) :
    uf A B x ^ 2 = A / x + B * x - 2 * √(A * B) := by
  have hs : √x ≠ 0 := (sqrt_pos.2 hx).ne'
  rw [uf, sub_sq, mul_pow, div_pow, sq_sqrt hA.le, sq_sqrt hB.le, sq_sqrt hx.le,
    sqrt_mul hA.le]
  field_simp
  ring

lemma hasDerivAt_uf (A B : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (uf A B) (uf' A B x) x := by
  have hs : √x ≠ 0 := (sqrt_pos.2 hx).ne'
  have h1 := Real.hasDerivAt_sqrt hx.ne'
  have h2 := (h1.inv hs).const_mul √A
  have h3 := (h1.const_mul √B).sub h2
  have e : uf A B = fun y ↦ √B * √y - √A * (√y)⁻¹ := by
    funext y; simp [uf, div_eq_mul_inv]
  rw [e]
  convert h3 using 1
  have : (√x) ^ 2 = x := sq_sqrt hx.le
  rw [uf', this]
  field_simp
  ring

lemma uf'_pos (hA : 0 < A) (hB : 0 < B) {x : ℝ} (hx : 0 < x) : 0 < uf' A B x := by
  have := sqrt_pos.2 hx; have := sqrt_pos.2 hA; have := sqrt_pos.2 hB
  rw [uf']; positivity

lemma uf_strictMonoOn (hA : 0 < A) (hB : 0 < B) : StrictMonoOn (uf A B) (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : 0 < √x := sqrt_pos.2 hx
  have hxy' : √x < √y := sqrt_lt_sqrt (le_of_lt hx) hxy
  have hA' := sqrt_pos.2 hA; have hB' := sqrt_pos.2 hB
  rw [uf, uf]
  have : √A / √y < √A / √x := div_lt_div_of_pos_left hA' hx' hxy'
  nlinarith [mul_lt_mul_of_pos_left hxy' hB']

lemma uf_image (hA : 0 < A) (hB : 0 < B) : uf A B '' Ioi 0 = univ := by
  refine eq_univ_of_forall fun v ↦ ?_
  have hA' := sqrt_pos.2 hA; have hB' := sqrt_pos.2 hB
  set D := √(v ^ 2 + 4 * √A * √B)
  have hD : D ^ 2 = v ^ 2 + 4 * √A * √B := sq_sqrt (by positivity)
  have hab : |v| < D := by
    rw [← sqrt_sq_eq_abs]; exact sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [mul_pos hA' hB'])
  have hDv : 0 < v + D := by linarith [neg_abs_le v]
  set t := (v + D) / (2 * √B)
  have ht : 0 < t := div_pos (by linarith) (by positivity)
  refine ⟨t ^ 2, pow_pos ht 2, ?_⟩
  rw [uf, sqrt_sq ht.le]
  have : √B * t * t - √A = v * t := by
    simp only [t]; field_simp; nlinarith [hD]
  field_simp
  linarith

lemma uf_gauss (hA : 0 < A) (hB : 0 < B) :
    IntegrableOn (fun x ↦ |uf' A B x| • rexp (-(uf A B x) ^ 2)) (Ioi 0) ∧
    ∫ x in Ioi 0, |uf' A B x| • rexp (-(uf A B x) ^ 2) = √π := by
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (uf A B) (uf' A B x) (Ioi 0) x :=
    fun x hx ↦ (hasDerivAt_uf A B hx).hasDerivWithinAt
  have hi := (uf_strictMonoOn hA hB).injOn
  have e1 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi
    (fun u ↦ rexp (-u ^ 2))
  have e2 := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hi
    (fun u ↦ rexp (-u ^ 2))
  rw [uf_image hA hB, Measure.restrict_univ] at e1
  rw [uf_image hA hB, integrableOn_univ] at e2
  have g1 := integral_gaussian 1
  have g2 := integrable_exp_neg_mul_sq (b := 1) one_pos
  simp only [neg_mul, one_mul, div_one] at g1 g2
  exact ⟨e2.1 g2, e1 ▸ g1⟩

/-- `E(x) = A/x + Bx`. -/
noncomputable def Ef (A B x : ℝ) : ℝ := A / x + B * x

noncomputable def Pi' (A B x : ℝ) : ℝ := 1 / (x * √x) * rexp (-Ef A B x)
noncomputable def Qi (A B x : ℝ) : ℝ := 1 / √x * rexp (-Ef A B x)

lemma uf_integrand (hA : 0 < A) (hB : 0 < B) {x : ℝ} (hx : 0 < x) :
    |uf' A B x| • rexp (-(uf A B x) ^ 2) =
      rexp (2 * √(A * B)) * (√A / 2 * Pi' A B x + √B / 2 * Qi A B x) := by
  rw [smul_eq_mul, abs_of_pos (uf'_pos hA hB hx), uf_sq hA hB hx, Pi', Qi, Ef,
    show -(A / x + B * x - 2 * √(A * B)) = 2 * √(A * B) + -(A / x + B * x) by ring,
    Real.exp_add, uf']
  have := sqrt_pos.2 hx
  field_simp
  ring

lemma Pi'_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ Pi' A B x := by
  have := sqrt_pos.2 hx; rw [Pi']; positivity
lemma Qi_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ Qi A B x := by
  have := sqrt_pos.2 hx; rw [Qi]; positivity

lemma continuousOn_Ef (A B : ℝ) : ContinuousOn (fun x ↦ rexp (-Ef A B x)) (Ioi 0) := by
  intro x hx
  have hx : x ≠ 0 := (show (0:ℝ) < x from hx).ne'
  refine ContinuousAt.continuousWithinAt ?_
  unfold Ef
  exact ((continuousAt_const.div continuousAt_id hx).add
    (continuousAt_const.mul continuousAt_id)).neg.rexp

lemma continuousOn_Pi' (A B : ℝ) : ContinuousOn (Pi' A B) (Ioi 0) := by
  intro x hx
  have hx' : 0 < x := hx
  have h1 : ContinuousWithinAt (fun x : ℝ ↦ 1 / (x * √x)) (Ioi 0) x :=
    (continuousAt_const.div (continuousAt_id.mul continuous_sqrt.continuousAt)
      (mul_pos hx' (sqrt_pos.2 hx')).ne').continuousWithinAt
  exact h1.mul (continuousOn_Ef A B x hx)

lemma continuousOn_Qi (A B : ℝ) : ContinuousOn (Qi A B) (Ioi 0) := by
  intro x hx
  have hx' : 0 < x := hx
  have h1 : ContinuousWithinAt (fun x : ℝ ↦ 1 / √x) (Ioi 0) x :=
    (continuousAt_const.div continuous_sqrt.continuousAt
      (sqrt_pos.2 hx').ne').continuousWithinAt
  exact h1.mul (continuousOn_Ef A B x hx)

lemma integrableOn_PQ (hA : 0 < A) (hB : 0 < B) :
    IntegrableOn (Pi' A B) (Ioi 0) ∧ IntegrableOn (Qi A B) (Ioi 0) := by
  have h0 := (uf_gauss hA hB).1
  have hA' := sqrt_pos.2 hA; have hB' := sqrt_pos.2 hB
  have he := Real.exp_pos (2 * √(A * B))
  constructor
  · refine Integrable.mono' (h0.const_mul (2 / √A / rexp (2 * √(A * B))))
      ((continuousOn_Pi' A B).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun x hx ↦ ?_)
    rw [uf_integrand hA hB hx, Real.norm_of_nonneg (Pi'_nonneg hx)]
    have := Qi_nonneg (A := A) (B := B) hx
    field_simp
    nlinarith [mul_nonneg hB'.le this]
  · refine Integrable.mono' (h0.const_mul (2 / √B / rexp (2 * √(A * B))))
      ((continuousOn_Qi A B).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun x hx ↦ ?_)
    rw [uf_integrand hA hB hx, Real.norm_of_nonneg (Qi_nonneg hx)]
    have := Pi'_nonneg (A := A) (B := B) hx
    field_simp
    nlinarith [mul_nonneg hA'.le this]

lemma Q_eq (hA : 0 < A) (hB : 0 < B) :
    ∫ x in Ioi 0, Qi A B x = √A / √B * ∫ x in Ioi 0, Pi' A B x := by
  set φ : ℝ → ℝ := fun y ↦ A / (B * y)
  have hd : ∀ y ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (-A / (B * y ^ 2)) (Ioi 0) y := by
    intro y hy
    have hy : y ≠ 0 := (show (0:ℝ) < y from hy).ne'
    have := ((hasDerivAt_id y).const_mul B).inv (mul_ne_zero hB.ne' hy) |>.const_mul A
    convert this.hasDerivWithinAt using 1
    · funext z; simp [φ, div_eq_mul_inv]
    · simp only [id]; field_simp
  have hi : InjOn φ (Ioi 0) := by
    intro y hy z hz h
    have hy : y ≠ 0 := (show (0:ℝ) < y from hy).ne'
    have hz : z ≠ 0 := (show (0:ℝ) < z from hz).ne'
    simp only [φ] at h
    field_simp at h
    linarith
  have himg : φ '' Ioi 0 = Ioi 0 := by
    ext v; constructor
    · rintro ⟨y, hy, rfl⟩; exact div_pos hA (mul_pos hB hy)
    · intro hv
      have hv : 0 < v := hv
      refine ⟨A / (B * v), div_pos hA (mul_pos hB hv), ?_⟩
      simp only [φ]; field_simp
  have e := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi (Qi A B)
  rw [himg] at e
  rw [e, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  have hy : 0 < y := hy
  have hsy := sqrt_pos.2 hy
  have hA' := sqrt_pos.2 hA; have hB' := sqrt_pos.2 hB
  have hE : Ef A B (φ y) = Ef A B y := by
    simp only [Ef, φ]; field_simp; ring
  simp only [smul_eq_mul, Qi, Pi', hE]
  rw [show φ y = A / (B * y) from rfl, sqrt_div hA.le, sqrt_mul hB.le,
    abs_of_neg (div_neg_of_neg_of_pos (neg_neg_of_pos hA) (by positivity))]
  have h1 := sq_sqrt hA.le; have h2 := sq_sqrt hB.le; have h3 := sq_sqrt hy.le
  field_simp
  rw [h1, h2, h3]; ring

theorem integral_bessel (hA : 0 < A) (hB : 0 < B) :
    ∫ x in Ioi 0, 1 / (x * √x) * rexp (-(A / x + B * x)) =
      √(π / A) * rexp (-(2 * √(A * B))) := by
  have hg := (uf_gauss hA hB).2
  obtain ⟨hP, hQ⟩ := integrableOn_PQ hA hB
  have hA' := sqrt_pos.2 hA; have hB' := sqrt_pos.2 hB
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ uf_integrand hA hB hx),
    integral_const_mul, integral_add (hP.const_mul _) (hQ.const_mul _), integral_const_mul,
    integral_const_mul, Q_eq hA hB] at hg
  change ∫ x in Ioi 0, Pi' A B x = _
  rw [sqrt_div' _ hA.le, Real.exp_neg]
  have he := Real.exp_pos (2 * √(A * B))
  field_simp
  field_simp at hg
  linarith

end BSDTrackA.Bessel
