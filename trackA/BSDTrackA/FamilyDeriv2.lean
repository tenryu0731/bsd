import BSDTrackA.BSD41Tunnell
import BSDTrackA.FamilyNum

/-!
# Second derivative at the centre: `Λ''(1) = 2 ∫_{1}^{∞} (log x)² G(x) dx` (root number `+1`)

For a function `f` on `(0, ∞)` that is continuous and decays faster than any power at `0` and
at `∞`, `(mellin f)' = mellin (log • f)`, and `log • f` has the same decay. Applying this twice to
the theta kernel `Gn n` of `y² = x³ - n² x` and folding `(0,1]` onto `[1,∞)` with the functional
equation gives `Re Λ''(1) = 2 ∫_{1}^{∞} (log x)² Re G(x) dx` when `εn n = 1`.

Consequently (`analyticOrderAt_Ln_eq_two`): if `L(E_n, 1) = 0` and this integral is positive,
then `ord_{s=1} L(E_n, s) = 2`.
-/

open Real Set Filter Asymptotics MeasureTheory Topology

namespace BSDTrackA

open Family

/-! ### Rapid decay is preserved by multiplication by `log` -/

/-- `f` is continuous on `(0, ∞)` and `O(t^r)` at `0⁺` and at `∞` for every `r`. -/
def RapidDecay (f : ℝ → ℂ) : Prop :=
  ContinuousOn f (Ioi 0) ∧ (∀ r : ℝ, f =O[atTop] (· ^ r)) ∧ ∀ r : ℝ, f =O[𝓝[>] 0] (· ^ r)

lemma RapidDecay.log_smul {f : ℝ → ℂ} (hf : RapidDecay f) :
    RapidDecay (fun t ↦ Real.log t • f t) := by
  obtain ⟨hc, ht, h0⟩ := hf
  refine ⟨?_, fun r ↦ ?_, fun r ↦ ?_⟩
  · exact (Real.continuousOn_log.mono fun x hx ↦ ne_of_gt hx).smul hc
  · have hl : Real.log =O[atTop] (fun t : ℝ ↦ t ^ (1 : ℝ)) :=
      (isLittleO_log_rpow_atTop one_pos).isBigO
    refine (hl.smul (ht (r - 1))).trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_gt_atTop 0] with t ht0
    rw [smul_eq_mul, ← Real.rpow_add ht0, show 1 + (r - 1) = r by ring, one_mul]
  · have hl : Real.log =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ (-1 : ℝ)) :=
      (isLittleO_log_rpow_nhdsGT_zero (by norm_num)).isBigO
    refine (hl.smul (h0 (r + 1))).trans (IsBigO.of_bound 1 ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
    rw [smul_eq_mul, ← Real.rpow_add ht0, show -1 + (r + 1) = r by ring, one_mul]

lemma RapidDecay.hasDerivAt_mellin {f : ℝ → ℂ} (hf : RapidDecay f) (s : ℂ) :
    MellinConvergent (fun t ↦ Real.log t • f t) s ∧
      HasDerivAt (mellin f) (mellin (fun t ↦ Real.log t • f t) s) s :=
  mellin_hasDerivAt_of_isBigO_rpow (a := s.re + 1) (b := s.re - 1)
    (hf.1.locallyIntegrableOn measurableSet_Ioi) (hf.2.1 _) (by linarith) (hf.2.2 _)
    (by linarith)

lemma RapidDecay.deriv_mellin {f : ℝ → ℂ} (hf : RapidDecay f) :
    deriv (mellin f) = mellin (fun t ↦ Real.log t • f t) :=
  funext fun s ↦ (hf.hasDerivAt_mellin s).2.deriv

/-! ### The kernel `Gn` -/

variable {n : ℕ}

lemma rapidDecay_Gn (hsq : Squarefree n) (hn : Odd n) : RapidDecay (Gn n) :=
  ⟨continuousOn_Gn (by rintro rfl; simp at hn), (isStrong_fePair hsq hn).hf_top,
    (isStrong_fePair hsq hn).hf_zero⟩

/-- `Λ''(1) = ∫_{0}^{∞} (log x)² G(x) dx` (as a Mellin transform). -/
lemma hasDerivAt_deriv_Λn (hsq : Squarefree n) (hn : Odd n) :
    MellinConvergent (fun t ↦ Real.log t • Real.log t • Gn n t) 1 ∧
      HasDerivAt (deriv (Λn n hsq hn)) (mellin (fun t ↦ Real.log t • Real.log t • Gn n t) 1) 1 := by
  have hG := rapidDecay_Gn hsq hn
  rw [Λn_eq_mellin, hG.deriv_mellin]
  exact hG.log_smul.hasDerivAt_mellin 1

/-- `(log x)² Re G(x)`. -/
noncomputable def hG2 (n : ℕ) (x : ℝ) : ℝ := Real.log x ^ 2 * (Gn n x).re

lemma hG2_inv (hsq : Squarefree n) (hn : Odd n) (hε : εn n = 1) {t : ℝ} (ht : 0 < t) :
    hG2 n t⁻¹ = t ^ 2 * hG2 n t := by
  have h := Gn_functional_equation hsq hn ht
  rw [one_div, hε, one_mul] at h
  simp only [hG2, Real.log_inv, neg_sq, h]
  rw [show ((t : ℂ) ^ 2) = ((t ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
  ring

lemma integrableOn_hG2 (hsq : Squarefree n) (hn : Odd n) : IntegrableOn (hG2 n) (Ioi 0) := by
  obtain ⟨hconv, -⟩ := hasDerivAt_deriv_Λn hsq hn
  simp only [MellinConvergent, sub_self, Complex.cpow_zero, one_smul] at hconv
  have hfun : ∀ t : ℝ, (Real.log t • Real.log t • Gn n t).re = hG2 n t := by
    intro t
    simp only [hG2, Complex.real_smul, Complex.re_ofReal_mul]
    ring
  exact hconv.re.congr_fun (fun t _ ↦ hfun t) measurableSet_Ioi

/-- **`Re Λ''(1) = 2 ∫_{1}^{∞} (log x)² Re G(x) dx` for root number `+1`.** -/
theorem deriv_deriv_Λn_one_re (hsq : Squarefree n) (hn : Odd n) (hε : εn n = 1) :
    (deriv (deriv (Λn n hsq hn)) 1).re = 2 * ∫ x in Ioi 1, hG2 n x := by
  obtain ⟨hconv, hd⟩ := hasDerivAt_deriv_Λn hsq hn
  rw [hd.deriv]
  simp only [MellinConvergent, mellin, sub_self, Complex.cpow_zero, one_smul] at hconv ⊢
  have hfun : ∀ t : ℝ, (Real.log t • Real.log t • Gn n t).re = hG2 n t := by
    intro t
    simp only [hG2, Complex.real_smul, Complex.re_ofReal_mul]
    ring
  have hint : IntegrableOn (hG2 n) (Ioi 0) :=
    hconv.re.congr_fun (fun t _ ↦ hfun t) measurableSet_Ioi
  have hre : ∫ x in Ioi 0, hG2 n x =
      (∫ t in Ioi 0, Real.log t • Real.log t • Gn n t).re := by
    have := integral_re (𝕜 := ℂ) hconv
    refine Eq.trans ?_ this
    exact setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ (hfun t).symm)
  rw [← hre, integral_eq_two_mul (fun t ht ↦ hG2_inv hsq hn hε ht) hint]

/-- `ord_{s=1} Ln = ord_{s=1} Λn`. -/
lemma analyticOrderAt_Ln_eq (hsq : Squarefree n) (hn : Odd n) :
    analyticOrderAt (Ln n hsq hn) 1 = analyticOrderAt (Λn n hsq hn) 1 := by
  have hΛ := differentiable_Λn hsq hn
  set A : ℂ := ((2 * π / cN n : ℝ) : ℂ)
  have hc := cN_pos (show n ≠ 0 by rintro rfl; simp at hn)
  have hA0 : A ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  set h : ℂ → ℂ := fun s ↦ A ^ s * (Complex.Gamma s)⁻¹
  have hh : Differentiable ℂ h :=
    (differentiable_id.const_cpow (Or.inl hA0)).mul Complex.differentiable_one_div_Gamma
  have hLeq : Ln n hsq hn = h * Λn n hsq hn := funext fun s ↦ by
    simp only [Ln, h, Pi.mul_apply, A]; ring
  have hh1 : h 1 ≠ 0 := by simp [h, hA0]
  rw [hLeq, analyticOrderAt_mul (hh.analyticAt 1) (hΛ.analyticAt 1),
    (hh.analyticAt 1).analyticOrderAt_eq_zero.2 hh1, zero_add]

/-- **If `L(E_n, 1) = 0` (root number `+1`) and `∫_{1}^{∞} (log x)² Re G > 0`, then
`ord_{s=1} L(E_n, s) = 2`.** -/
theorem analyticOrderAt_Ln_eq_two (hsq : Squarefree n) (hn : Odd n) (hε : εn n = 1)
    (h0 : Ln n hsq hn 1 = 0) (hI : 0 < ∫ x in Ioi 1, hG2 n x) :
    analyticOrderAt (Ln n hsq hn) 1 = 2 := by
  have hΛ := differentiable_Λn hsq hn
  have h2 := two_le_order_Ln hsq hn hε h0
  rw [analyticOrderAt_Ln_eq] at h2 ⊢
  obtain ⟨hΛ0, hΛ1⟩ := eq_zero_of_two_le_order hΛ h2
  rw [analyticOrderAt_eq_add_two hΛ hΛ0 hΛ1, enat_add_two_eq_two,
    (hΛ.analyticAt 1).deriv.deriv.analyticOrderAt_eq_zero]
  intro h
  have := deriv_deriv_Λn_one_re hsq hn hε
  rw [h, Complex.zero_re] at this
  linarith

end BSDTrackA
