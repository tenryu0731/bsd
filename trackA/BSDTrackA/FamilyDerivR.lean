import BSDTrackA.FamilyDeriv2

/-!
# Higher derivatives at the centre and a conditional rank-`r` BSD theorem for `y² = x³ - n² x`

* `iteratedDeriv_mellin`: for a rapidly decaying `f`, `(mellin f)^{(k)} = mellin ((log)^k • f)`.
* `iteratedDeriv_Λn_one_re`: if `εn n = (-1)^r`, then
  `Re Λ^{(r)}(1) = 2 ∫_{1}^{∞} (log x)^r Re G(x) dx`.
* `analyticOrderAt_eq_add`: `r ≤ ord_a f ⇒ ord_a f = ord_a f^{(r)} + r`.
* `analyticOrderAt_Ln_eq_of_vanishing`: if `ord_{s=1} L ≥ r` (the exact vanishing of the lower derivatives,
  **not** forced by the functional equation when `r ≥ 2`) and `∫_{1}^{∞} (log x)^r Re G ≠ 0`
  (a numerically certifiable statement), then `ord_{s=1} L(E_n, s) = r`.
* `bsdRank_ECN_of_order`: together with `rank E_n(ℚ) = r`, BSD (rank part) for `E_n`.

The hypothesis `r ≤ ord` is the identity that is missing for general rank; it is stated as a
hypothesis, not an axiom.
-/

open Real Set Filter Asymptotics MeasureTheory Topology

namespace BSDTrackA

open Family

/-! ### Iterated Mellin derivatives -/

lemma RapidDecay.log_pow_smul {f : ℝ → ℂ} (hf : RapidDecay f) (k : ℕ) :
    RapidDecay (fun t ↦ Real.log t ^ k • f t) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    have := ih.log_smul
    convert this using 2 with t
    rw [smul_smul, pow_succ, mul_comm]

lemma iteratedDeriv_mellin {f : ℝ → ℂ} (hf : RapidDecay f) (k : ℕ) :
    iteratedDeriv k (mellin f) = mellin (fun t ↦ Real.log t ^ k • f t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, (hf.log_pow_smul k).deriv_mellin]
    congr 1
    funext t
    rw [smul_smul, pow_succ, mul_comm]

/-! ### The kernel -/

variable {n : ℕ}

/-- `(log x)^r Re G(x)`. -/
noncomputable def hGr (n r : ℕ) (x : ℝ) : ℝ := Real.log x ^ r * (Gn n x).re

lemma mellin_log_pow_re (hsq : Squarefree n) (hn : Odd n) (r : ℕ) :
    IntegrableOn (hGr n r) (Ioi 0) ∧
      (mellin (fun t ↦ Real.log t ^ r • Gn n t) 1).re = ∫ x in Ioi 0, hGr n r x := by
  have hG := (rapidDecay_Gn hsq hn).log_pow_smul r
  have hconv : MellinConvergent (fun t ↦ Real.log t ^ r • Gn n t) 1 := by
    exact mellinConvergent_of_isBigO_rpow (a := 2) (b := 0)
      (hG.1.locallyIntegrableOn measurableSet_Ioi) (hG.2.1 _) (by norm_num) (hG.2.2 _)
      (by norm_num)
  simp only [MellinConvergent, mellin, sub_self, Complex.cpow_zero, one_smul] at hconv ⊢
  have hfun : ∀ t : ℝ, (Real.log t ^ r • Gn n t).re = hGr n r t := by
    intro t
    simp only [hGr, Complex.real_smul, Complex.re_ofReal_mul]
  refine ⟨hconv.re.congr_fun (fun t _ ↦ hfun t) measurableSet_Ioi, ?_⟩
  have := integral_re (𝕜 := ℂ) hconv
  refine Eq.trans this.symm ?_
  exact setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ hfun t)

lemma hGr_inv (hsq : Squarefree n) (hn : Odd n) {r : ℕ} (hε : εn n = (-1) ^ r) {t : ℝ}
    (ht : 0 < t) : hGr n r t⁻¹ = t ^ 2 * hGr n r t := by
  have h := Gn_functional_equation hsq hn ht
  rw [one_div, hε] at h
  simp only [hGr, Real.log_inv, h]
  rw [show ((-1 : ℂ) ^ r * (t : ℂ) ^ 2) = (((-1) ^ r * t ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.re_ofReal_mul, neg_pow]
  ring_nf
  rw [mul_comm r 2, pow_mul]
  norm_num

/-- **`Re Λ^{(r)}(1) = 2 ∫_{1}^{∞} (log x)^r Re G(x) dx` when `εn n = (-1)^r`.** -/
theorem iteratedDeriv_Λn_one_re (hsq : Squarefree n) (hn : Odd n) {r : ℕ}
    (hε : εn n = (-1) ^ r) :
    (iteratedDeriv r (Λn n hsq hn) 1).re = 2 * ∫ x in Ioi 1, hGr n r x := by
  rw [Λn_eq_mellin, iteratedDeriv_mellin (rapidDecay_Gn hsq hn)]
  obtain ⟨hint, hre⟩ := mellin_log_pow_re hsq hn r
  rw [hre, integral_eq_two_mul (fun t ht ↦ hGr_inv hsq hn hε ht) hint]

/-! ### Orders of vanishing -/

lemma analyticOrderAt_eq_add {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticOnNhd ℂ f Set.univ) (r : ℕ)
    (hr : (r : ℕ∞) ≤ analyticOrderAt f a) :
    analyticOrderAt f a = analyticOrderAt (iteratedDeriv r f) a + r := by
  induction r generalizing f with
  | zero => simp
  | succ r ih =>
    have hA := hf a (Set.mem_univ a)
    have hfa : f a = 0 := by
      by_contra hne
      rw [hA.analyticOrderAt_eq_zero.2 hne] at hr
      norm_num at hr
    have e1 := hA.analyticOrderAt_deriv_add_one
    simp only [hfa, sub_zero] at e1
    have hr' : (r : ℕ∞) ≤ analyticOrderAt (deriv f) a := by
      rw [← e1] at hr
      push_cast at hr
      exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 hr
    rw [← e1, ih hf.deriv hr', iteratedDeriv_succ']
    push_cast
    ring

lemma analyticOnNhd_iteratedDeriv {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Set.univ) (k : ℕ) :
    AnalyticOnNhd ℂ (iteratedDeriv k f) Set.univ := by
  induction k with
  | zero => simpa using hf
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

/-- `ord_{s=1} Ln = r` from `ord ≥ r` and `Λ^{(r)}(1) ≠ 0`. -/
theorem analyticOrderAt_Ln_eq_of_vanishing (hsq : Squarefree n) (hn : Odd n) {r : ℕ}
    (hε : εn n = (-1) ^ r) (hvan : (r : ℕ∞) ≤ analyticOrderAt (Ln n hsq hn) 1)
    (hI : ∫ x in Ioi 1, hGr n r x ≠ 0) :
    analyticOrderAt (Ln n hsq hn) 1 = r := by
  have hΛ : AnalyticOnNhd ℂ (Λn n hsq hn) Set.univ :=
    fun z _ ↦ (differentiable_Λn hsq hn).analyticAt z
  rw [analyticOrderAt_Ln_eq] at hvan ⊢
  rw [analyticOrderAt_eq_add hΛ r hvan]
  have h0 : analyticOrderAt (iteratedDeriv r (Λn n hsq hn)) 1 = 0 := by
    rw [(analyticOnNhd_iteratedDeriv hΛ r 1 (Set.mem_univ 1)).analyticOrderAt_eq_zero]
    intro h
    have := iteratedDeriv_Λn_one_re hsq hn hε
    rw [h, Complex.zero_re] at this
    exact hI (by linarith)
  rw [h0, zero_add]

/-- **Conditional rank-`r` BSD for `y² = x³ - n² x`.** If `εn n = (-1)^r`, the lower derivatives
vanish exactly (`ord_{s=1} L ≥ r`), `∫_{1}^{∞} (log x)^r Re G ≠ 0` and `rank E_n(ℚ) = r`, then the
rank part of BSD holds for `E_n`. -/
theorem bsdRank_ECN_of_order (hsq : Squarefree n) (hn : Odd n) {r : ℕ}
    (hε : εn n = (-1) ^ r) (hvan : (r : ℕ∞) ≤ analyticOrderAt (Ln n hsq hn) 1)
    (hI : ∫ x in Ioi 1, hGr n r x ≠ 0) (hrank : mwRank (BsdB.ECN n) = r) :
    BSDRank (BsdB.ECN n) := by
  rw [bsdRank_ECN_iff_order hsq hn, hrank, analyticOrderAt_Ln_eq_of_vanishing hsq hn hε hvan hI]

end BSDTrackA
