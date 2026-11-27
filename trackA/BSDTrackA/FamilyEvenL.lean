import BSDTrackA.FamilyEven
import BSDTrackA.FamilyL

/-!
# Entire L-functions for `y² = x³ - (2m)² x`, `m` odd squarefree

`GE m x = KE m (2x/(8m))` is a strong FE-pair of weight 2 and root number `χ₄(m)`.
Hence `ΛE m` is entire with `ΛE m (2 - s) = χ₄(m) ΛE m s`, and
`LnE m s = (2π/(8m))^s ΛE m s / Γ(s)` is entire and equals the lattice Dirichlet series
`Σ aco(x) χ₈(N x) J(N x | m) N(x)^{-s}` for `Re s > 3/2`.
-/

open Real Set Filter Asymptotics MeasureTheory HurwitzZeta

namespace BSDTrackA.Family

open CM32 ThetaZMod TwistCRT

variable {m : ℕ}

/-- The lattice coefficient `aco(x) χ₈(N x) J(N x | m)`. -/
def acoE (m : ℕ) (x : ℤ × ℤ) : ℤ := aco x * c8 (nrm x) * jacobiSym (nrm x) m

lemma abs_acoE_le (m : ℕ) (x : ℤ × ℤ) : |(acoE m x : ℝ)| ≤ |(x.1 : ℝ)| := by
  unfold acoE
  push_cast
  rw [abs_mul, abs_mul]
  have h : |((jacobiSym (nrm x) m : ℤ) : ℝ)| ≤ 1 := by
    rcases jacobiSym.trichotomy (nrm x) m with h | h | h <;> rw [h] <;> simp
  calc |(aco x : ℝ)| * |(c8 (nrm x) : ℝ)| * |((jacobiSym (nrm x) m : ℤ) : ℝ)|
      ≤ |(aco x : ℝ)| * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (abs_c8_le _) (abs_nonneg _)) h (abs_nonneg _)
          (by positivity)
    _ ≤ |(x.1 : ℝ)| := by rw [mul_one, mul_one]; exact abs_aco_le x

lemma acoE_eq_zero_or_nrm_pos (m : ℕ) (x : ℤ × ℤ) : acoE m x = 0 ∨ 0 < nrm x := by
  rcases aco_eq_zero_or_nrm_pos x with h | h
  · left; simp [acoE, h]
  · right; exact h

lemma kwE_eq (m : ℕ) (t : ℝ) (x : ℤ × ℤ) :
    kwE m t x = (acoE m x : ℂ) * (rexp (-(π * nrm x) * t) : ℂ) := by
  simp only [kwE, rad, tw, acoE, nrm]
  push_cast
  ring_nf

lemma KE_eq_kval (m : ℕ) [NeZero m] {t : ℝ} (ht : 0 < t) : KE m t = kval (ΨE m) t := by
  have hdir := hasSum_lattice (ΨE m) ht
  simp only [direct_weightE] at hdir
  exact (hasSum_KE m ht).unique hdir

lemma continuousOn_KE (m : ℕ) [NeZero m] : ContinuousOn (KE m) (Ioi 0) := by
  have hN : ∀ t ∈ Ioi (0 : ℝ), ((8 * m : ℕ) : ℝ) ^ 2 * t ∈ Ioi (0 : ℝ) := by
    intro t ht
    have : (0 : ℝ) < ((8 * m : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (8 * m))
    exact mul_pos (pow_pos this 2) ht
  have hc : ContinuousOn (fun t ↦ kval (ΨE m) t) (Ioi (0 : ℝ)) := by
    unfold kval
    refine continuousOn_finsetSum _ fun p _ ↦ ?_
    refine continuousOn_const.mul (ContinuousOn.mul (continuousOn_const.mul ?_) ?_)
    · exact Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_oddKernel _).comp (continuousOn_const.mul continuousOn_id) hN)
    · exact Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_evenKernel _).comp (continuousOn_const.mul continuousOn_id) hN)
  exact hc.congr fun t ht ↦ KE_eq_kval m ht

lemma norm_KE_le (m : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    ‖KE m t‖ ≤ (∑' x : ℤ × ℤ, |(x.1 : ℝ)| * gw (1 / 2) x) * rexp (-π * (t - 1)) := by
  have hs1 : Summable (fun x : ℤ × ℤ ↦ |(x.1 : ℝ)| * gw (1 / 2) x) :=
    summable_abs_gw (by norm_num)
  have hb : ∀ x, ‖kwE m t x‖ ≤ rexp (-π * (t - 1)) * (|(x.1 : ℝ)| * gw (1 / 2) x) := by
    intro x
    rw [kwE_eq, norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    rcases acoE_eq_zero_or_nrm_pos m x with h0 | hpos
    · rw [h0]; simp only [Int.cast_zero, abs_zero, zero_mul]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (abs_nonneg _) (gw_nonneg _ _))
    have hN : (1 : ℝ) ≤ nrm x := by exact_mod_cast hpos
    calc |(acoE m x : ℝ)| * rexp (-(π * nrm x) * t)
        ≤ |(x.1 : ℝ)| * (rexp (-π * (t - 1)) * gw (1 / 2) x) := by
          refine mul_le_mul (abs_acoE_le m x) ?_ (Real.exp_pos _).le (abs_nonneg _)
          rw [gw, ← Real.exp_add]
          apply Real.exp_le_exp.2
          have : (nrm x : ℝ) = (x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2 := by simp [nrm]
          rw [← this]
          nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.2 hN)) (sub_nonneg.2 ht)]
      _ = rexp (-π * (t - 1)) * (|(x.1 : ℝ)| * gw (1 / 2) x) := by ring
  have ht0 : 0 < t := by linarith
  calc ‖KE m t‖ ≤ ∑' x, ‖kwE m t x‖ := norm_tsum_le_tsum_norm (summable_kwE m ht0).norm
    _ ≤ ∑' x, rexp (-π * (t - 1)) * (|(x.1 : ℝ)| * gw (1 / 2) x) :=
        Summable.tsum_le_tsum hb (summable_kwE m ht0).norm (hs1.mul_left _)
    _ = _ := by rw [tsum_mul_left]; ring

lemma isBigO_KE (m : ℕ) : KE m =O[atTop] (fun t ↦ rexp (-π * t)) := by
  set S := ∑' x : ℤ × ℤ, |(x.1 : ℝ)| * gw (1 / 2) x
  refine IsBigO.of_bound (S * rexp π) ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine (norm_KE_le m ht).trans (le_of_eq ?_)
  simp only [S]; rw [mul_assoc, ← Real.exp_add]; ring_nf

/-! ## The FE-pair -/

/-- `8 m`, the square root of the conductor `64 m²`. -/
noncomputable def cE (m : ℕ) : ℝ := 8 * m

lemma cE_pos (hm : m ≠ 0) : 0 < cE m := by
  unfold cE; have : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  positivity

/-- The rescaled kernel. -/
noncomputable def GE (m : ℕ) (x : ℝ) : ℂ := KE m (2 * x / cE m)

/-- The root number `χ₄(m)`. -/
noncomputable def εE (m : ℕ) : ℂ := ((ZMod.χ₄ (m : ZMod 4) : ℤ) : ℂ)

lemma εE_sq (hm : Odd m) : εE m ^ 2 = 1 := by
  rw [εE, ZMod.χ₄_nat_eq_if_mod_four]
  have : m % 2 = 1 := Nat.odd_iff.1 hm
  split_ifs <;> first | omega | norm_num

lemma GE_functional_equation (hsq : Squarefree m) (hm : Odd m) {x : ℝ} (hx : 0 < x) :
    GE m (1 / x) = εE m * (x : ℂ) ^ 2 * GE m x := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hc := cE_pos hm0
  have hmR : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
  have ht : 0 < 2 * x / cE m := by positivity
  have h := KE_functional_equation hsq hm ht
  have e : 2 * (1 / x) / cE m = 1 / (16 * (m : ℝ) ^ 2 * (2 * x / cE m)) := by
    unfold cE; field_simp; ring
  rw [GE, e, h, GE, εE]
  have e2 : (16 * (m : ℂ) ^ 2 * ((2 * x / cE m : ℝ) : ℂ) ^ 2) = (x : ℂ) ^ 2 := by
    have : 16 * (m : ℝ) ^ 2 * (2 * x / cE m) ^ 2 = x ^ 2 := by
      unfold cE; field_simp; ring
    exact_mod_cast this
  rw [e2]

lemma continuousOn_GE (hm : m ≠ 0) : ContinuousOn (GE m) (Ioi 0) := by
  have : NeZero m := ⟨hm⟩
  have hc := cE_pos hm
  refine (continuousOn_KE m).comp ((continuousOn_const.mul continuousOn_id).div_const _) ?_
  intro x hx; simp only [mem_Ioi] at hx ⊢; positivity

lemma isBigO_rpow_GE (hm : m ≠ 0) (r : ℝ) : GE m =O[atTop] (· ^ r) := by
  have hc := cE_pos hm
  have h1 : Tendsto (fun x : ℝ ↦ 2 * x / cE m) atTop atTop :=
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_div_const hc
  have h2 := (isBigO_KE m).comp_tendsto h1
  have h3 : (fun t ↦ rexp (-π * t)) ∘ (fun x : ℝ ↦ 2 * x / cE m) =
      fun x ↦ rexp (-(2 * π / cE m) * x) := by
    funext x; simp only [Function.comp]; congr 1; ring
  rw [h3] at h2
  exact h2.trans (isLittleO_exp_neg_mul_rpow_atTop (by positivity) _).isBigO

/-- The strong FE-pair `(GE, GE)` of weight 2 and root number `χ₄(m)`. -/
noncomputable def fePairE (m : ℕ) (hsq : Squarefree m) (hm : Odd m) : WeakFEPair ℂ where
  f := GE m
  g := GE m
  k := 2
  ε := εE m
  f₀ := 0
  g₀ := 0
  hf_int := (continuousOn_GE (by rintro rfl; simp at hm)).locallyIntegrableOn measurableSet_Ioi
  hg_int := (continuousOn_GE (by rintro rfl; simp at hm)).locallyIntegrableOn measurableSet_Ioi
  hk := by norm_num
  hε := by intro h; have := εE_sq hm; rw [h] at this; norm_num at this
  h_feq x hx := by
    rw [GE_functional_equation hsq hm hx, Real.rpow_two, smul_eq_mul]
    push_cast; ring
  hf_top r := by simpa using isBigO_rpow_GE (by rintro rfl; simp at hm) r
  hg_top r := by simpa using isBigO_rpow_GE (by rintro rfl; simp at hm) r

lemma isStrong_fePairE (hsq : Squarefree m) (hm : Odd m) : IsStrongFEPair (fePairE m hsq hm) where
  hf₀ := rfl
  hg₀ := rfl

/-- The completed L-function, entire. -/
noncomputable def ΛE (m : ℕ) (hsq : Squarefree m) (hm : Odd m) : ℂ → ℂ := (fePairE m hsq hm).Λ

theorem differentiable_ΛE (hsq : Squarefree m) (hm : Odd m) :
    Differentiable ℂ (ΛE m hsq hm) :=
  (isStrong_fePairE hsq hm).differentiable_Λ

lemma ΛE_eq_mellin (hsq : Squarefree m) (hm : Odd m) : ΛE m hsq hm = mellin (GE m) :=
  (isStrong_fePairE hsq hm).Λ_eq

/-- **Functional equation** `Λ(2 - s) = χ₄(m) Λ(s)`. -/
theorem ΛE_functional_equation (hsq : Squarefree m) (hm : Odd m) (s : ℂ) :
    ΛE m hsq hm (2 - s) = εE m * ΛE m hsq hm s := by
  have h := (fePairE m hsq hm).functional_equation s
  have hs : (fePairE m hsq hm).symm.Λ = (fePairE m hsq hm).Λ := by
    rw [(isStrong_fePairE hsq hm).symm_Λ_eq, (isStrong_fePairE hsq hm).Λ_eq]; rfl
  rw [hs] at h
  have hk : (((fePairE m hsq hm).k : ℝ) : ℂ) = 2 := by simp [fePairE]
  rw [hk, smul_eq_mul] at h
  exact h

/-- The L-function `LnE s = (2π/(8m))^s ΛE(s) / Γ(s)`. -/
noncomputable def LnE (m : ℕ) (hsq : Squarefree m) (hm : Odd m) (s : ℂ) : ℂ :=
  ((2 * π / cE m : ℝ) : ℂ) ^ s * ΛE m hsq hm s * (Complex.Gamma s)⁻¹

theorem differentiable_LnE (hsq : Squarefree m) (hm : Odd m) :
    Differentiable ℂ (LnE m hsq hm) := by
  have hc := cE_pos (show m ≠ 0 by rintro rfl; simp at hm)
  have h0 : ((2 * π / cE m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π / cE m) ≠ 0)
  exact ((differentiable_id.const_cpow (Or.inl h0)).mul (differentiable_ΛE hsq hm)).mul
    Complex.differentiable_one_div_Gamma

lemma hasSum_GE (m : ℕ) (hm : m ≠ 0) {t : ℝ} (ht : 0 < t) :
    HasSum (fun x : ℤ × ℤ ↦ (acoE m x : ℂ) * rexp (-(2 * π * nrm x / cE m) * t)) (GE m t) := by
  have hc := cE_pos hm
  have h := hasSum_KE m (show 0 < 2 * t / cE m by positivity)
  refine h.congr_fun fun x ↦ ?_
  rw [kwE_eq]
  congr 3
  ring

/-- **`LnE` is the lattice Dirichlet series** for `Re s > 3/2`. -/
theorem hasSum_LnE (hsq : Squarefree m) (hm : Odd m) {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun x : ℤ × ℤ ↦ (acoE m x : ℂ) / (nrm x : ℂ) ^ s) (LnE m hsq hm s) := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hc := cE_pos hm0
  have hs0 : 0 < s.re := by linarith
  have hM := hasSum_mellin (a := fun x ↦ (acoE m x : ℂ)) (p := fun x ↦ 2 * π * nrm x / cE m)
    (F := GE m) (s := s)
    (fun x ↦ (acoE_eq_zero_or_nrm_pos m x).imp (fun h ↦ by simp [h]) fun h ↦ by
      have : (0 : ℝ) < nrm x := by exact_mod_cast h
      positivity)
    hs0 (fun t ht ↦ hasSum_GE m hm0 ht)
    (CM64.summable_lattice_div (acoE m) (abs_acoE_le m) (acoE_eq_zero_or_nrm_pos m) hc hs)
  rw [← congrFun (ΛE_eq_mellin hsq hm) s] at hM
  have hΓ := Complex.Gamma_ne_zero_of_re_pos hs0
  have := hM.mul_left (((2 * π / cE m : ℝ) : ℂ) ^ s * (Complex.Gamma s)⁻¹)
  convert this using 1
  · funext x
    rcases acoE_eq_zero_or_nrm_pos m x with h0 | hpos
    · simp [h0]
    have hN : (0 : ℝ) ≤ nrm x := by exact_mod_cast hpos.le
    have hlam : (0 : ℝ) ≤ 2 * π / cE m := by positivity
    rw [show ((2 * π * nrm x / cE m : ℝ) : ℂ) = ((2 * π / cE m : ℝ) : ℂ) * ((nrm x : ℝ) : ℂ) by
      push_cast; ring, Complex.mul_cpow_ofReal_nonneg hlam hN]
    have h1 : ((2 * π / cE m : ℝ) : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; exfalso
      exact (by positivity : (2 * π / cE m : ℝ) ≠ 0) (by exact_mod_cast h)
    rw [Complex.ofReal_intCast]
    field_simp
  · rw [LnE]; ring

end BSDTrackA.Family
