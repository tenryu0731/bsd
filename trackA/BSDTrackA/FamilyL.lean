import BSDTrackA.FamilyFE
import BSDTrackA.CM64Coeff
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

/-!
# Entire L-functions with functional equation for the twisted family

For odd squarefree `n`, `Gn n x = K n (2x/(√32 n))` is a strong FE-pair of weight 2 and root
number `ε = χ₄(n) J(2|n)`. Hence `Λn n` is entire with `Λn n (2 - s) = ε Λn n s`, and
`Ln n s = (2π/(√32 n))^s Λn n s / Γ(s)` is entire and equals `Σ J(m|n) cfun(m) m^{-s}` for
`Re s > 3/2`.
-/

open Real Set Filter Asymptotics MeasureTheory HurwitzZeta

namespace BSDTrackA.Family

open CM32 ThetaZMod TwistCRT

variable {n : ℕ}

/-- The twisted lattice coefficient `aco(x) J(N x | n)`. -/
def acon (n : ℕ) (x : ℤ × ℤ) : ℤ := aco x * jacobiSym (nrm x) n

lemma abs_acon_le (n : ℕ) (x : ℤ × ℤ) : |(acon n x : ℝ)| ≤ |(x.1 : ℝ)| := by
  unfold acon
  push_cast
  rw [abs_mul]
  have h : |((jacobiSym (nrm x) n : ℤ) : ℝ)| ≤ 1 := by
    rcases jacobiSym.trichotomy (nrm x) n with h | h | h <;> rw [h] <;> simp
  calc |(aco x : ℝ)| * |((jacobiSym (nrm x) n : ℤ) : ℝ)| ≤ |(aco x : ℝ)| * 1 :=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ ≤ |(x.1 : ℝ)| := by rw [mul_one]; exact abs_aco_le x

lemma acon_eq_zero_or_nrm_pos (n : ℕ) (x : ℤ × ℤ) : acon n x = 0 ∨ 0 < nrm x := by
  rcases aco_eq_zero_or_nrm_pos x with h | h
  · left; simp [acon, h]
  · right; exact h

lemma kw_eq (n : ℕ) (t : ℝ) (x : ℤ × ℤ) :
    kw n t x = (acon n x : ℂ) * (rexp (-(π * nrm x) * t) : ℂ) := by
  simp only [kw, rad, tw, acon, nrm]
  push_cast
  ring_nf

lemma Kn_eq_kval (n : ℕ) [NeZero n] {t : ℝ} (ht : 0 < t) : Kn n t = kval (Ψn n) t := by
  have hdir := hasSum_lattice (Ψn n) ht
  simp only [direct_weight] at hdir
  exact (hasSum_Kn n ht).unique hdir

lemma continuousOn_Kn (n : ℕ) [NeZero n] : ContinuousOn (Kn n) (Ioi 0) := by
  have hN : ∀ t ∈ Ioi (0 : ℝ), ((4 * n : ℕ) : ℝ) ^ 2 * t ∈ Ioi (0 : ℝ) := by
    intro t ht
    have : (0 : ℝ) < ((4 * n : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (4 * n))
    exact mul_pos (pow_pos this 2) ht
  have hc : ContinuousOn (fun t ↦ kval (Ψn n) t) (Ioi (0 : ℝ)) := by
    unfold kval
    refine continuousOn_finsetSum _ fun p _ ↦ ?_
    refine continuousOn_const.mul (ContinuousOn.mul (continuousOn_const.mul ?_) ?_)
    · exact Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_oddKernel _).comp (continuousOn_const.mul continuousOn_id) hN)
    · exact Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_evenKernel _).comp (continuousOn_const.mul continuousOn_id) hN)
  exact hc.congr fun t ht ↦ Kn_eq_kval n ht

/-- Exponential decay. -/
lemma norm_Kn_le (n : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    ‖Kn n t‖ ≤ (∑' x : ℤ × ℤ, |(x.1 : ℝ)| * gw (1 / 2) x) * rexp (-π * (t - 1)) := by
  have hs1 : Summable (fun x : ℤ × ℤ ↦ |(x.1 : ℝ)| * gw (1 / 2) x) :=
    summable_abs_gw (by norm_num)
  have hb : ∀ x, ‖kw n t x‖ ≤ rexp (-π * (t - 1)) * (|(x.1 : ℝ)| * gw (1 / 2) x) := by
    intro x
    rw [kw_eq, norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    rcases acon_eq_zero_or_nrm_pos n x with h0 | hpos
    · rw [h0]; simp only [Int.cast_zero, abs_zero, zero_mul]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (abs_nonneg _) (gw_nonneg _ _))
    have hN : (1 : ℝ) ≤ nrm x := by exact_mod_cast hpos
    calc |(acon n x : ℝ)| * rexp (-(π * nrm x) * t)
        ≤ |(x.1 : ℝ)| * (rexp (-π * (t - 1)) * gw (1 / 2) x) := by
          refine mul_le_mul (abs_acon_le n x) ?_ (Real.exp_pos _).le (abs_nonneg _)
          rw [gw, ← Real.exp_add]
          apply Real.exp_le_exp.2
          have : (nrm x : ℝ) = (x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2 := by simp [nrm]
          rw [← this]
          nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.2 hN)) (sub_nonneg.2 ht)]
      _ = rexp (-π * (t - 1)) * (|(x.1 : ℝ)| * gw (1 / 2) x) := by ring
  have ht0 : 0 < t := by linarith
  calc ‖Kn n t‖ ≤ ∑' x, ‖kw n t x‖ := norm_tsum_le_tsum_norm (summable_kw n ht0).norm
    _ ≤ ∑' x, rexp (-π * (t - 1)) * (|(x.1 : ℝ)| * gw (1 / 2) x) :=
        Summable.tsum_le_tsum hb (summable_kw n ht0).norm (hs1.mul_left _)
    _ = _ := by rw [tsum_mul_left]; ring

lemma isBigO_Kn (n : ℕ) : Kn n =O[atTop] (fun t ↦ rexp (-π * t)) := by
  set S := ∑' x : ℤ × ℤ, |(x.1 : ℝ)| * gw (1 / 2) x
  refine IsBigO.of_bound (S * rexp π) ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine (norm_Kn_le n ht).trans (le_of_eq ?_)
  simp only [S]; rw [mul_assoc, ← Real.exp_add]; ring_nf

/-! ## The FE-pair -/

/-- `√(32 n²)`, the square root of the conductor. -/
noncomputable def cN (n : ℕ) : ℝ := √32 * n

lemma cN_pos (hn : n ≠ 0) : 0 < cN n := by
  unfold cN; have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  positivity

lemma cN_sq (n : ℕ) : cN n ^ 2 = 32 * (n : ℝ) ^ 2 := by
  unfold cN; rw [mul_pow, Real.sq_sqrt (by norm_num)]

/-- The rescaled kernel. -/
noncomputable def Gn (n : ℕ) (x : ℝ) : ℂ := Kn n (2 * x / cN n)

/-- The root number `χ₄(n) J(2|n)`. -/
noncomputable def εn (n : ℕ) : ℂ := ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℂ) * (jacobiSym 2 n : ℂ)

lemma εn_sq (hn : Odd n) : εn n ^ 2 = 1 := by
  have h1 : ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℂ) ^ 2 = 1 := by
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    have : n % 2 = 1 := Nat.odd_iff.1 hn
    split_ifs <;> first | omega | norm_num
  have h2 : (jacobiSym 2 n : ℂ) ^ 2 = 1 := by
    have := jacobiSym.sq_one (a := 2) (b := n) (by
      have := Nat.coprime_two_left.2 hn
      simpa [Int.gcd, Nat.Coprime] using this)
    exact_mod_cast this
  rw [εn, mul_pow, h1, h2, one_mul]

lemma Gn_functional_equation (hsq : Squarefree n) (hn : Odd n) {x : ℝ} (hx : 0 < x) :
    Gn n (1 / x) = εn n * (x : ℂ) ^ 2 * Gn n x := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hc := cN_pos hn0
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have ht : 0 < 2 * x / cN n := by positivity
  have h := Kn_functional_equation hsq hn ht
  have e : 2 * (1 / x) / cN n = 1 / (8 * (n : ℝ) ^ 2 * (2 * x / cN n)) := by
    field_simp
    nlinarith [cN_sq n]
  rw [Gn, e, h, Gn, εn]
  have e2 : (8 * (n : ℂ) ^ 2 * ((2 * x / cN n : ℝ) : ℂ) ^ 2) = (x : ℂ) ^ 2 := by
    have : 8 * (n : ℝ) ^ 2 * (2 * x / cN n) ^ 2 = x ^ 2 := by
      field_simp; nlinarith [cN_sq n]
    exact_mod_cast this
  rw [e2]

lemma continuousOn_Gn (hn : n ≠ 0) : ContinuousOn (Gn n) (Ioi 0) := by
  have : NeZero n := ⟨hn⟩
  have hc := cN_pos hn
  refine (continuousOn_Kn n).comp ((continuousOn_const.mul continuousOn_id).div_const _) ?_
  intro x hx; simp only [mem_Ioi] at hx ⊢; positivity

lemma isBigO_rpow_Gn (hn : n ≠ 0) (r : ℝ) : Gn n =O[atTop] (· ^ r) := by
  have hc := cN_pos hn
  have h1 : Tendsto (fun x : ℝ ↦ 2 * x / cN n) atTop atTop :=
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_div_const hc
  have h2 := (isBigO_Kn n).comp_tendsto h1
  have h3 : (fun t ↦ rexp (-π * t)) ∘ (fun x : ℝ ↦ 2 * x / cN n) =
      fun x ↦ rexp (-(2 * π / cN n) * x) := by
    funext x; simp only [Function.comp]; congr 1; ring
  rw [h3] at h2
  exact h2.trans (isLittleO_exp_neg_mul_rpow_atTop (by positivity) _).isBigO

/-- The strong FE-pair `(Gn, Gn)` of weight 2 and root number `εn n`. -/
noncomputable def fePair (n : ℕ) (hsq : Squarefree n) (hn : Odd n) : WeakFEPair ℂ where
  f := Gn n
  g := Gn n
  k := 2
  ε := εn n
  f₀ := 0
  g₀ := 0
  hf_int := (continuousOn_Gn (by rintro rfl; simp at hn)).locallyIntegrableOn measurableSet_Ioi
  hg_int := (continuousOn_Gn (by rintro rfl; simp at hn)).locallyIntegrableOn measurableSet_Ioi
  hk := by norm_num
  hε := by intro h; have := εn_sq hn; rw [h] at this; norm_num at this
  h_feq x hx := by
    rw [Gn_functional_equation hsq hn hx, Real.rpow_two, smul_eq_mul]
    push_cast; ring
  hf_top r := by simpa using isBigO_rpow_Gn (by rintro rfl; simp at hn) r
  hg_top r := by simpa using isBigO_rpow_Gn (by rintro rfl; simp at hn) r

lemma isStrong_fePair (hsq : Squarefree n) (hn : Odd n) : IsStrongFEPair (fePair n hsq hn) where
  hf₀ := rfl
  hg₀ := rfl

/-- The completed L-function, entire. -/
noncomputable def Λn (n : ℕ) (hsq : Squarefree n) (hn : Odd n) : ℂ → ℂ := (fePair n hsq hn).Λ

theorem differentiable_Λn (hsq : Squarefree n) (hn : Odd n) : Differentiable ℂ (Λn n hsq hn) :=
  (isStrong_fePair hsq hn).differentiable_Λ

lemma Λn_eq_mellin (hsq : Squarefree n) (hn : Odd n) : Λn n hsq hn = mellin (Gn n) :=
  (isStrong_fePair hsq hn).Λ_eq

/-- **Functional equation** `Λ(2 - s) = ε Λ(s)`. -/
theorem Λn_functional_equation (hsq : Squarefree n) (hn : Odd n) (s : ℂ) :
    Λn n hsq hn (2 - s) = εn n * Λn n hsq hn s := by
  have h := (fePair n hsq hn).functional_equation s
  have hs : (fePair n hsq hn).symm.Λ = (fePair n hsq hn).Λ := by
    rw [(isStrong_fePair hsq hn).symm_Λ_eq, (isStrong_fePair hsq hn).Λ_eq]; rfl
  rw [hs] at h
  have hk : (((fePair n hsq hn).k : ℝ) : ℂ) = 2 := by simp [fePair]
  rw [hk, smul_eq_mul] at h
  exact h

/-- The L-function `Ln s = (2π/√(32 n²))^s Λn(s) / Γ(s)`. -/
noncomputable def Ln (n : ℕ) (hsq : Squarefree n) (hn : Odd n) (s : ℂ) : ℂ :=
  ((2 * π / cN n : ℝ) : ℂ) ^ s * Λn n hsq hn s * (Complex.Gamma s)⁻¹

theorem differentiable_Ln (hsq : Squarefree n) (hn : Odd n) : Differentiable ℂ (Ln n hsq hn) := by
  have hc := cN_pos (show n ≠ 0 by rintro rfl; simp at hn)
  have h0 : ((2 * π / cN n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π / cN n) ≠ 0)
  exact ((differentiable_id.const_cpow (Or.inl h0)).mul (differentiable_Λn hsq hn)).mul
    Complex.differentiable_one_div_Gamma

lemma hasSum_Gn (n : ℕ) (hn : n ≠ 0) {t : ℝ} (ht : 0 < t) :
    HasSum (fun x : ℤ × ℤ ↦ (acon n x : ℂ) * rexp (-(2 * π * nrm x / cN n) * t)) (Gn n t) := by
  have hc := cN_pos hn
  have h := hasSum_Kn n (show 0 < 2 * t / cN n by positivity)
  refine h.congr_fun fun x ↦ ?_
  rw [kw_eq]
  congr 3
  ring

/-- **`Ln` is the twisted lattice Dirichlet series** for `Re s > 3/2`. -/
theorem hasSum_Ln (hsq : Squarefree n) (hn : Odd n) {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun x : ℤ × ℤ ↦ (acon n x : ℂ) / (nrm x : ℂ) ^ s) (Ln n hsq hn s) := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hc := cN_pos hn0
  have hs0 : 0 < s.re := by linarith
  have hM := hasSum_mellin (a := fun x ↦ (acon n x : ℂ)) (p := fun x ↦ 2 * π * nrm x / cN n)
    (F := Gn n) (s := s)
    (fun x ↦ (acon_eq_zero_or_nrm_pos n x).imp (fun h ↦ by simp [h]) fun h ↦ by
      have : (0 : ℝ) < nrm x := by exact_mod_cast h
      positivity)
    hs0 (fun t ht ↦ hasSum_Gn n hn0 ht)
    (CM64.summable_lattice_div (acon n) (abs_acon_le n) (acon_eq_zero_or_nrm_pos n) hc hs)
  rw [← congrFun (Λn_eq_mellin hsq hn) s] at hM
  have hΓ := Complex.Gamma_ne_zero_of_re_pos hs0
  have := hM.mul_left (((2 * π / cN n : ℝ) : ℂ) ^ s * (Complex.Gamma s)⁻¹)
  convert this using 1
  · funext x
    rcases acon_eq_zero_or_nrm_pos n x with h0 | hpos
    · simp [h0]
    have hN : (0 : ℝ) ≤ nrm x := by exact_mod_cast hpos.le
    have hlam : (0 : ℝ) ≤ 2 * π / cN n := by positivity
    rw [show ((2 * π * nrm x / cN n : ℝ) : ℂ) = ((2 * π / cN n : ℝ) : ℂ) * ((nrm x : ℝ) : ℂ) by
      push_cast; ring, Complex.mul_cpow_ofReal_nonneg hlam hN]
    have h1 : ((2 * π / cN n : ℝ) : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; exfalso
      exact (by positivity : (2 * π / cN n : ℝ) ≠ 0) (by exact_mod_cast h)
    rw [Complex.ofReal_intCast]
    field_simp
  · rw [Ln]; ring

end BSDTrackA.Family
