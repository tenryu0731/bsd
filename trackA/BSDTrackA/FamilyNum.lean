import BSDTrackA.FamilyPosEven
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Numerical certificates for `L(E, 1) ≠ 0`

For a kernel `g x = Σ_v a(v) e^{-β N(v) x}` (`|a v| ≤ |v₁|`):

* `integral_fold`: if `h(1/t) = t² h(t)` then `∫_{(0,1]} h = ∫_{(1,∞)} h`;
* `integral_lower`: `∫_{1}^{∞} g ≥ Σ_{v ∈ box R} a(v) e^{-βN}/(βN) - T/(β(R+1)²)`, where `T` is the
  tail `Σ_{v ∉ box R} |v₁| e^{-βN}`;
* `tail_le`: `T ≤ e^{-δ(R+1)²} · (1+2γ)²/(2γ²) · (1 + (1+2γ)/γ)` for `γ + δ = β`.

With rational bounds for `β` and `e^{-β}`, positivity becomes a finite rational computation.
-/

open Real Set Filter MeasureTheory

namespace BSDTrackA.Family

open CM32

/-! ### Folding -/

lemma integral_fold {h : ℝ → ℝ} (hfe : ∀ t, 0 < t → h t⁻¹ = t ^ 2 * h t) :
    ∫ x in Ioc 0 1, h x = ∫ x in Ioi 1, h x := by
  set f : ℝ → ℂ := (Ioc 0 1).indicator (fun t ↦ ((h t : ℝ) : ℂ))
  have hm := mellin_comp_inv f (-1)
  rw [neg_neg] at hm
  have hR : mellin f 1 = ((∫ x in Ioc 0 1, h x : ℝ) : ℂ) := by
    simp only [mellin, sub_self, Complex.cpow_zero, one_smul, f]
    rw [setIntegral_indicator measurableSet_Ioc,
      show Ioi (0 : ℝ) ∩ Ioc 0 1 = Ioc 0 1 by ext; simp]
    exact integral_ofReal
  have hL : mellin (fun t ↦ f t⁻¹) (-1) = ((∫ x in Ioi 1, h x : ℝ) : ℂ) := by
    simp only [mellin]
    rw [setIntegral_congr_fun measurableSet_Ioi (g := (Ici 1).indicator
      (fun t ↦ ((h t : ℝ) : ℂ))) ?_]
    · rw [setIntegral_indicator measurableSet_Ici,
        show Ioi (0 : ℝ) ∩ Ici 1 = Ici 1 by
          ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ici]; constructor
          · exact fun h ↦ h.2
          · exact fun h ↦ ⟨by linarith, h⟩,
        integral_Ici_eq_integral_Ioi]
      exact integral_ofReal
    · intro t (ht : 0 < t)
      simp only [f]
      by_cases h1 : 1 ≤ t
      · have hmem : t⁻¹ ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, inv_le_one_of_one_le₀ h1⟩
        rw [indicator_of_mem hmem, indicator_of_mem (show t ∈ Ici (1 : ℝ) from h1), hfe t ht,
          smul_eq_mul]
        rw [show ((-1 : ℂ) - 1) = ((-2 : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cpow ht.le]
        push_cast
        rw [← mul_assoc, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
          Real.rpow_neg ht.le, Real.rpow_two, inv_mul_cancel₀ (by positivity)]
        simp
      · push Not at h1
        have hmem : t⁻¹ ∉ Ioc (0 : ℝ) 1 := fun hh ↦ by
          have := hh.2; rw [inv_le_one₀ ht] at this; linarith
        rw [indicator_of_notMem hmem, indicator_of_notMem (show t ∉ Ici (1 : ℝ) from
          fun hh ↦ by simp only [mem_Ici] at hh; linarith), smul_zero]
  rw [hR, hL] at hm
  exact_mod_cast hm.symm

/-- If `h(1/t) = t² h(t)` and `h` is integrable on `(0,∞)`, then `∫_0^∞ h = 2 ∫_1^∞ h`. -/
lemma integral_eq_two_mul {h : ℝ → ℝ} (hfe : ∀ t, 0 < t → h t⁻¹ = t ^ 2 * h t)
    (hi : IntegrableOn h (Ioi 0)) :
    ∫ x in Ioi 0, h x = 2 * ∫ x in Ioi 1, h x := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ),
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi zero_le_one)),
    integral_fold hfe]
  ring

/-! ### From `∫_1^∞ Re G > 0` to `L(1) ≠ 0` -/

variable {n : ℕ}

theorem Ln_one_ne_zero_of_integral (hsq : Squarefree n) (hn : Odd n) (hε : εn n = 1)
    (hI : 0 < ∫ x in Ioi 1, (Gn n x).re) : Ln n hsq hn 1 ≠ 0 := by
  have hM := (isStrong_fePair hsq hn).hasMellin 1
  have hconv := hM.1
  have hval := hM.2
  simp only [MellinConvergent, mellin, sub_self, Complex.cpow_zero, one_smul] at hconv hval
  have hint : IntegrableOn (fun x ↦ (Gn n x).re) (Ioi 0) := by
    have := hconv.re; simpa [fePair] using this
  have hfe : ∀ t, 0 < t → (Gn n t⁻¹).re = t ^ 2 * (Gn n t).re := by
    intro t ht
    have h := Gn_functional_equation hsq hn ht
    rw [one_div, hε, one_mul] at h
    rw [h, show ((t : ℂ) ^ 2) = ((t ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
  have hΛ : (Λn n hsq hn 1).re = ∫ x in Ioi 0, (Gn n x).re := by
    rw [Λn, ← hval]
    have := integral_re (𝕜 := ℂ) hconv
    simpa [fePair] using this.symm
  rw [integral_eq_two_mul hfe hint] at hΛ
  have hΛ0 : Λn n hsq hn 1 ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hΛ; linarith
  have hc := cN_pos (show n ≠ 0 by rintro rfl; simp at hn)
  simp only [Ln, Complex.cpow_one, Complex.Gamma_one, inv_one, mul_one]
  exact mul_ne_zero (by exact_mod_cast (by positivity : (2 * π / cN n : ℝ) ≠ 0)) hΛ0

theorem LnE_one_ne_zero_of_integral {m : ℕ} (hsq : Squarefree m) (hm : Odd m) (hε : εE m = 1)
    (hI : 0 < ∫ x in Ioi 1, (GE m x).re) : LnE m hsq hm 1 ≠ 0 := by
  have hM := (isStrong_fePairE hsq hm).hasMellin 1
  have hconv := hM.1
  have hval := hM.2
  simp only [MellinConvergent, mellin, sub_self, Complex.cpow_zero, one_smul] at hconv hval
  have hint : IntegrableOn (fun x ↦ (GE m x).re) (Ioi 0) := by
    have := hconv.re; simpa [fePairE] using this
  have hfe : ∀ t, 0 < t → (GE m t⁻¹).re = t ^ 2 * (GE m t).re := by
    intro t ht
    have h := GE_functional_equation hsq hm ht
    rw [one_div, hε, one_mul] at h
    rw [h, show ((t : ℂ) ^ 2) = ((t ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
  have hΛ : (ΛE m hsq hm 1).re = ∫ x in Ioi 0, (GE m x).re := by
    rw [ΛE, ← hval]
    have := integral_re (𝕜 := ℂ) hconv
    simpa [fePairE] using this.symm
  rw [integral_eq_two_mul hfe hint] at hΛ
  have hΛ0 : ΛE m hsq hm 1 ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hΛ; linarith
  have hc := cE_pos (show m ≠ 0 by rintro rfl; simp at hm)
  simp only [LnE, Complex.cpow_one, Complex.Gamma_one, inv_one, mul_one]
  exact mul_ne_zero (by exact_mod_cast (by positivity : (2 * π / cE m : ℝ) ≠ 0)) hΛ0

/-! ### Lower bound for `∫_1^∞ g` -/

/-- `N(v)` as a real number. -/
noncomputable def nR (v : ℤ × ℤ) : ℝ := (v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2

/-- The tail weight outside the box. -/
noncomputable def tau (β : ℝ) (R : ℕ) (v : ℤ × ℤ) : ℝ :=
  if v ∈ box R then 0 else |(v.1 : ℝ)| * rexp (-(β * nR v))

lemma nR_ge_of_notMem {R : ℕ} {v : ℤ × ℤ} (h : v ∉ box R) : ((R : ℝ) + 1) ^ 2 ≤ nR v := by
  have h' : (R : ℤ) + 1 ≤ |v.1| ∨ (R : ℤ) + 1 ≤ |v.2| := by
    by_contra hc
    push Not at hc
    apply h
    simp only [box, Finset.mem_product, Finset.mem_Icc]
    have h1 := abs_le.1 (show |v.1| ≤ R by omega)
    have h2 := abs_le.1 (show |v.2| ≤ R by omega)
    exact ⟨h1, h2⟩
  unfold nR
  rcases h' with h' | h'
  · have : ((R : ℝ) + 1) ≤ |(v.1 : ℝ)| := by exact_mod_cast h'
    have := pow_le_pow_left₀ (by positivity) this 2
    rw [sq_abs] at this
    nlinarith [sq_nonneg (v.2 : ℝ)]
  · have : ((R : ℝ) + 1) ≤ |(v.2 : ℝ)| := by exact_mod_cast h'
    have := pow_le_pow_left₀ (by positivity) this 2
    rw [sq_abs] at this
    nlinarith [sq_nonneg (v.1 : ℝ)]

lemma pt_lower {a : ℤ × ℤ → ℝ} {β x : ℝ} (hβ : 0 < β) (hx : 1 ≤ x) (R : ℕ)
    (ha : ∀ v, |a v| ≤ |(v.1 : ℝ)|) (v : ℤ × ℤ) :
    (if v ∈ box R then a v * rexp (-(β * nR v) * x) else 0) -
      tau β R v * rexp (-(β * ((R : ℝ) + 1) ^ 2) * (x - 1)) ≤ a v * rexp (-(β * nR v) * x) := by
  unfold tau
  by_cases hv : v ∈ box R
  · simp [hv]
  · simp only [hv, if_false, zero_sub]
    have hK := nR_ge_of_notMem hv
    have he : rexp (-(β * nR v) * x) ≤
        rexp (-(β * nR v)) * rexp (-(β * ((R : ℝ) + 1) ^ 2) * (x - 1)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have : β * ((R : ℝ) + 1) ^ 2 * (x - 1) ≤ β * nR v * (x - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK hβ.le) (by linarith)
      nlinarith
    have h1 := ha v
    have h2 := neg_abs_le (a v)
    have hE := (Real.exp_pos (-(β * nR v) * x)).le
    have hE2 := (Real.exp_pos (-(β * nR v))).le
    have hE3 := (Real.exp_pos (-(β * ((R : ℝ) + 1) ^ 2) * (x - 1))).le
    have : -(|(v.1 : ℝ)| * rexp (-(β * nR v) * x)) ≤ a v * rexp (-(β * nR v) * x) := by
      nlinarith [abs_nonneg (a v)]
    have h3 : |(v.1 : ℝ)| * rexp (-(β * nR v) * x) ≤
        |(v.1 : ℝ)| * (rexp (-(β * nR v)) * rexp (-(β * ((R : ℝ) + 1) ^ 2) * (x - 1))) :=
      mul_le_mul_of_nonneg_left he (abs_nonneg _)
    nlinarith

lemma integral_exp_Ioi_one {c : ℝ} (hc : 0 < c) :
    ∫ x in Ioi (1 : ℝ), rexp (-c * x) = rexp (-c) / c := by
  rw [integral_exp_mul_Ioi (by linarith)]
  field_simp

theorem integral_lower {a : ℤ × ℤ → ℝ} {g : ℝ → ℝ} {β T : ℝ} (hβ : 0 < β) (R : ℕ)
    (ha : ∀ v, |a v| ≤ |(v.1 : ℝ)|) (h0 : ∀ v, a v = 0 ∨ 0 < nR v)
    (hg : ∀ x, 1 ≤ x → HasSum (fun v ↦ a v * rexp (-(β * nR v) * x)) (g x))
    (hgi : IntegrableOn g (Ioi 1)) (hT : HasSum (tau β R) T) :
    ∑ v ∈ box R, a v * (rexp (-(β * nR v)) / (β * nR v)) - T / (β * ((R : ℝ) + 1) ^ 2) ≤
      ∫ x in Ioi 1, g x := by
  set K := β * ((R : ℝ) + 1) ^ 2 with hK
  have hK0 : 0 < K := by positivity
  set ℓ : ℝ → ℝ := fun x ↦
    ∑ v ∈ box R, a v * rexp (-(β * nR v) * x) - T * (rexp K * rexp (-K * x)) with hℓ
  have hterm : ∀ v, IntegrableOn (fun x ↦ a v * rexp (-(β * nR v) * x)) (Ioi 1) ∧
      ∫ x in Ioi 1, a v * rexp (-(β * nR v) * x) = a v * (rexp (-(β * nR v)) / (β * nR v)) := by
    intro v
    rcases h0 v with h | h
    · simp [h]
    · have hc : 0 < β * nR v := by positivity
      exact ⟨(exp_neg_integrableOn_Ioi 1 hc).const_mul _,
        by rw [integral_const_mul, integral_exp_Ioi_one hc]⟩
  have hexpK : IntegrableOn (fun x ↦ T * (rexp K * rexp (-K * x))) (Ioi 1) :=
    ((exp_neg_integrableOn_Ioi 1 hK0).const_mul _).const_mul _
  have hℓi : IntegrableOn ℓ (Ioi 1) :=
    (integrable_finsetSum _ fun v _ ↦ (hterm v).1).sub hexpK
  have hℓv : ∫ x in Ioi 1, ℓ x =
      ∑ v ∈ box R, a v * (rexp (-(β * nR v)) / (β * nR v)) - T / K := by
    simp only [hℓ]
    rw [integral_sub (integrable_finsetSum _ fun v _ ↦ (hterm v).1) hexpK,
      integral_finsetSum _ fun v _ ↦ (hterm v).1]
    congr 1
    · exact Finset.sum_congr rfl fun v _ ↦ (hterm v).2
    · rw [integral_const_mul, integral_const_mul, integral_exp_Ioi_one hK0, ← mul_div_assoc,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      ring
  rw [← hℓv]
  refine setIntegral_mono_on hℓi hgi measurableSet_Ioi fun x hx ↦ ?_
  have hx1 : 1 ≤ x := le_of_lt hx
  have hs : HasSum (fun v ↦ (if v ∈ box R then a v * rexp (-(β * nR v) * x) else 0) -
      tau β R v * rexp (-(β * ((R : ℝ) + 1) ^ 2) * (x - 1))) (ℓ x) := by
    have h1 : HasSum (fun v ↦ if v ∈ box R then a v * rexp (-(β * nR v) * x) else 0)
        (∑ v ∈ box R, if v ∈ box R then a v * rexp (-(β * nR v) * x) else 0) :=
      hasSum_sum_of_ne_finset_zero (fun v hv ↦ by simp [hv])
    have h2 := hT.mul_right (rexp (-(β * ((R : ℝ) + 1) ^ 2) * (x - 1)))
    convert h1.sub h2 using 1
    simp only [hℓ]
    congr 1
    · exact Finset.sum_congr rfl fun v hv ↦ by simp [hv]
    · rw [← Real.exp_add]; congr 2; ring
  exact hasSum_le (pt_lower hβ hx1 R ha) hs (hg x hx1)

/-! ### The tail -/

/-- Symmetric sums over `ℤ`. -/
lemma hasSum_int_symm {f : ℤ → ℝ} (hf : ∀ k : ℕ, f (-(k + 1 : ℤ)) = f (k + 1))
    (hs : Summable (fun k : ℕ ↦ f (k + 1))) : HasSum f (f 0 + 2 * ∑' k : ℕ, f (k + 1)) := by
  have hA := hs.hasSum
  rw [two_mul, ← add_assoc]
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · rw [← hasSum_nat_add_iff' 1]
    convert hA using 1
    · funext k; push_cast; rfl
    · simp
  · exact hA.congr_fun fun k ↦ by rw [hf]

lemma one_sub_exp_neg_ge {y : ℝ} (hy : 0 < y) : y / (1 + y) ≤ 1 - rexp (-y) := by
  have h := Real.add_one_le_exp y
  rw [Real.exp_neg]
  have hp : 0 < rexp y := Real.exp_pos y
  rw [div_le_iff₀ (by linarith)]
  have : rexp y * (rexp y)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  nlinarith [inv_pos.2 hp]

/-- `Σ_ℤ |k| e^{-γk²} ≤ (1+2γ)²/(2γ²)`. -/
lemma hasSum_absU {γ : ℝ} (hγ : 0 < γ) :
    ∃ U, HasSum (fun k : ℤ ↦ |(k : ℝ)| * rexp (-γ * (k : ℝ) ^ 2)) U ∧
      U ≤ (1 + 2 * γ) ^ 2 / (2 * γ ^ 2) := by
  set ρ := rexp (-(2 * γ))
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hmaj : ∀ k : ℕ, |((k + 1 : ℕ) : ℝ)| * rexp (-γ * ((k + 1 : ℕ) : ℝ) ^ 2) ≤
      ((k : ℝ) + 1) * ρ ^ k := by
    intro k
    push_cast
    rw [abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.exp_natCast_mul]
    apply Real.exp_le_exp.2
    nlinarith [sq_nonneg (k : ℝ)]
  have hgeo : HasSum (fun k : ℕ ↦ ((k : ℝ) + 1) * ρ ^ k) (ρ / (1 - ρ) ^ 2 + (1 - ρ)⁻¹) := by
    have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := ρ)
      (by rw [Real.norm_eq_abs, abs_of_nonneg hρ0]; exact hρ1)
    have h2 := hasSum_geometric_of_lt_one hρ0 hρ1
    convert h1.add h2 using 1; funext k; ring
  have hsum : Summable (fun k : ℕ ↦ |(((k + 1 : ℕ) : ℤ) : ℝ)| *
      rexp (-γ * (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2)) :=
    Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ by exact_mod_cast hmaj k)
      hgeo.summable
  have h := hasSum_int_symm (f := fun k : ℤ ↦ |(k : ℝ)| * rexp (-γ * (k : ℝ) ^ 2))
    (fun k ↦ by push_cast; rw [abs_neg, neg_sq]) (by exact_mod_cast hsum)
  refine ⟨_, h, ?_⟩
  simp only [Int.cast_zero, abs_zero, zero_mul, zero_add]
  have hle : ∑' k : ℕ, |(((k : ℤ) + 1 : ℤ) : ℝ)| * rexp (-γ * (((k : ℤ) + 1 : ℤ) : ℝ) ^ 2) ≤
      ρ / (1 - ρ) ^ 2 + (1 - ρ)⁻¹ := by
    refine hasSum_le (fun k ↦ ?_) (by exact_mod_cast hsum.hasSum) hgeo
    have := hmaj k; push_cast at this ⊢
    rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)] at this
  have h1ρ := one_sub_exp_neg_ge (show 0 < 2 * γ by positivity)
  have hd : 0 < 1 - ρ := by linarith
  have e1 : ρ / (1 - ρ) ^ 2 + (1 - ρ)⁻¹ = 1 / (1 - ρ) ^ 2 := by field_simp; ring
  rw [e1] at hle
  have e2 : 1 / (1 - ρ) ^ 2 ≤ 1 / (2 * γ / (1 + 2 * γ)) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) h1ρ 2)
  have e3 : 1 / (2 * γ / (1 + 2 * γ)) ^ 2 = (1 + 2 * γ) ^ 2 / (4 * γ ^ 2) := by
    field_simp; ring
  have : (2 : ℝ) * ((1 + 2 * γ) ^ 2 / (4 * γ ^ 2)) = (1 + 2 * γ) ^ 2 / (2 * γ ^ 2) := by
    field_simp; ring
  linarith

/-- `Σ_ℤ e^{-γk²} ≤ 1 + (1+2γ)/γ`. -/
lemma hasSum_theta {γ : ℝ} (hγ : 0 < γ) :
    ∃ Θ, HasSum (fun k : ℤ ↦ rexp (-γ * (k : ℝ) ^ 2)) Θ ∧ Θ ≤ 1 + (1 + 2 * γ) / γ := by
  set ρ := rexp (-(2 * γ))
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hmaj : ∀ k : ℕ, rexp (-γ * ((k + 1 : ℕ) : ℝ) ^ 2) ≤ ρ ^ k := by
    intro k
    push_cast
    rw [← Real.exp_natCast_mul]
    apply Real.exp_le_exp.2
    nlinarith [sq_nonneg (k : ℝ)]
  have hgeo := hasSum_geometric_of_lt_one hρ0 hρ1
  have hsum : Summable (fun k : ℕ ↦ rexp (-γ * (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2)) :=
    Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ by exact_mod_cast hmaj k)
      hgeo.summable
  have h := hasSum_int_symm (f := fun k : ℤ ↦ rexp (-γ * (k : ℝ) ^ 2))
    (fun k ↦ by push_cast; rw [neg_sq]) (by exact_mod_cast hsum)
  refine ⟨_, h, ?_⟩
  simp only [Int.cast_zero]
  have hle : ∑' k : ℕ, rexp (-γ * (((k : ℤ) + 1 : ℤ) : ℝ) ^ 2) ≤ (1 - ρ)⁻¹ := by
    refine hasSum_le (fun k ↦ ?_) (by exact_mod_cast hsum.hasSum) hgeo
    have := hmaj k; push_cast at this ⊢; exact this
  have h1ρ := one_sub_exp_neg_ge (show 0 < 2 * γ by positivity)
  have e2 : (1 - ρ)⁻¹ ≤ (2 * γ / (1 + 2 * γ))⁻¹ := inv_anti₀ (by positivity) h1ρ
  have e3 : (2 * γ / (1 + 2 * γ))⁻¹ = (1 + 2 * γ) / (2 * γ) := by field_simp
  have : (0 : ℝ) ^ 2 = 0 := by norm_num
  simp only [mul_zero, this, neg_zero, Real.exp_zero] at *
  have h4 : (2 : ℝ) * ((1 + 2 * γ) / (2 * γ)) = (1 + 2 * γ) / γ := by field_simp
  nlinarith

/-- **Tail bound.** -/
theorem tail_le {β γ δ : ℝ} (R : ℕ) (hγ : 0 < γ) (hδ : 0 ≤ δ) (hβ : β = γ + δ) :
    ∃ T, HasSum (tau β R) T ∧
      T ≤ rexp (-(δ * ((R : ℝ) + 1) ^ 2)) * ((1 + 2 * γ) ^ 2 / (2 * γ ^ 2)) *
        (1 + (1 + 2 * γ) / γ) := by
  obtain ⟨U, hU, hUle⟩ := hasSum_absU hγ
  obtain ⟨Θ, hΘ, hΘle⟩ := hasSum_theta hγ
  have hP := hU.mul hΘ (hU.summable.mul_of_nonneg hΘ.summable (fun _ ↦ by positivity)
    (fun _ ↦ by positivity))
  set c := rexp (-(δ * ((R : ℝ) + 1) ^ 2))
  have hmaj : ∀ v, tau β R v ≤ c * (|(v.1 : ℝ)| * rexp (-γ * (v.1 : ℝ) ^ 2) *
      rexp (-γ * (v.2 : ℝ) ^ 2)) := by
    intro v
    unfold tau
    by_cases hv : v ∈ box R
    · simp only [hv, if_true]; positivity
    · simp only [hv, if_false]
      have hK := nR_ge_of_notMem hv
      rw [show c * (|(v.1 : ℝ)| * rexp (-γ * (v.1 : ℝ) ^ 2) * rexp (-γ * (v.2 : ℝ) ^ 2)) =
        |(v.1 : ℝ)| * (c * rexp (-γ * (v.1 : ℝ) ^ 2) * rexp (-γ * (v.2 : ℝ) ^ 2)) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      simp only [c, ← Real.exp_add]
      apply Real.exp_le_exp.2
      unfold nR at hK ⊢
      rw [hβ]
      nlinarith [mul_le_mul_of_nonneg_left hK hδ]
  have hmajS := hP.mul_left c
  have hτs : Summable (tau β R) :=
    Summable.of_nonneg_of_le (fun v ↦ by unfold tau; split_ifs <;> positivity) hmaj
      hmajS.summable
  refine ⟨_, hτs.hasSum, ?_⟩
  refine (hasSum_le hmaj hτs.hasSum hmajS).trans ?_
  have hc : 0 ≤ c := (Real.exp_pos _).le
  have hU0 : 0 ≤ U := hU.nonneg fun _ ↦ by positivity
  have hΘ0 : 0 ≤ Θ := hΘ.nonneg fun _ ↦ by positivity
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  exact mul_le_mul hUle hΘle hΘ0 (by positivity)

/-! ### Rational certificates -/

lemma nR_eq (v : ℤ × ℤ) : nR v = ((nrm v : ℤ) : ℝ) := by simp [nR, nrm]

/-- Rational lower bound for `a e^{-βN}/(βN)`. -/
def Lq' (a N : ℤ) (rl rh bl bh : ℚ) : ℚ :=
  if a = 0 then 0 else if 0 < a then a * rl ^ N.toNat / (bh * N) else a * rh ^ N.toNat / (bl * N)

lemma term_ge {a N : ℤ} (h0 : a = 0 ∨ 0 < N) {β : ℝ} {rl rh bl bh : ℚ} (hbl0 : 0 < bl)
    (hbl : (bl : ℝ) ≤ β) (hbh : β ≤ bh) (hrl0 : 0 ≤ rl) (hrl : (rl : ℝ) ≤ rexp (-β))
    (hrh : rexp (-β) ≤ rh) :
    ((Lq' a N rl rh bl bh : ℚ) : ℝ) ≤ (a : ℝ) * (rexp (-(β * N)) / (β * N)) := by
  unfold Lq'
  rcases h0 with h | hN
  · simp [h]
  by_cases ha : a = 0
  · simp [ha]
  have hb0 : (0 : ℝ) < bl := by exact_mod_cast hbl0
  have hβ : 0 < β := lt_of_lt_of_le hb0 hbl
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hpow : rexp (-(β * N)) = rexp (-β) ^ N.toNat := by
    rw [← Real.exp_natCast_mul]
    congr 1
    have : ((N.toNat : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hN.le
    rw [this]; ring
  rw [if_neg ha, hpow]
  have he0 : 0 ≤ rexp (-β) := (Real.exp_pos _).le
  split_ifs with hpos
  · push_cast
    have hapos : (0 : ℝ) < a := by exact_mod_cast hpos
    have h1 : ((rl : ℝ)) ^ N.toNat ≤ rexp (-β) ^ N.toNat :=
      pow_le_pow_left₀ (by exact_mod_cast hrl0) hrl _
    have h2 : β * N ≤ (bh : ℝ) * N := mul_le_mul_of_nonneg_right hbh hNr.le
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hapos.le
    exact div_le_div₀ (by positivity) h1 (by positivity) h2
  · push_cast
    have haneg : (a : ℝ) < 0 := by
      have : a < 0 := lt_of_le_of_ne (not_lt.1 hpos) ha
      exact_mod_cast this
    have h1 : rexp (-β) ^ N.toNat ≤ ((rh : ℝ)) ^ N.toNat := pow_le_pow_left₀ he0 hrh _
    have h2 : (bl : ℝ) * N ≤ β * N := mul_le_mul_of_nonneg_right hbl hNr.le
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonpos_left ?_ haneg.le
    exact div_le_div₀ (pow_nonneg (he0.trans hrh) _) h1 (by positivity) h2

lemma exp_neg_bounds {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    1 - c + c ^ 2 / 2 - c ^ 3 / 6 - 5 * c ^ 4 / 96 ≤ rexp (-c) ∧
      rexp (-c) ≤ 1 - c + c ^ 2 / 2 - c ^ 3 / 6 + 5 * c ^ 4 / 96 := by
  have h := Real.exp_bound (x := -c) (by rw [abs_neg, abs_of_nonneg hc0]; exact hc1)
    (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_neg,
    abs_of_nonneg hc0] at h
  norm_num at h
  rw [abs_le] at h
  constructor <;> nlinarith [h.1, h.2]

lemma exp_neg_nat_le (k : ℕ) : rexp (-(k : ℝ)) ≤ (10 / 27) ^ k := by
  have he := Real.exp_one_gt_d9
  have h1 : rexp (-1) ≤ 10 / 27 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  rw [show -(k : ℝ) = k * (-1) by ring, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h1 k

/-! ### The real part of the kernels as lattice sums -/

lemma hasSum_Gn_re (hn : n ≠ 0) {x : ℝ} (hx : 0 < x) :
    HasSum (fun v ↦ (acon n v : ℝ) * rexp (-((2 * π / cN n) * nR v) * x)) (Gn n x).re := by
  have h := Complex.hasSum_re (hasSum_Gn n hn hx)
  refine h.congr_fun fun v ↦ ?_
  rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_re, nR_eq]
  congr 2; ring

lemma integrableOn_Gn_re (hsq : Squarefree n) (hn : Odd n) :
    IntegrableOn (fun x ↦ (Gn n x).re) (Ioi 0) := by
  have hconv := ((isStrong_fePair hsq hn).hasMellin 1).1
  simp only [MellinConvergent, sub_self, Complex.cpow_zero, one_smul] at hconv
  have := hconv.re; simpa [fePair] using this

lemma hasSum_GE_re {m : ℕ} (hm : m ≠ 0) {x : ℝ} (hx : 0 < x) :
    HasSum (fun v ↦ (acoE m v : ℝ) * rexp (-((2 * π / cE m) * nR v) * x)) (GE m x).re := by
  have h := Complex.hasSum_re (hasSum_GE m hm hx)
  refine h.congr_fun fun v ↦ ?_
  rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_re, nR_eq]
  congr 2; ring

lemma integrableOn_GE_re {m : ℕ} (hsq : Squarefree m) (hm : Odd m) :
    IntegrableOn (fun x ↦ (GE m x).re) (Ioi 0) := by
  have hconv := ((isStrong_fePairE hsq hm).hasMellin 1).1
  simp only [MellinConvergent, sub_self, Complex.cpow_zero, one_smul] at hconv
  have := hconv.re; simpa [fePairE] using this

end BSDTrackA.Family
