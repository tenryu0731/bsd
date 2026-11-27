import BSDTrackA.BSDFamily
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Non-vanishing of `L(E_n, 1)` from positivity of the theta kernel

* `Ln_one_ne_zero_of_re_pos`: if the root number is `+1` and `Re Gn n x > 0` for `x ≥ 1`, then
  `Ln n 1 ≠ 0` (the functional equation gives positivity on `(0, 1)`, and `Λ(1) = ∫₀^∞ Gn`).
* `Kn_re_lower`: `Re Kn n t ≥ 2q - A(1 + 2B)` with `q = e^{-πt}`, for every odd squarefree `n`,
  by the symmetrisation `x₁ ↦ -x₁` (which turns `|aco|` into `|x₁| [x₁ odd, x₂ even] / 2`) and a
  product of two one-dimensional theta sums.
* For `n = 3` (`y² = x³ - 9x`) this is positive, so `L(E_3, 1) ≠ 0`.
-/

open Real Set Filter MeasureTheory

namespace BSDTrackA.Family

open CM32

variable {n : ℕ}

/-! ### Positivity of the kernel gives `L(1) ≠ 0` -/

theorem Ln_one_ne_zero_of_re_pos (hsq : Squarefree n) (hn : Odd n) (hε : εn n = 1)
    (hpos : ∀ x : ℝ, 1 ≤ x → 0 < (Gn n x).re) : Ln n hsq hn 1 ≠ 0 := by
  have hall : ∀ x : ℝ, 0 < x → 0 < (Gn n x).re := by
    intro x hx
    rcases le_or_gt 1 x with h | h
    · exact hpos x h
    · have hy : 1 ≤ 1 / x := by rw [le_div_iff₀ hx]; linarith
      have hfe := Gn_functional_equation hsq hn (show 0 < 1 / x by positivity)
      rw [one_div_one_div, hε, one_mul] at hfe
      rw [hfe]
      have : ((1 / x : ℝ) : ℂ) ^ 2 = (((1 / x) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.re_ofReal_mul]
      exact mul_pos (by positivity) (hpos _ hy)
  have hM := (isStrong_fePair hsq hn).hasMellin 1
  have hconv := hM.1
  have hval := hM.2
  simp only [MellinConvergent, mellin, sub_self, Complex.cpow_zero, one_smul] at hconv hval
  have hint : IntegrableOn (fun x ↦ (Gn n x).re) (Ioi 0) := by
    have := hconv.re; simpa [fePair] using this
  have hI : 0 < ∫ x in Ioi 0, (Gn n x).re := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
    · have : Function.support (fun x ↦ (Gn n x).re) ∩ Ioi 0 = Ioi 0 := by
        ext x; simp only [mem_inter_iff, Function.mem_support, mem_Ioi]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hall x h).ne', h⟩⟩
      rw [this, Real.volume_Ioi]; exact ENNReal.zero_lt_top
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact (hall x hx).le
  have hΛ : (Λn n hsq hn 1).re = ∫ x in Ioi 0, (Gn n x).re := by
    rw [Λn, ← hval]
    have := integral_re (𝕜 := ℂ) hconv
    simpa [fePair] using this.symm
  have hΛ0 : Λn n hsq hn 1 ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hΛ; linarith
  have hc := cN_pos (show n ≠ 0 by rintro rfl; simp at hn)
  simp only [Ln, Complex.cpow_one, Complex.Gamma_one, inv_one, mul_one]
  exact mul_ne_zero (by exact_mod_cast (by positivity : (2 * π / cN n : ℝ) ≠ 0)) hΛ0

/-! ### One-dimensional theta sums -/

/-- `|k| e^{-πk²t}` on odd `k`. -/
noncomputable def uo (t : ℝ) (k : ℤ) : ℝ :=
  if k % 2 = 1 then |(k : ℝ)| * rexp (-π * (k : ℝ) ^ 2 * t) else 0

/-- `e^{-πj²t}` on even `j`. -/
noncomputable def ve (t : ℝ) (j : ℤ) : ℝ := if j % 2 = 0 then rexp (-π * (j : ℝ) ^ 2 * t) else 0

lemma uo_nonneg (t : ℝ) (k : ℤ) : 0 ≤ uo t k := by unfold uo; split_ifs <;> positivity
lemma ve_nonneg (t : ℝ) (j : ℤ) : 0 ≤ ve t j := by unfold ve; split_ifs <;> positivity

noncomputable def ao (t : ℝ) (m : ℕ) : ℝ := (2 * m + 1 : ℝ) * rexp (-π * (2 * m + 1 : ℝ) ^ 2 * t)

lemma ao_le {t : ℝ} (ht : 0 < t) (m : ℕ) :
    ao t m ≤ rexp (-π * t) * ((2 * m + 1 : ℝ) * (rexp (-π * t) ^ 8) ^ m) := by
  unfold ao
  rw [show rexp (-π * t) * ((2 * m + 1 : ℝ) * (rexp (-π * t) ^ 8) ^ m) =
    (2 * m + 1 : ℝ) * (rexp (-π * t) * (rexp (-π * t) ^ 8) ^ m) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← pow_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
  apply Real.exp_le_exp.2
  push_cast
  have hm : 0 ≤ (m : ℝ) ^ 2 - m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · nlinarith [(Nat.one_le_cast (α := ℝ)).2 h]
  have : 0 ≤ π * t * ((m : ℝ) ^ 2 - m) := mul_nonneg (by positivity) hm
  nlinarith

lemma hasSum_ao_major {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ ↦ rexp (-π * t) * ((2 * m + 1 : ℝ) * (rexp (-π * t) ^ 8) ^ m))
      (rexp (-π * t) * (2 * ((rexp (-π * t) ^ 8) / (1 - rexp (-π * t) ^ 8) ^ 2) +
        (1 - rexp (-π * t) ^ 8)⁻¹)) := by
  set w := rexp (-π * t) ^ 8
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w < 1 := by
    have : rexp (-π * t) < 1 := Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
    exact pow_lt_one₀ (by positivity) this (by norm_num)
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := w)
    (by rw [Real.norm_eq_abs, abs_of_nonneg hw0]; exact hw1)
  have h2 := hasSum_geometric_of_lt_one hw0 hw1
  have := ((h1.mul_left 2).add h2).mul_left (rexp (-π * t))
  convert this using 1
  funext m; ring

lemma summable_ao {t : ℝ} (ht : 0 < t) : Summable (ao t) :=
  Summable.of_nonneg_of_le (fun m ↦ by unfold ao; positivity) (ao_le ht)
    (hasSum_ao_major ht).summable

lemma tsum_ao_le {t : ℝ} (ht : 0 < t) :
    ∑' m, ao t m ≤ rexp (-π * t) * (2 * ((rexp (-π * t) ^ 8) / (1 - rexp (-π * t) ^ 8) ^ 2) +
        (1 - rexp (-π * t) ^ 8)⁻¹) :=
  hasSum_le (ao_le ht) (summable_ao ht).hasSum (hasSum_ao_major ht)

lemma hasSum_uo {t : ℝ} (ht : 0 < t) : HasSum (uo t) (2 * ∑' m, ao t m) := by
  set g : ℤ → ℤ := fun m ↦ 2 * m + 1
  have hg : Function.Injective g := fun a b h ↦ by simp only [g] at h; omega
  have hsupp : ∀ k ∉ Set.range g, uo t k = 0 := by
    intro k hk
    unfold uo
    rw [if_neg]
    intro h1; exact hk ⟨k / 2, by simp only [g]; omega⟩
  rw [← hg.hasSum_iff hsupp, two_mul]
  have hA := (summable_ao ht).hasSum
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · refine hA.congr_fun fun m ↦ ?_
    simp only [Function.comp, g, uo, ao]
    rw [if_pos (by omega)]
    push_cast
    rw [abs_of_nonneg (by positivity)]
  · refine hA.congr_fun fun m ↦ ?_
    simp only [Function.comp, g, uo, ao]
    rw [if_pos (by omega)]
    push_cast
    rw [show 2 * -((m : ℝ) + 1) + 1 = -(2 * m + 1) by ring, abs_neg, abs_of_nonneg (by positivity),
      neg_sq]

noncomputable def be (t : ℝ) (m : ℕ) : ℝ := rexp (-π * (2 * (m : ℝ)) ^ 2 * t)

lemma be_succ_le {t : ℝ} (ht : 0 < t) (m : ℕ) :
    be t (m + 1) ≤ rexp (-π * t) ^ 4 * (rexp (-π * t) ^ 12) ^ m := by
  unfold be
  rw [← pow_mul, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
  apply Real.exp_le_exp.2
  push_cast
  have : 0 ≤ π * t * (4 * (m : ℝ) ^ 2 - 4 * m) := by
    have : 0 ≤ (m : ℝ) ^ 2 - m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · simp [h]
      · nlinarith [(Nat.one_le_cast (α := ℝ)).2 h]
    exact mul_nonneg (by positivity) (by linarith)
  nlinarith

lemma hasSum_be_major {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ ↦ rexp (-π * t) ^ 4 * (rexp (-π * t) ^ 12) ^ m)
      (rexp (-π * t) ^ 4 * (1 - rexp (-π * t) ^ 12)⁻¹) := by
  have hq : rexp (-π * t) < 1 := Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  exact (hasSum_geometric_of_lt_one (by positivity) (pow_lt_one₀ (by positivity) hq
    (by norm_num))).mul_left _

lemma summable_be_succ {t : ℝ} (ht : 0 < t) : Summable (fun m ↦ be t (m + 1)) :=
  Summable.of_nonneg_of_le (fun m ↦ by unfold be; positivity) (be_succ_le ht)
    (hasSum_be_major ht).summable

lemma hasSum_ve {t : ℝ} (ht : 0 < t) :
    HasSum (ve t) (1 + 2 * ∑' m, be t (m + 1)) := by
  set g : ℤ → ℤ := fun m ↦ 2 * m
  have hg : Function.Injective g := fun a b h ↦ by simp only [g] at h; omega
  have hsupp : ∀ k ∉ Set.range g, ve t k = 0 := by
    intro k hk
    unfold ve
    rw [if_neg]
    intro h1; exact hk ⟨k / 2, by simp only [g]; omega⟩
  rw [← hg.hasSum_iff hsupp, show 1 + 2 * ∑' m, be t (m + 1) =
    (1 + ∑' m, be t (m + 1)) + ∑' m, be t (m + 1) by ring]
  have hB := (summable_be_succ ht).hasSum
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · have h0 : HasSum (be t) (1 + ∑' m, be t (m + 1)) := by
      rw [← hasSum_nat_add_iff' 1]
      convert hB using 1
      simp [be]
    refine h0.congr_fun fun m ↦ ?_
    simp only [Function.comp, g, ve, be]
    rw [if_pos (by omega)]
    push_cast; ring_nf
  · refine hB.congr_fun fun m ↦ ?_
    simp only [Function.comp, g, ve, be]
    rw [if_pos (by omega)]
    push_cast; ring_nf

/-! ### The symmetrised majorant of `|aco|` -/

lemma abs_aco_add (x : ℤ × ℤ) :
    |aco x| + |aco (-x.1, x.2)| = if x.1 % 2 = 1 ∧ x.2 % 2 = 0 then |x.1| else 0 := by
  obtain ⟨a, b⟩ := x
  simp only [aco]
  split_ifs <;> simp_all [abs_neg] <;> omega

/-- `|aco x| e^{-πN(x)t}`. -/
noncomputable def wa (t : ℝ) (x : ℤ × ℤ) : ℝ :=
  |(aco x : ℝ)| * rexp (-π * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) * t)

lemma summable_wa {t : ℝ} (ht : 0 < t) : Summable (wa t) := by
  refine Summable.of_nonneg_of_le (fun x ↦ by unfold wa; positivity) (fun x ↦ ?_)
    (summable_abs_gw (t := t / 2) (by positivity))
  unfold wa gw
  refine mul_le_mul (abs_aco_le x) (le_of_eq ?_) (by positivity) (abs_nonneg _)
  congr 1; ring

lemma wa_add (t : ℝ) (x : ℤ × ℤ) : wa t x + wa t (ρ1 x) = uo t x.1 * ve t x.2 := by
  have h := congrArg (fun z : ℤ ↦ (z : ℝ)) (abs_aco_add x)
  simp only [Int.cast_add, Int.cast_abs] at h
  simp only [wa, ρ1_apply, Int.cast_neg, neg_sq, uo, ve]
  rw [← add_mul, h]
  have he : rexp (-π * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) * t) =
      rexp (-π * (x.1 : ℝ) ^ 2 * t) * rexp (-π * (x.2 : ℝ) ^ 2 * t) := by
    rw [← Real.exp_add]; ring_nf
  rw [he]
  by_cases h1 : x.1 % 2 = 1 <;> by_cases h2 : x.2 % 2 = 0 <;> simp [h1, h2] <;> ring

lemma hasSum_wa {t : ℝ} (ht : 0 < t) :
    HasSum (wa t) ((2 * ∑' m, ao t m) * (1 + 2 * ∑' m, be t (m + 1)) / 2) := by
  have hU := hasSum_uo ht
  have hV := hasSum_ve ht
  have hP := hU.mul hV (hU.summable.mul_of_nonneg hV.summable (uo_nonneg t) (ve_nonneg t))
  have hW := (summable_wa ht).hasSum
  have h2 := hW.add ((ρ1.hasSum_iff).2 hW)
  have : HasSum (fun x : ℤ × ℤ ↦ uo t x.1 * ve t x.2) (∑' x, wa t x + ∑' x, wa t x) :=
    h2.congr_fun fun x ↦ (wa_add t x).symm
  have e := hP.unique this
  rw [show (2 * ∑' m, ao t m) * (1 + 2 * ∑' m, be t (m + 1)) / 2 = ∑' x, wa t x by
    rw [e]; ring]
  exact hW

/-! ### Lower bound for the kernel -/

lemma acon_abs_le (n : ℕ) (x : ℤ × ℤ) : |(acon n x : ℝ)| ≤ |(aco x : ℝ)| := by
  unfold acon; push_cast; rw [abs_mul]
  have h : |((jacobiSym (nrm x) n : ℤ) : ℝ)| ≤ 1 := by
    rcases jacobiSym.trichotomy (nrm x) n with h | h | h <;> rw [h] <;> simp
  calc |(aco x : ℝ)| * |((jacobiSym (nrm x) n : ℤ) : ℝ)| ≤ |(aco x : ℝ)| * 1 :=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := mul_one _

theorem Kn_re_lower (n : ℕ) (hn1 : acon n (1, 0) = 1) {t : ℝ} (ht : 0 < t) :
    2 * rexp (-π * t) - (2 * ∑' m, ao t m) * (1 + 2 * ∑' m, be t (m + 1)) / 2 ≤
      (Kn n t).re := by
  have hK := Complex.hasSum_re (hasSum_Kn n ht)
  have hR := (hasSum_ite_eq ((1 : ℤ), (0 : ℤ)) (2 * rexp (-π * t))).sub (hasSum_wa ht)
  refine hasSum_le (fun x ↦ ?_) hR hK
  have hk : (kw n t x).re = (acon n x : ℝ) * rexp (-π * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) * t) := by
    rw [kw_eq, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    congr 2; simp [nrm]
  rw [hk]
  simp only [Pi.sub_apply, wa]
  by_cases hx : x = (1, 0)
  · subst hx
    simp only [if_pos rfl, hn1]
    norm_num [aco] <;> linarith
  · rw [if_neg hx, zero_sub]
    have h1 := acon_abs_le n x
    have h2 := neg_abs_le (acon n x : ℝ)
    have hE := (Real.exp_pos (-π * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) * t)).le
    nlinarith

/-- **Numerical positivity**: for `q = e^{-πt} ≤ 7/10` the lower bound is positive. -/
theorem lower_pos {t : ℝ} (ht : 0 < t) (hq : rexp (-π * t) ≤ 7 / 10) :
    0 < 2 * rexp (-π * t) - (2 * ∑' m, ao t m) * (1 + 2 * ∑' m, be t (m + 1)) / 2 := by
  set q := rexp (-π * t) with hqdef
  have hq0 : 0 < q := Real.exp_pos _
  have hA := tsum_ao_le ht
  have hB := hasSum_le (be_succ_le ht) (summable_be_succ ht).hasSum (hasSum_be_major ht)
  rw [← hqdef] at hA hB
  set A := ∑' m, ao t m
  set B := ∑' m, be t (m + 1)
  have hA0 : 0 ≤ A := tsum_nonneg fun m ↦ by unfold ao; positivity
  have hB0 : 0 ≤ B := tsum_nonneg fun m ↦ by unfold be; positivity
  have hw : q ^ 8 ≤ 6 / 100 := by
    calc q ^ 8 ≤ (7 / 10) ^ 8 := pow_le_pow_left₀ hq0.le hq 8
      _ ≤ 6 / 100 := by norm_num
  have hw0 : 0 ≤ q ^ 8 := by positivity
  have hα : 2 * (q ^ 8 / (1 - q ^ 8) ^ 2) + (1 - q ^ 8)⁻¹ ≤ 12 / 10 := by
    have h1 : 94 / 100 ≤ 1 - q ^ 8 := by linarith
    have e1 : q ^ 8 / (1 - q ^ 8) ^ 2 ≤ (6 / 100) / (94 / 100) ^ 2 :=
      div_le_div₀ (by norm_num) hw (by positivity) (pow_le_pow_left₀ (by norm_num) h1 2)
    have e2 : (1 - q ^ 8)⁻¹ ≤ (94 / 100)⁻¹ := inv_anti₀ (by norm_num) h1
    norm_num at e1 e2 ⊢
    linarith
  have h4 : q ^ 4 ≤ 1 / 4 := by
    calc q ^ 4 ≤ (7 / 10) ^ 4 := pow_le_pow_left₀ hq0.le hq 4
      _ ≤ 1 / 4 := by norm_num
  have h12 : q ^ 12 ≤ 2 / 100 := by
    calc q ^ 12 ≤ (7 / 10) ^ 12 := pow_le_pow_left₀ hq0.le hq 12
      _ ≤ 2 / 100 := by norm_num
  have hβ : q ^ 4 * (1 - q ^ 12)⁻¹ ≤ 26 / 100 := by
    have h1 : 98 / 100 ≤ 1 - q ^ 12 := by linarith
    have e2 : (1 - q ^ 12)⁻¹ ≤ (98 / 100)⁻¹ := inv_anti₀ (by norm_num) h1
    have : 0 ≤ (1 - q ^ 12)⁻¹ := by positivity
    calc q ^ 4 * (1 - q ^ 12)⁻¹ ≤ (1 / 4) * (98 / 100)⁻¹ :=
          mul_le_mul h4 e2 this (by norm_num)
      _ ≤ 26 / 100 := by norm_num
  have hA' : A ≤ q * (12 / 10) := hA.trans (mul_le_mul_of_nonneg_left hα hq0.le)
  have hB' : B ≤ 26 / 100 := hB.trans hβ
  have : A * (1 + 2 * B) ≤ q * (12 / 10) * (1 + 2 * (26 / 100)) :=
    mul_le_mul hA' (by linarith) (by linarith) (by positivity)
  nlinarith

/-! ### `n = 3`: `y² = x³ - 9x` -/

lemma acon_three : acon 3 (1, 0) = 1 := by
  simp [acon, aco, nrm, jacobiSym.one_left]

lemma εn_three : εn 3 = 1 := by
  rw [εn, jacobiSym.at_two (by decide)]
  have h1 : ZMod.χ₄ ((3 : ℕ) : ZMod 4) = -1 := by decide
  have h2 : ZMod.χ₈ ((3 : ℕ) : ZMod 8) = -1 := by decide
  rw [h1, h2]; norm_num

lemma exp_bound_three {x : ℝ} (hx : 1 ≤ x) : rexp (-π * (2 * x / cN 3)) ≤ 7 / 10 := by
  have hc : cN 3 = √32 * 3 := by simp [cN]
  have hs : √32 < 566 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs0 : 0 < √32 := by positivity
  have hπ := Real.pi_gt_d2
  have hy : 369 / 1000 ≤ π * (2 * x / cN 3) := by
    rw [hc]
    rw [show π * (2 * x / (√32 * 3)) = 2 * π * x / (3 * √32) by ring, le_div_iff₀ (by positivity)]
    nlinarith
  have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ π * (2 * x / cN 3) by linarith)
  rw [neg_mul, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  nlinarith

theorem Ln_three_one_ne_zero (hsq : Squarefree 3) (hn : Odd 3) : Ln 3 hsq hn 1 ≠ 0 := by
  refine Ln_one_ne_zero_of_re_pos hsq hn εn_three fun x hx ↦ ?_
  have hc := cN_pos (show (3 : ℕ) ≠ 0 by norm_num)
  have ht : 0 < 2 * x / cN 3 := by positivity
  exact (lower_pos ht (exp_bound_three hx)).trans_le (Kn_re_lower 3 acon_three ht)

end BSDTrackA.Family

namespace BSDTrackA

/-- **The rank part of BSD for `y² = x³ - 9x`** (conductor `288`, rank `0`). Unconditional. -/
theorem bsdRank_ECN_three : BSDRank (BsdB.ECN 3) :=
  (bsdRank_ECN_iff Nat.prime_three (by norm_num)).2 (Family.Ln_three_one_ne_zero _ _)

end BSDTrackA
