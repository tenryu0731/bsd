import BSDTrackA.FamilyNum2

/-!
# Numerical bounds for `∫_{1}^{∞} (log x)^k g(x) dx` (any `k`)

The `k = 2` engine of `FamilyNum2`, for an arbitrary power of the logarithm. This is the
"`≠ 0`" half of the conditional rank-`r` theorem `bsdRank_ECN_of_order`: it reduces
`∫_{1}^{∞} (log x)^r Re G ≠ 0` to a finite computation.

* `log_pow_le`: `(log x)^k ≤ k! x` for `x ≥ 1`;
* `JK_lower`, `JK_upper`: dyadic bounds of `J_k(c) = ∫_{1}^{∞} (log x)^k e^{-cx} dx`;
* `JK_crude`: `J_k(c) ≤ 3 k! e^{-c}/(c - 1)` for `c > 1`;
* `integral_lowerK`: `∫_{1}^{∞} (log x)^k g ≥ Σ_{v ∈ box R} a(v) J_k(βN(v)) - 3 k! T/(K - 1)`.
-/

open Real Set Filter MeasureTheory

namespace BSDTrackA.Family

open CM32

/-- The weight `(log x)^k e^{-cx}`. -/
noncomputable def wtK (k : ℕ) (c x : ℝ) : ℝ := Real.log x ^ k * rexp (-c * x)

/-- `J_k(c) = ∫_{1}^{∞} (log x)^k e^{-cx} dx`. -/
noncomputable def JK (k : ℕ) (c : ℝ) : ℝ := ∫ x in Ioi 1, wtK k c x

variable {k : ℕ}

lemma wtK_nonneg {c x : ℝ} (hx : 1 ≤ x) : 0 ≤ wtK k c x := by
  unfold wtK
  have := Real.log_nonneg hx
  positivity

lemma log_pow_le {x : ℝ} (hx : 1 ≤ x) : Real.log x ^ k ≤ k.factorial * x := by
  have h0 := Real.log_nonneg hx
  have h := Real.pow_div_factorial_le_exp (Real.log x) h0 k
  rw [Real.exp_log (by linarith), div_le_iff₀ (by positivity)] at h
  linarith

lemma wtK_le {c y x : ℝ} (hy : 0 < y) (hx : 1 ≤ x) :
    wtK k c x ≤ k.factorial / y * rexp (-(c - y) * x) := by
  unfold wtK
  have h1 := log_pow_le (k := k) hx
  have h2 := le_exp_div (x := x) hy
  have he := (Real.exp_pos (-c * x)).le
  have hf : (0 : ℝ) ≤ k.factorial := by positivity
  calc Real.log x ^ k * rexp (-c * x) ≤ k.factorial * x * rexp (-c * x) :=
        mul_le_mul_of_nonneg_right h1 he
    _ ≤ k.factorial * (rexp (y * x - 1) / y) * rexp (-c * x) := by gcongr
    _ = k.factorial / y * (rexp (y * x - 1) * rexp (-c * x)) := by ring
    _ ≤ k.factorial / y * rexp (-(c - y) * x) := by
        gcongr
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith)

lemma measurable_wtK (c : ℝ) : Measurable (wtK k c) :=
  (Real.measurable_log.pow_const k).mul (by fun_prop)

lemma integrableOn_wtK {c a : ℝ} (hc : 0 < c) (ha : 1 ≤ a) :
    IntegrableOn (wtK k c) (Ioi a) := by
  have hg : IntegrableOn (fun x ↦ k.factorial / (c / 2) * rexp (-(c - c / 2) * x)) (Ioi a) :=
    (exp_neg_integrableOn_Ioi a (by linarith)).const_mul _
  refine hg.mono' (measurable_wtK c).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx ↦ ?_)
  have hx1 : 1 ≤ x := le_trans ha (le_of_lt hx)
  rw [Real.norm_of_nonneg (wtK_nonneg hx1)]
  exact wtK_le (by linarith) hx1

lemma integral_wtK_Ioi_le {c y a : ℝ} (hy : 0 < y) (hyc : y < c) (ha : 1 ≤ a) :
    ∫ x in Ioi a, wtK k c x ≤ k.factorial / y * (rexp (-(c - y) * a) / (c - y)) := by
  have hc : 0 < c := by linarith
  rw [← integral_exp_neg_Ioi (by linarith : 0 < c - y), ← integral_const_mul]
  refine setIntegral_mono_on (integrableOn_wtK hc ha)
    ((exp_neg_integrableOn_Ioi a (by linarith)).const_mul _) measurableSet_Ioi fun x hx ↦ ?_
  exact wtK_le hy (le_trans ha (le_of_lt hx))

lemma intervalIntegrable_wtK {c a b : ℝ} (hc : 0 < c) (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (wtK k c) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    ((integrableOn_wtK hc ha).mono_set Ioc_subset_Ioi_self)

lemma pieceK_bounds {c a b : ℝ} (hc : 0 < c) (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log a ^ k * ((rexp (-c * a) - rexp (-c * b)) / c) ≤ ∫ x in a..b, wtK k c x ∧
      ∫ x in a..b, wtK k c x ≤ Real.log b ^ k * ((rexp (-c * a) - rexp (-c * b)) / c) := by
  have hint := intervalIntegrable_wtK (k := k) hc ha hab
  have he : IntervalIntegrable (fun x ↦ rexp (-c * x)) volume a b :=
    (by fun_prop : Continuous fun x ↦ rexp (-c * x)).intervalIntegrable a b
  rw [← integral_exp_interval hc.ne']
  constructor
  · rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab (he.const_mul _) hint fun x hx ↦ ?_
    unfold wtK
    have hla := Real.log_nonneg ha
    have hl : Real.log a ≤ Real.log x := Real.log_le_log (by linarith) hx.1
    gcongr
  · rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab hint (he.const_mul _) fun x hx ↦ ?_
    unfold wtK
    have hlx := Real.log_nonneg (le_trans ha hx.1)
    have hl : Real.log x ≤ Real.log b := Real.log_le_log (by linarith [hx.1]) hx.2
    gcongr

lemma JK_split {c : ℝ} (hc : 0 < c) (I : ℕ) :
    JK k c = (∑ i ∈ Finset.range I, ∫ x in (2 : ℝ) ^ i..(2 : ℝ) ^ (i + 1), wtK k c x) +
      ∫ x in Ioi ((2 : ℝ) ^ I), wtK k c x := by
  have h1 : ∀ j < I, IntervalIntegrable (wtK k c) volume ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)) :=
    fun j _ ↦ intervalIntegrable_wtK hc (one_le_pow₀ (by norm_num))
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j))
  have h2 := intervalIntegral.sum_integral_adjacent_intervals (a := fun j ↦ (2 : ℝ) ^ j) h1
  beta_reduce at h2
  rw [h2, pow_zero,
    intervalIntegral.integral_interval_add_Ioi (integrableOn_wtK hc le_rfl)
      (integrableOn_wtK hc (one_le_pow₀ (by norm_num))), JK]

theorem JK_lower {c : ℝ} (hc : 0 < c) (I : ℕ) :
    ∑ i ∈ Finset.range I, ((i : ℝ) * Real.log 2) ^ k *
      ((rexp (-c * 2 ^ i) - rexp (-c * 2 ^ (i + 1))) / c) ≤ JK k c := by
  rw [JK_split hc I]
  have ht : 0 ≤ ∫ x in Ioi ((2 : ℝ) ^ I), wtK k c x :=
    setIntegral_nonneg measurableSet_Ioi fun x hx ↦
      wtK_nonneg (le_trans (one_le_pow₀ (by norm_num)) (le_of_lt hx))
  have hs : ∑ i ∈ Finset.range I, ((i : ℝ) * Real.log 2) ^ k *
      ((rexp (-c * 2 ^ i) - rexp (-c * 2 ^ (i + 1))) / c) ≤
      ∑ i ∈ Finset.range I, ∫ x in (2 : ℝ) ^ i..(2 : ℝ) ^ (i + 1), wtK k c x := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have := (pieceK_bounds (k := k) hc (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ i))).1
    rwa [log_two_pow] at this
  exact le_add_of_le_of_nonneg hs ht

theorem JK_upper {c : ℝ} (hc : 0 < c) (I : ℕ) :
    JK k c ≤ (∑ i ∈ Finset.range I, (((i : ℝ) + 1) * Real.log 2) ^ k *
      ((rexp (-c * 2 ^ i) - rexp (-c * 2 ^ (i + 1))) / c)) +
      4 * k.factorial * rexp (-(c / 2) * 2 ^ I) / c ^ 2 := by
  rw [JK_split hc I]
  have ht := integral_wtK_Ioi_le (k := k) (c := c) (y := c / 2) (a := (2 : ℝ) ^ I)
    (by linarith) (by linarith) (one_le_pow₀ (by norm_num))
  have ht' : k.factorial / (c / 2) * (rexp (-(c - c / 2) * 2 ^ I) / (c - c / 2)) =
      4 * k.factorial * rexp (-(c / 2) * 2 ^ I) / c ^ 2 := by
    rw [show c - c / 2 = c / 2 by ring]; field_simp; ring
  rw [ht'] at ht
  have hs : ∑ i ∈ Finset.range I, ∫ x in (2 : ℝ) ^ i..(2 : ℝ) ^ (i + 1), wtK k c x ≤
      ∑ i ∈ Finset.range I, (((i : ℝ) + 1) * Real.log 2) ^ k *
        ((rexp (-c * 2 ^ i) - rexp (-c * 2 ^ (i + 1))) / c) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have := (pieceK_bounds (k := k) hc (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ i))).2
    rwa [log_two_pow, Nat.cast_succ] at this
  exact add_le_add hs ht

theorem JK_crude {c : ℝ} (hc : 1 < c) :
    JK k c ≤ 3 * k.factorial * rexp (-c) / (c - 1) := by
  have h := integral_wtK_Ioi_le (k := k) (c := c) (y := 1) (a := 1) one_pos hc le_rfl
  refine h.trans ?_
  have he : rexp (-(c - 1) * 1) = rexp 1 * rexp (-c) := by rw [← Real.exp_add]; ring_nf
  rw [he]
  have h3 : rexp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hc1 : 0 < c - 1 := by linarith
  have hq : 0 ≤ k.factorial * (rexp (-c) / (c - 1)) := by positivity
  calc (k.factorial : ℝ) / 1 * (rexp 1 * rexp (-c) / (c - 1))
        = rexp 1 * (k.factorial * (rexp (-c) / (c - 1))) := by ring
    _ ≤ 3 * (k.factorial * (rexp (-c) / (c - 1))) := by gcongr
    _ = 3 * k.factorial * rexp (-c) / (c - 1) := by ring

lemma JK_nonneg (c : ℝ) : 0 ≤ JK k c :=
  setIntegral_nonneg measurableSet_Ioi fun _ hx ↦ wtK_nonneg (le_of_lt hx)

/-! ### Lower bound for `∫_{1}^{∞} (log x)^k g` -/

theorem integral_lowerK {a : ℤ × ℤ → ℝ} {g : ℝ → ℝ} {β T : ℝ} (hβ : 0 < β) (R : ℕ)
    (ha : ∀ v, |a v| ≤ |(v.1 : ℝ)|) (h0 : ∀ v, a v = 0 ∨ 0 < nR v)
    (hg : ∀ x, 1 ≤ x → HasSum (fun v ↦ a v * rexp (-(β * nR v) * x)) (g x))
    (hgi : IntegrableOn (fun x ↦ Real.log x ^ k * g x) (Ioi 1)) (hT : HasSum (tau β R) T)
    (hK : 1 < β * ((R : ℝ) + 1) ^ 2) :
    ∑ v ∈ box R, a v * JK k (β * nR v) -
        3 * k.factorial * T / (β * ((R : ℝ) + 1) ^ 2 - 1) ≤
      ∫ x in Ioi 1, Real.log x ^ k * g x := by
  set K := β * ((R : ℝ) + 1) ^ 2 with hKdef
  have hK0 : 0 < K := by linarith
  have hT0 : 0 ≤ T := hT.nonneg fun v ↦ by unfold tau; split_ifs <;> positivity
  set ℓ : ℝ → ℝ := fun x ↦
    ∑ v ∈ box R, a v * rexp (-(β * nR v) * x) - T * (rexp K * rexp (-K * x)) with hℓ
  have hpt : ∀ x, 1 ≤ x → ℓ x ≤ g x := by
    intro x hx1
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
  have hterm : ∀ v, IntegrableOn (fun x ↦ a v * wtK k (β * nR v) x) (Ioi 1) ∧
      ∫ x in Ioi 1, a v * wtK k (β * nR v) x = a v * JK k (β * nR v) := by
    intro v
    rcases h0 v with h | h
    · simp [h]
    · have hc : 0 < β * nR v := by positivity
      exact ⟨(integrableOn_wtK hc le_rfl).const_mul _, by rw [integral_const_mul, JK]⟩
  have hKi : IntegrableOn (fun x ↦ T * rexp K * wtK k K x) (Ioi 1) :=
    (integrableOn_wtK hK0 le_rfl).const_mul _
  have hfun : (fun x ↦ Real.log x ^ k * ℓ x) =
      fun x ↦ ∑ v ∈ box R, a v * wtK k (β * nR v) x - T * rexp K * wtK k K x := by
    funext x
    simp only [hℓ, wtK, mul_sub, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun v _ ↦ by ring
    · ring
  have hℓi : IntegrableOn (fun x ↦ Real.log x ^ k * ℓ x) (Ioi 1) := by
    rw [hfun]
    exact (integrable_finsetSum _ fun v _ ↦ (hterm v).1).sub hKi
  have hℓv : ∫ x in Ioi 1, Real.log x ^ k * ℓ x =
      ∑ v ∈ box R, a v * JK k (β * nR v) - T * rexp K * JK k K := by
    rw [hfun, integral_sub (integrable_finsetSum _ fun v _ ↦ (hterm v).1) hKi,
      integral_finsetSum _ fun v _ ↦ (hterm v).1, integral_const_mul, ← JK]
    congr 1
    exact Finset.sum_congr rfl fun v _ ↦ (hterm v).2
  have hJK : T * rexp K * JK k K ≤ 3 * k.factorial * T / (K - 1) := by
    have h := JK_crude (k := k) hK
    have h2 : T * rexp K * (3 * k.factorial * rexp (-K) / (K - 1)) =
        3 * k.factorial * T / (K - 1) := by
      rw [mul_div_assoc', show T * rexp K * (3 * k.factorial * rexp (-K)) =
        3 * k.factorial * T * (rexp K * rexp (-K)) by ring, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, mul_one]
    rw [← h2]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hmono : ∫ x in Ioi 1, Real.log x ^ k * ℓ x ≤ ∫ x in Ioi 1, Real.log x ^ k * g x :=
    setIntegral_mono_on hℓi hgi measurableSet_Ioi fun x hx ↦
      mul_le_mul_of_nonneg_left (hpt x (le_of_lt hx)) (pow_nonneg (Real.log_nonneg hx.le) _)
  linarith

end BSDTrackA.Family
