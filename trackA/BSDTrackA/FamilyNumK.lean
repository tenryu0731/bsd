import BSDTrackA.FamilyNum2

/-!
# Numerical bounds for `∫_{1}^{∞} (log x)^k g(x) dx` (any `k`)

The `k = 2` engine of `FamilyNum2`, for an arbitrary power of the logarithm. This is the
"`≠ 0`" half of the conditional rank-`r` theorem `bsdRank_ECN_of_order`: it reduces
`∫_{1}^{∞} (log x)^r Re G ≠ 0` to a finite computation.

* `log_pow_le`: `(log x)^k ≤ k! x` for `x ≥ 1`;
* `JK_lower`, `JK_upper`: dyadic bounds of `J_k(c) = ∫_{1}^{∞} (log x)^k e^{-cx} dx`;
* `JK_crude`: `J_k(c) ≤ 3 k! e^{-c}/(c - 1)` for `c > 1`;
* `integral_lowerK`: `∫_{1}^{∞} (log x)^k g ≥ Σ_{v ∈ box R} a(v) J_k(βN(v)) - 3 k! T/(K - 1)`;
* `termK_le`: a rational lower bound for `a · J_k(βN)` (with `exp_two_pow_bounds`), so that
  positivity of the integral becomes a finite rational computation.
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

/-! ### Rational bounds (any `k`) -/

/-- Rational lower bound for `J_k(βN)`. -/
def JLqK (k : ℕ) (bh l2 : ℚ) (I : ℕ) (qlo qhi : ℕ → ℚ) (N : ℕ) : ℚ :=
  ∑ i ∈ Finset.range I, ((i : ℚ) * l2) ^ k * (max 0 (qlo i ^ N - qhi (i + 1) ^ N) / (bh * N))

/-- Rational upper bound for `J_k(βN)`. -/
def JUqK (k : ℕ) (bl h2 : ℚ) (I : ℕ) (qlo qhi : ℕ → ℚ) (N : ℕ) : ℚ :=
  (∑ i ∈ Finset.range I, (((i : ℚ) + 1) * h2) ^ k * ((qhi i ^ N - qlo (i + 1) ^ N) / (bl * N))) +
    4 * k.factorial * qhi (I - 1) ^ N / (bl * N) ^ 2

/-- Crude rational upper bound for `J_k(βN)` when `βN > 1`. -/
def JCqK (k : ℕ) (bl : ℚ) (qhi : ℕ → ℚ) (N : ℕ) : ℚ := 3 * k.factorial * qhi 0 ^ N / (bl * N - 1)

/-- Rational lower bound for `a · J_k(βN)`. -/
def termK (k : ℕ) (bl bh l2 h2 : ℚ) (I Ncut : ℕ) (qlo qhi : ℕ → ℚ) (a N : ℤ) : ℚ :=
  if a = 0 then 0 else
    if N.toNat ≤ Ncut then
      (if 0 < a then a * JLqK k bh l2 I qlo qhi N.toNat else a * JUqK k bl h2 I qlo qhi N.toNat)
    else (if 0 < a then 0 else a * JCqK k bl qhi N.toNat)

section BoundsK

variable {β : ℝ} {bl bh l2 h2 : ℚ} {I : ℕ} {qlo qhi : ℕ → ℚ}

lemma JLqK_le (hβ : 0 < β) (hbh : β ≤ bh) (hl2 : 0 ≤ l2) (hl2' : (l2 : ℝ) ≤ Real.log 2)
    (hq : ∀ i ≤ I, 0 ≤ qlo i ∧ (qlo i : ℝ) ≤ rexp (-(β * 2 ^ i)) ∧
      rexp (-(β * 2 ^ i)) ≤ qhi i) {N : ℕ} (hN : 1 ≤ N) :
    (JLqK k bh l2 I qlo qhi N : ℝ) ≤ JK k (β * N) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hc : 0 < β * N := by positivity
  refine le_trans ?_ (JK_lower hc I)
  unfold JLqK
  push_cast
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi' : i < I := Finset.mem_range.1 hi
  obtain ⟨hl0, hl, -⟩ := hq i hi'.le
  obtain ⟨-, -, hh⟩ := hq (i + 1) hi'
  set D := rexp (-(β * N) * 2 ^ i) - rexp (-(β * N) * 2 ^ (i + 1))
  have hD0 : 0 ≤ D := by
    have : rexp (-(β * N) * 2 ^ (i + 1)) ≤ rexp (-(β * N) * 2 ^ i) := by
      apply Real.exp_le_exp.2
      have : (2 : ℝ) ^ i ≤ 2 ^ (i + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ i)
      nlinarith
    simp only [D]; linarith
  have hD : (qlo i : ℝ) ^ N - (qhi (i + 1) : ℝ) ^ N ≤ D := by
    simp only [D, exp_mul_two_pow]
    have h1 := pow_le_pow_left₀ (by exact_mod_cast hl0) hl N
    have h2 := pow_le_pow_left₀ (Real.exp_pos _).le hh N
    linarith
  have hA : ((i : ℝ) * l2) ^ k ≤ ((i : ℝ) * Real.log 2) ^ k := by
    have : (0 : ℝ) ≤ (i : ℝ) * l2 := by positivity
    exact pow_le_pow_left₀ this (mul_le_mul_of_nonneg_left hl2' (Nat.cast_nonneg i)) k
  have hB : max 0 ((qlo i : ℝ) ^ N - (qhi (i + 1) : ℝ) ^ N) / ((bh : ℝ) * N) ≤ D / (β * N) :=
    div_le_div₀ hD0 (max_le hD0 hD) hc (mul_le_mul_of_nonneg_right hbh (by positivity))
  have hbh0 : (0 : ℝ) < bh := lt_of_lt_of_le hβ hbh
  exact mul_le_mul hA hB (div_nonneg (le_max_left _ _) (by positivity)) (by positivity)

lemma JK_le_JUqK (hbl0 : 0 < bl) (hbl : (bl : ℝ) ≤ β) (hh2 : Real.log 2 ≤ h2) (hI : 1 ≤ I)
    (hq : ∀ i ≤ I, 0 ≤ qlo i ∧ (qlo i : ℝ) ≤ rexp (-(β * 2 ^ i)) ∧
      rexp (-(β * 2 ^ i)) ≤ qhi i) {N : ℕ} (hN : 1 ≤ N) :
    JK k (β * N) ≤ (JUqK k bl h2 I qlo qhi N : ℝ) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hbl0' : (0 : ℝ) < bl := by exact_mod_cast hbl0
  have hβ : 0 < β := lt_of_lt_of_le hbl0' hbl
  have hc : 0 < β * N := by positivity
  have hcl : (bl : ℝ) * N ≤ β * N := mul_le_mul_of_nonneg_right hbl (by positivity)
  have hblN : (0 : ℝ) < bl * N := by positivity
  refine le_trans (JK_upper hc I) ?_
  unfold JUqK
  push_cast
  refine add_le_add (Finset.sum_le_sum fun i hi ↦ ?_) ?_
  · have hi' : i < I := Finset.mem_range.1 hi
    obtain ⟨-, -, hh⟩ := hq i hi'.le
    obtain ⟨hl0, hl, -⟩ := hq (i + 1) hi'
    set D := rexp (-(β * N) * 2 ^ i) - rexp (-(β * N) * 2 ^ (i + 1))
    have hD0 : 0 ≤ D := by
      have : rexp (-(β * N) * 2 ^ (i + 1)) ≤ rexp (-(β * N) * 2 ^ i) := by
        apply Real.exp_le_exp.2
        have : (2 : ℝ) ^ i ≤ 2 ^ (i + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ i)
        nlinarith
      simp only [D]; linarith
    have hD : D ≤ (qhi i : ℝ) ^ N - (qlo (i + 1) : ℝ) ^ N := by
      simp only [D, exp_mul_two_pow]
      have h1 := pow_le_pow_left₀ (Real.exp_pos _).le hh N
      have h2 := pow_le_pow_left₀ (by exact_mod_cast hl0) hl N
      linarith
    have hA : (((i : ℝ) + 1) * Real.log 2) ^ k ≤ (((i : ℝ) + 1) * h2) ^ k := by
      have : (0 : ℝ) ≤ ((i : ℝ) + 1) * Real.log 2 := by positivity
      exact pow_le_pow_left₀ this (mul_le_mul_of_nonneg_left hh2 (by positivity)) k
    have hB : D / (β * N) ≤ ((qhi i : ℝ) ^ N - (qlo (i + 1) : ℝ) ^ N) / ((bl : ℝ) * N) :=
      div_le_div₀ (hD0.trans hD) hD hblN hcl
    have hh20 : (0 : ℝ) ≤ h2 := le_trans (Real.log_pos one_lt_two).le hh2
    exact mul_le_mul hA hB (by positivity) (pow_nonneg (by positivity) k)
  · obtain ⟨J, rfl⟩ : ∃ J, I = J + 1 := ⟨I - 1, by omega⟩
    obtain ⟨-, -, hh⟩ := hq J (by omega)
    have he : rexp (-(β * N / 2) * 2 ^ (J + 1)) = rexp (-(β * 2 ^ J)) ^ N := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [he, show J + 1 - 1 = J by omega]
    have h1 := pow_le_pow_left₀ (Real.exp_pos _).le hh N
    have h2 : ((bl : ℝ) * N) ^ 2 ≤ (β * N) ^ 2 := pow_le_pow_left₀ hblN.le hcl 2
    have h3 : 0 ≤ rexp (-(β * 2 ^ J)) ^ N := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hq0 : (0 : ℝ) ≤ qhi J := le_trans (Real.exp_pos _).le hh
    calc 4 * k.factorial * rexp (-(β * 2 ^ J)) ^ N * ((bl : ℝ) * N) ^ 2
        ≤ 4 * k.factorial * (qhi J : ℝ) ^ N * (β * N) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (by positivity)
            (mul_nonneg (by positivity) (pow_nonneg hq0 N))
      _ = _ := by ring

lemma JK_le_JCqK (hbl0 : 0 < bl) (hbl : (bl : ℝ) ≤ β)
    (hq0 : rexp (-(β * 2 ^ 0)) ≤ qhi 0) {N : ℕ} (hN : 1 < (bl : ℝ) * N) :
    JK k (β * N) ≤ (JCqK k bl qhi N : ℝ) := by
  have hcl : (bl : ℝ) * N ≤ β * N := mul_le_mul_of_nonneg_right hbl (by positivity)
  refine le_trans (JK_crude (by linarith)) ?_
  unfold JCqK
  push_cast
  have he : rexp (-(β * N)) = rexp (-(β * 2 ^ 0)) ^ N := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  rw [he]
  have h1 := pow_le_pow_left₀ (Real.exp_pos _).le hq0 N
  have h3 : 0 ≤ rexp (-(β * 2 ^ 0)) ^ N := by positivity
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  calc 3 * k.factorial * rexp (-(β * 2 ^ 0)) ^ N * ((bl : ℝ) * N - 1)
      ≤ 3 * k.factorial * (qhi 0 : ℝ) ^ N * (β * N - 1) := by
        have hq00 : (0 : ℝ) ≤ qhi 0 := le_trans (Real.exp_pos _).le hq0
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) (by linarith)
          (by linarith) (by positivity)
    _ = _ := by ring

theorem termK_le {Ncut : ℕ} (hbl0 : 0 < bl) (hbl : (bl : ℝ) ≤ β) (hbh : β ≤ bh) (hl2 : 0 ≤ l2)
    (hl2' : (l2 : ℝ) ≤ Real.log 2) (hh2 : Real.log 2 ≤ h2) (hI : 1 ≤ I)
    (hcut : 1 < (bl : ℝ) * (Ncut + 1))
    (hq : ∀ i ≤ I, 0 ≤ qlo i ∧ (qlo i : ℝ) ≤ rexp (-(β * 2 ^ i)) ∧
      rexp (-(β * 2 ^ i)) ≤ qhi i) {a N : ℤ} (h0 : a = 0 ∨ 0 < N) :
    (termK k bl bh l2 h2 I Ncut qlo qhi a N : ℝ) ≤ a * JK k (β * N) := by
  have hbl0' : (0 : ℝ) < bl := by exact_mod_cast hbl0
  have hβ : 0 < β := lt_of_lt_of_le hbl0' hbl
  unfold termK
  rcases h0 with ha | hN
  · simp [ha]
  by_cases ha : a = 0
  · simp [ha]
  rw [if_neg ha]
  have hNn : (N.toNat : ℝ) = (N : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hN.le
  have hN1 : 1 ≤ N.toNat := by omega
  rw [← hNn]
  split_ifs with hc hpos hpos
  · push_cast
    exact mul_le_mul_of_nonneg_left (JLqK_le hβ hbh hl2 hl2' hq hN1) (by exact_mod_cast hpos.le)
  · push_cast
    have : (a : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 hpos
    exact mul_le_mul_of_nonpos_left (JK_le_JUqK hbl0 hbl hh2 hI hq hN1) this
  · push_cast
    exact mul_nonneg (by exact_mod_cast hpos.le) (JK_nonneg _)
  · push_cast
    have : (a : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 hpos
    have hNc : (Ncut : ℝ) + 1 ≤ N.toNat := by exact_mod_cast (by omega : Ncut + 1 ≤ N.toNat)
    have h1 : 1 < (bl : ℝ) * N.toNat :=
      lt_of_lt_of_le hcut (mul_le_mul_of_nonneg_left hNc hbl0'.le)
    exact mul_le_mul_of_nonpos_left (JK_le_JCqK hbl0 hbl (hq 0 (by omega)).2.2 h1) this

end BoundsK

end BSDTrackA.Family
