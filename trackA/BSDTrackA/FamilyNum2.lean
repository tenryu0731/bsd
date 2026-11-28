import BSDTrackA.FamilyDeriv2

/-!
# Numerical certificates for `∫_{1}^{∞} (log x)² g(x) dx > 0`

For `g x = Σ_v a(v) e^{-β N(v) x}` (`|a v| ≤ |v₁|`) we bound
`J(c) = ∫_{1}^{∞} (log x)² e^{-cx} dx` on the dyadic grid `1, 2, 4, …, 2^I`:

* `J_lower`: `J(c) ≥ Σ_{i<I} (i log 2)² (e^{-c 2^i} - e^{-c 2^{i+1}})/c`;
* `J_upper`: `J(c) ≤ Σ_{i<I} ((i+1) log 2)² (e^{-c 2^i} - e^{-c 2^{i+1}})/c + 16 e^{-c 2^{I-1}}/c²`;
* `J_crude`: `J(c) ≤ 12 e^{-c}/(c - 1)` for `c > 1`;
* `integral_lower2`: `∫_{1}^{∞} (log x)² g ≥ Σ_{v ∈ box R} a(v) J(βN(v)) - 12 T/(K - 1)` with
  `K = β (R+1)²` and `T` the tail of `FamilyNum`.

With rational bounds for `β`, `log 2` and `e^{-β 2^i}`, positivity becomes a finite rational
computation (`term2`).
-/

open Real Set Filter MeasureTheory

namespace BSDTrackA.Family

open CM32

/-- The weight `(log x)² e^{-cx}`. -/
noncomputable def wt (c x : ℝ) : ℝ := Real.log x ^ 2 * rexp (-c * x)

/-- `J(c) = ∫_{1}^{∞} (log x)² e^{-cx} dx`. -/
noncomputable def Jc (c : ℝ) : ℝ := ∫ x in Ioi 1, wt c x

lemma wt_nonneg (c x : ℝ) : 0 ≤ wt c x := by unfold wt; positivity

lemma log_sq_le {x : ℝ} (hx : 1 ≤ x) : Real.log x ^ 2 ≤ 4 * x := by
  have h1 := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ x) (by norm_num : (0 : ℝ) < 1 / 2)
  have h0 := Real.log_nonneg hx
  rw [← Real.sqrt_eq_rpow] at h1
  have hs := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ x)
  have h2 : Real.log x ≤ 2 * √x := by linarith
  nlinarith [Real.sqrt_nonneg x]

lemma le_exp_div {x y : ℝ} (hy : 0 < y) : x ≤ rexp (y * x - 1) / y := by
  rw [le_div_iff₀ hy]
  have := Real.add_one_le_exp (y * x - 1)
  linarith

lemma wt_le {c y x : ℝ} (hy : 0 < y) (hx : 1 ≤ x) :
    wt c x ≤ 4 / y * rexp (-(c - y) * x) := by
  unfold wt
  have h1 := log_sq_le hx
  have h2 := le_exp_div (x := x) hy
  have he := (Real.exp_pos (-c * x)).le
  calc Real.log x ^ 2 * rexp (-c * x) ≤ 4 * x * rexp (-c * x) :=
        mul_le_mul_of_nonneg_right h1 he
    _ ≤ 4 * (rexp (y * x - 1) / y) * rexp (-c * x) := by gcongr
    _ = 4 / y * (rexp (y * x - 1) * rexp (-c * x)) := by ring
    _ ≤ 4 / y * rexp (-(c - y) * x) := by
        gcongr
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith)

lemma measurable_wt (c : ℝ) : Measurable (wt c) :=
  (Real.measurable_log.pow_const 2).mul (by fun_prop)

lemma integrableOn_wt {c a : ℝ} (hc : 0 < c) (ha : 1 ≤ a) : IntegrableOn (wt c) (Ioi a) := by
  have hg : IntegrableOn (fun x ↦ 4 / (c / 2) * rexp (-(c - c / 2) * x)) (Ioi a) :=
    (exp_neg_integrableOn_Ioi a (by linarith)).const_mul _
  refine hg.mono' (measurable_wt c).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx ↦ ?_)
  rw [Real.norm_of_nonneg (wt_nonneg c x)]
  exact wt_le (by linarith) (le_trans ha (le_of_lt hx))

lemma integral_exp_neg_Ioi {b : ℝ} (hb : 0 < b) (a : ℝ) :
    ∫ x in Ioi a, rexp (-b * x) = rexp (-b * a) / b := by
  rw [integral_exp_mul_Ioi (by linarith)]
  field_simp

/-- Tail: `∫_{a}^{∞} (log x)² e^{-cx} ≤ 4 e^{-(c-y)a} / (y (c-y))`. -/
lemma integral_wt_Ioi_le {c y a : ℝ} (hy : 0 < y) (hyc : y < c) (ha : 1 ≤ a) :
    ∫ x in Ioi a, wt c x ≤ 4 / y * (rexp (-(c - y) * a) / (c - y)) := by
  have hc : 0 < c := by linarith
  rw [← integral_exp_neg_Ioi (by linarith : 0 < c - y), ← integral_const_mul]
  refine setIntegral_mono_on (integrableOn_wt hc ha)
    ((exp_neg_integrableOn_Ioi a (by linarith)).const_mul _) measurableSet_Ioi fun x hx ↦ ?_
  exact wt_le hy (le_trans ha (le_of_lt hx))

lemma integral_exp_interval {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    ∫ x in a..b, rexp (-c * x) = (rexp (-c * a) - rexp (-c * b)) / c := by
  have h := intervalIntegral.integral_comp_mul_left (a := a) (b := b) (fun x ↦ rexp x)
    (neg_ne_zero.2 hc)
  rw [h, integral_exp, smul_eq_mul]
  field_simp
  ring

lemma intervalIntegrable_wt {c a b : ℝ} (hc : 0 < c) (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (wt c) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    ((integrableOn_wt hc ha).mono_set Ioc_subset_Ioi_self)

lemma piece_bounds {c a b : ℝ} (hc : 0 < c) (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log a ^ 2 * ((rexp (-c * a) - rexp (-c * b)) / c) ≤ ∫ x in a..b, wt c x ∧
      ∫ x in a..b, wt c x ≤ Real.log b ^ 2 * ((rexp (-c * a) - rexp (-c * b)) / c) := by
  have hint := intervalIntegrable_wt hc ha hab
  have he : IntervalIntegrable (fun x ↦ rexp (-c * x)) volume a b :=
    (by fun_prop : Continuous fun x ↦ rexp (-c * x)).intervalIntegrable a b
  rw [← integral_exp_interval hc.ne']
  constructor
  · rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab (he.const_mul _) hint fun x hx ↦ ?_
    unfold wt
    have hla := Real.log_nonneg ha
    have hl : Real.log a ≤ Real.log x := Real.log_le_log (by linarith) hx.1
    gcongr
  · rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab hint (he.const_mul _) fun x hx ↦ ?_
    unfold wt
    have hlx := Real.log_nonneg (le_trans ha hx.1)
    have hl : Real.log x ≤ Real.log b := Real.log_le_log (by linarith [hx.1]) hx.2
    gcongr

/-- Dyadic decomposition of `J(c)`. -/
lemma Jc_split {c : ℝ} (hc : 0 < c) (I : ℕ) :
    Jc c = (∑ i ∈ Finset.range I, ∫ x in (2 : ℝ) ^ i..(2 : ℝ) ^ (i + 1), wt c x) +
      ∫ x in Ioi ((2 : ℝ) ^ I), wt c x := by
  have h1 : ∀ k < I, IntervalIntegrable (wt c) volume ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) :=
    fun k _ ↦ intervalIntegrable_wt hc (one_le_pow₀ (by norm_num))
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
  have h2 := intervalIntegral.sum_integral_adjacent_intervals (a := fun k ↦ (2 : ℝ) ^ k) h1
  beta_reduce at h2
  rw [h2, pow_zero,
    intervalIntegral.integral_interval_add_Ioi (integrableOn_wt hc le_rfl)
      (integrableOn_wt hc (one_le_pow₀ (by norm_num))), Jc]

lemma log_two_pow (i : ℕ) : Real.log ((2 : ℝ) ^ i) = i * Real.log 2 := by
  rw [Real.log_pow]

theorem J_lower {c : ℝ} (hc : 0 < c) (I : ℕ) :
    ∑ i ∈ Finset.range I, ((i : ℝ) * Real.log 2) ^ 2 *
      ((rexp (-c * 2 ^ i) - rexp (-c * 2 ^ (i + 1))) / c) ≤ Jc c := by
  rw [Jc_split hc I]
  have ht : 0 ≤ ∫ x in Ioi ((2 : ℝ) ^ I), wt c x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ ↦ wt_nonneg c x
  have hs : ∑ i ∈ Finset.range I, ((i : ℝ) * Real.log 2) ^ 2 *
      ((rexp (-c * 2 ^ i) - rexp (-c * 2 ^ (i + 1))) / c) ≤
      ∑ i ∈ Finset.range I, ∫ x in (2 : ℝ) ^ i..(2 : ℝ) ^ (i + 1), wt c x := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have := (piece_bounds hc (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ i))).1
    rwa [log_two_pow] at this
  exact le_add_of_le_of_nonneg hs ht

theorem J_upper {c : ℝ} (hc : 0 < c) (I : ℕ) :
    Jc c ≤ (∑ i ∈ Finset.range I, (((i : ℝ) + 1) * Real.log 2) ^ 2 *
      ((rexp (-c * 2 ^ i) - rexp (-c * 2 ^ (i + 1))) / c)) +
      16 * rexp (-(c / 2) * 2 ^ I) / c ^ 2 := by
  rw [Jc_split hc I]
  have ht := integral_wt_Ioi_le (c := c) (y := c / 2) (a := (2 : ℝ) ^ I) (by linarith)
    (by linarith) (one_le_pow₀ (by norm_num))
  have ht' : 4 / (c / 2) * (rexp (-(c - c / 2) * 2 ^ I) / (c - c / 2)) =
      16 * rexp (-(c / 2) * 2 ^ I) / c ^ 2 := by
    rw [show c - c / 2 = c / 2 by ring]; field_simp; ring
  rw [ht'] at ht
  have hs : ∑ i ∈ Finset.range I, ∫ x in (2 : ℝ) ^ i..(2 : ℝ) ^ (i + 1), wt c x ≤
      ∑ i ∈ Finset.range I, (((i : ℝ) + 1) * Real.log 2) ^ 2 *
        ((rexp (-c * 2 ^ i) - rexp (-c * 2 ^ (i + 1))) / c) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have := (piece_bounds hc (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ i))).2
    rwa [log_two_pow, Nat.cast_succ] at this
  exact add_le_add hs ht

theorem J_crude {c : ℝ} (hc : 1 < c) : Jc c ≤ 12 * rexp (-c) / (c - 1) := by
  have h := integral_wt_Ioi_le (c := c) (y := 1) (a := 1) one_pos hc le_rfl
  refine h.trans ?_
  have he : rexp (-(c - 1) * 1) = rexp 1 * rexp (-c) := by rw [← Real.exp_add]; ring_nf
  rw [he]
  have h3 : rexp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hc1 : 0 < c - 1 := by linarith
  have hq : 0 ≤ rexp (-c) / (c - 1) := by positivity
  calc 4 / 1 * (rexp 1 * rexp (-c) / (c - 1)) = 4 * rexp 1 * (rexp (-c) / (c - 1)) := by ring
    _ ≤ 4 * 3 * (rexp (-c) / (c - 1)) := by gcongr
    _ = 12 * rexp (-c) / (c - 1) := by ring

lemma Jc_nonneg (c : ℝ) : 0 ≤ Jc c :=
  setIntegral_nonneg measurableSet_Ioi fun x _ ↦ wt_nonneg c x

/-! ### Rational bounds -/

/-- Rational lower bound for `J(βN)`. -/
def JLq (bh l2 : ℚ) (I : ℕ) (qlo qhi : ℕ → ℚ) (N : ℕ) : ℚ :=
  ∑ i ∈ Finset.range I, ((i : ℚ) * l2) ^ 2 * (max 0 (qlo i ^ N - qhi (i + 1) ^ N) / (bh * N))

/-- Rational upper bound for `J(βN)`. -/
def JUq (bl h2 : ℚ) (I : ℕ) (qlo qhi : ℕ → ℚ) (N : ℕ) : ℚ :=
  (∑ i ∈ Finset.range I, (((i : ℚ) + 1) * h2) ^ 2 * ((qhi i ^ N - qlo (i + 1) ^ N) / (bl * N))) +
    16 * qhi (I - 1) ^ N / (bl * N) ^ 2

/-- Crude rational upper bound for `J(βN)` when `βN > 1`. -/
def JCq (bl : ℚ) (qhi : ℕ → ℚ) (N : ℕ) : ℚ := 12 * qhi 0 ^ N / (bl * N - 1)

/-- Rational lower bound for `a · J(βN)`. -/
def term2 (bl bh l2 h2 : ℚ) (I Ncut : ℕ) (qlo qhi : ℕ → ℚ) (a N : ℤ) : ℚ :=
  if a = 0 then 0 else
    if N.toNat ≤ Ncut then
      (if 0 < a then a * JLq bh l2 I qlo qhi N.toNat else a * JUq bl h2 I qlo qhi N.toNat)
    else (if 0 < a then 0 else a * JCq bl qhi N.toNat)

section Bounds

variable {β : ℝ} {bl bh l2 h2 : ℚ} {I : ℕ} {qlo qhi : ℕ → ℚ}

lemma exp_mul_two_pow (N i : ℕ) :
    rexp (-(β * N) * 2 ^ i) = rexp (-(β * 2 ^ i)) ^ N := by
  rw [← Real.exp_natCast_mul]; congr 1; ring

lemma JLq_le (hβ : 0 < β) (hbh : β ≤ bh) (hl2 : 0 ≤ l2) (hl2' : (l2 : ℝ) ≤ Real.log 2)
    (hq : ∀ i ≤ I, 0 ≤ qlo i ∧ (qlo i : ℝ) ≤ rexp (-(β * 2 ^ i)) ∧
      rexp (-(β * 2 ^ i)) ≤ qhi i) {N : ℕ} (hN : 1 ≤ N) :
    (JLq bh l2 I qlo qhi N : ℝ) ≤ Jc (β * N) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hc : 0 < β * N := by positivity
  refine le_trans ?_ (J_lower hc I)
  unfold JLq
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
  have hA : ((i : ℝ) * l2) ^ 2 ≤ ((i : ℝ) * Real.log 2) ^ 2 := by
    have : (0 : ℝ) ≤ (i : ℝ) * l2 := by positivity
    exact pow_le_pow_left₀ this (mul_le_mul_of_nonneg_left hl2' (Nat.cast_nonneg i)) 2
  have hB : max 0 ((qlo i : ℝ) ^ N - (qhi (i + 1) : ℝ) ^ N) / ((bh : ℝ) * N) ≤ D / (β * N) :=
    div_le_div₀ hD0 (max_le hD0 hD) hc (mul_le_mul_of_nonneg_right hbh (by positivity))
  have hbh0 : (0 : ℝ) < bh := lt_of_lt_of_le hβ hbh
  exact mul_le_mul hA hB (div_nonneg (le_max_left _ _) (by positivity)) (by positivity)

lemma Jc_le_JUq (hbl0 : 0 < bl) (hbl : (bl : ℝ) ≤ β) (hh2 : Real.log 2 ≤ h2) (hI : 1 ≤ I)
    (hq : ∀ i ≤ I, 0 ≤ qlo i ∧ (qlo i : ℝ) ≤ rexp (-(β * 2 ^ i)) ∧
      rexp (-(β * 2 ^ i)) ≤ qhi i) {N : ℕ} (hN : 1 ≤ N) :
    Jc (β * N) ≤ (JUq bl h2 I qlo qhi N : ℝ) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hbl0' : (0 : ℝ) < bl := by exact_mod_cast hbl0
  have hβ : 0 < β := lt_of_lt_of_le hbl0' hbl
  have hc : 0 < β * N := by positivity
  have hcl : (bl : ℝ) * N ≤ β * N := mul_le_mul_of_nonneg_right hbl (by positivity)
  have hblN : (0 : ℝ) < bl * N := by positivity
  refine le_trans (J_upper hc I) ?_
  unfold JUq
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
    have hA : (((i : ℝ) + 1) * Real.log 2) ^ 2 ≤ (((i : ℝ) + 1) * h2) ^ 2 := by
      have : (0 : ℝ) ≤ ((i : ℝ) + 1) * Real.log 2 := by positivity
      exact pow_le_pow_left₀ this (mul_le_mul_of_nonneg_left hh2 (by positivity)) 2
    have hB : D / (β * N) ≤ ((qhi i : ℝ) ^ N - (qlo (i + 1) : ℝ) ^ N) / ((bl : ℝ) * N) :=
      div_le_div₀ (hD0.trans hD) hD hblN hcl
    exact mul_le_mul hA hB (by positivity) (by positivity)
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
    calc 16 * rexp (-(β * 2 ^ J)) ^ N * ((bl : ℝ) * N) ^ 2
        ≤ 16 * (qhi J : ℝ) ^ N * (β * N) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (by positivity)
            (mul_nonneg (by norm_num) (pow_nonneg hq0 N))
      _ = _ := by ring

lemma Jc_le_JCq (hbl0 : 0 < bl) (hbl : (bl : ℝ) ≤ β)
    (hq0 : rexp (-(β * 2 ^ 0)) ≤ qhi 0) {N : ℕ} (hN : 1 < (bl : ℝ) * N) :
    Jc (β * N) ≤ (JCq bl qhi N : ℝ) := by
  have hcl : (bl : ℝ) * N ≤ β * N := mul_le_mul_of_nonneg_right hbl (by positivity)
  refine le_trans (J_crude (by linarith)) ?_
  unfold JCq
  push_cast
  have he : rexp (-(β * N)) = rexp (-(β * 2 ^ 0)) ^ N := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  rw [he]
  have h1 := pow_le_pow_left₀ (Real.exp_pos _).le hq0 N
  have h3 : 0 ≤ rexp (-(β * 2 ^ 0)) ^ N := by positivity
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  calc 12 * rexp (-(β * 2 ^ 0)) ^ N * ((bl : ℝ) * N - 1)
      ≤ 12 * (qhi 0 : ℝ) ^ N * (β * N - 1) := by gcongr <;> linarith
    _ = _ := by ring

theorem term2_le {Ncut : ℕ} (hbl0 : 0 < bl) (hbl : (bl : ℝ) ≤ β) (hbh : β ≤ bh) (hl2 : 0 ≤ l2)
    (hl2' : (l2 : ℝ) ≤ Real.log 2) (hh2 : Real.log 2 ≤ h2) (hI : 1 ≤ I)
    (hcut : 1 < (bl : ℝ) * (Ncut + 1))
    (hq : ∀ i ≤ I, 0 ≤ qlo i ∧ (qlo i : ℝ) ≤ rexp (-(β * 2 ^ i)) ∧
      rexp (-(β * 2 ^ i)) ≤ qhi i) {a N : ℤ} (h0 : a = 0 ∨ 0 < N) :
    (term2 bl bh l2 h2 I Ncut qlo qhi a N : ℝ) ≤ a * Jc (β * N) := by
  have hbl0' : (0 : ℝ) < bl := by exact_mod_cast hbl0
  have hβ : 0 < β := lt_of_lt_of_le hbl0' hbl
  unfold term2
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
    exact mul_le_mul_of_nonneg_left (JLq_le hβ hbh hl2 hl2' hq hN1) (by exact_mod_cast hpos.le)
  · push_cast
    have : (a : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 hpos
    exact mul_le_mul_of_nonpos_left (Jc_le_JUq hbl0 hbl hh2 hI hq hN1) this
  · push_cast
    exact mul_nonneg (by exact_mod_cast hpos.le) (Jc_nonneg _)
  · push_cast
    have : (a : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 hpos
    have hNc : (Ncut : ℝ) + 1 ≤ N.toNat := by exact_mod_cast (by omega : Ncut + 1 ≤ N.toNat)
    have h1 : 1 < (bl : ℝ) * N.toNat :=
      lt_of_lt_of_le hcut (mul_le_mul_of_nonneg_left hNc hbl0'.le)
    exact mul_le_mul_of_nonpos_left (Jc_le_JCq hbl0 hbl (hq 0 (by omega)).2.2 h1) this

end Bounds

/-- Bounds for `e^{-β 2^i}` from bounds for `e^{-β}` by repeated squaring. -/
lemma exp_two_pow_bounds {β : ℝ} {I : ℕ} {qlo qhi : ℕ → ℚ} (h0 : 0 ≤ qlo 0)
    (hl : (qlo 0 : ℝ) ≤ rexp (-β)) (hh : rexp (-β) ≤ qhi 0)
    (hstep : ∀ i < I, 0 ≤ qlo (i + 1) ∧ qlo (i + 1) ≤ qlo i ^ 2 ∧ qhi i ^ 2 ≤ qhi (i + 1)) :
    ∀ i ≤ I, 0 ≤ qlo i ∧ (qlo i : ℝ) ≤ rexp (-(β * 2 ^ i)) ∧ rexp (-(β * 2 ^ i)) ≤ qhi i := by
  intro i
  induction i with
  | zero => intro _; simpa using ⟨h0, hl, hh⟩
  | succ i ih =>
    intro hi
    obtain ⟨hl0, hli, hhi⟩ := ih (by omega)
    obtain ⟨hs0, hsl, hsh⟩ := hstep i (by omega)
    have he : rexp (-(β * 2 ^ (i + 1))) = rexp (-(β * 2 ^ i)) ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    refine ⟨hs0, ?_, ?_⟩
    · rw [he]
      have : ((qlo (i + 1) : ℚ) : ℝ) ≤ (qlo i : ℝ) ^ 2 := by exact_mod_cast hsl
      exact this.trans (pow_le_pow_left₀ (by exact_mod_cast hl0) hli 2)
    · rw [he]
      have : (qhi i : ℝ) ^ 2 ≤ ((qhi (i + 1) : ℚ) : ℝ) := by exact_mod_cast hsh
      exact (pow_le_pow_left₀ (Real.exp_pos _).le hhi 2).trans this

/-! ### Lower bound for `∫_{1}^{∞} (log x)² g` -/

theorem integral_lower2 {a : ℤ × ℤ → ℝ} {g : ℝ → ℝ} {β T : ℝ} (hβ : 0 < β) (R : ℕ)
    (ha : ∀ v, |a v| ≤ |(v.1 : ℝ)|) (h0 : ∀ v, a v = 0 ∨ 0 < nR v)
    (hg : ∀ x, 1 ≤ x → HasSum (fun v ↦ a v * rexp (-(β * nR v) * x)) (g x))
    (hgi : IntegrableOn (fun x ↦ Real.log x ^ 2 * g x) (Ioi 1)) (hT : HasSum (tau β R) T)
    (hK : 1 < β * ((R : ℝ) + 1) ^ 2) :
    ∑ v ∈ box R, a v * Jc (β * nR v) - 12 * T / (β * ((R : ℝ) + 1) ^ 2 - 1) ≤
      ∫ x in Ioi 1, Real.log x ^ 2 * g x := by
  set K := β * ((R : ℝ) + 1) ^ 2 with hKdef
  have hK0 : 0 < K := by linarith
  have hT0 : 0 ≤ T := hT.nonneg fun v ↦ by unfold tau; split_ifs <;> positivity
  set ℓ : ℝ → ℝ := fun x ↦
    ∑ v ∈ box R, a v * rexp (-(β * nR v) * x) - T * (rexp K * rexp (-K * x)) with hℓ
  -- pointwise `ℓ ≤ g` on `[1, ∞)`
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
  -- integrals of the pieces
  have hterm : ∀ v, IntegrableOn (fun x ↦ a v * wt (β * nR v) x) (Ioi 1) ∧
      ∫ x in Ioi 1, a v * wt (β * nR v) x = a v * Jc (β * nR v) := by
    intro v
    rcases h0 v with h | h
    · simp [h]
    · have hc : 0 < β * nR v := by positivity
      exact ⟨(integrableOn_wt hc le_rfl).const_mul _, by rw [integral_const_mul, Jc]⟩
  have hKi : IntegrableOn (fun x ↦ T * rexp K * wt K x) (Ioi 1) :=
    (integrableOn_wt hK0 le_rfl).const_mul _
  have hfun : (fun x ↦ Real.log x ^ 2 * ℓ x) =
      fun x ↦ ∑ v ∈ box R, a v * wt (β * nR v) x - T * rexp K * wt K x := by
    funext x
    simp only [hℓ, wt, mul_sub, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun v _ ↦ by ring
    · ring
  have hℓi : IntegrableOn (fun x ↦ Real.log x ^ 2 * ℓ x) (Ioi 1) := by
    rw [hfun]
    exact (integrable_finsetSum _ fun v _ ↦ (hterm v).1).sub hKi
  have hℓv : ∫ x in Ioi 1, Real.log x ^ 2 * ℓ x =
      ∑ v ∈ box R, a v * Jc (β * nR v) - T * rexp K * Jc K := by
    rw [hfun, integral_sub (integrable_finsetSum _ fun v _ ↦ (hterm v).1) hKi,
      integral_finsetSum _ fun v _ ↦ (hterm v).1, integral_const_mul, ← Jc]
    congr 1
    exact Finset.sum_congr rfl fun v _ ↦ (hterm v).2
  have hJK : T * rexp K * Jc K ≤ 12 * T / (K - 1) := by
    have h := J_crude hK
    have h2 : T * rexp K * (12 * rexp (-K) / (K - 1)) = 12 * T / (K - 1) := by
      rw [mul_div_assoc', show T * rexp K * (12 * rexp (-K)) = 12 * T * (rexp K * rexp (-K)) by
        ring, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [← h2]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hmono : ∫ x in Ioi 1, Real.log x ^ 2 * ℓ x ≤ ∫ x in Ioi 1, Real.log x ^ 2 * g x :=
    setIntegral_mono_on hℓi hgi measurableSet_Ioi fun x hx ↦
      mul_le_mul_of_nonneg_left (hpt x (le_of_lt hx)) (sq_nonneg _)
  linarith

end BSDTrackA.Family
