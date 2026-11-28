import BSDTrackA.ZhaoKronecker
import BSDTrackA.ZhaoZeta
import BSDTrackA.ZhaoWeierstrass

/-!
# Kronecker step 2: the cotangent sum and the Weierstrass `ζ` of `ℤ[i]`

`E(z) = Σ_{k ∈ ℤ} (cot(π(z + k i)) + i·sgn k)` converges absolutely, and for `z ∉ ℤ[i]`
`ζ(z) = π E(z) + π z`. Consequently, for `a ∉ ℤ`,
`Zc a b 1 = Σ_m Re cot(π(a + i(m+b))) = (Re ζ(a + b i) - π a) / π`.
-/

open Complex Filter Topology PeriodPair
open scoped Real

noncomputable section

namespace BSDTrackA.KronZ

open BSDTrackA.ZhaoW BSDTrackA.WZeta

/-- The `k`-th term of the cotangent sum. -/
def tk (z : ℂ) (k : ℤ) : ℂ := cot (π * (z + k * I)) + I * (Int.sign k : ℂ)

lemma norm_exp_two_pi_I (w : ℂ) : ‖cexp (2 * π * I * w)‖ = Real.exp (-2 * π * w.im) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]

lemma cot_add_I_bound {w : ℂ} (hw : 1 ≤ w.im) :
    ‖cot (π * w) + I‖ ≤ 4 * Real.exp (-2 * π * w.im) := by
  let z : UpperHalfPlane := ⟨w, by linarith⟩
  have e := pi_mul_cot_pi_q_exp z
  set u := cexp (2 * π * I * w) with hu
  have hun : ‖u‖ = Real.exp (-2 * π * w.im) := norm_exp_two_pi_I w
  have hsmall : ‖u‖ ≤ 1 / 2 := by
    rw [hun]
    have : Real.exp (-2 * π * w.im) ≤ Real.exp (-1) :=
      Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      have := Real.add_one_le_exp 1
      rw [Real.exp_neg]; rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
    linarith
  have hg := hasSum_geometric_of_norm_lt_one (show ‖u‖ < 1 by linarith)
  have hz : (z : ℂ) = w := rfl
  rw [hg.tsum_eq, hz] at e
  have h1u : (1 - u) ≠ 0 := by
    intro h; have : u = 1 := by linear_combination -h
    rw [this, norm_one] at hsmall; norm_num at hsmall
  have hc : cot (π * w) + I = -2 * I * u / (1 - u) := by
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have := e
    field_simp at this ⊢
    linear_combination this
  rw [hc, norm_div, norm_mul, norm_mul, norm_neg, norm_I, Complex.norm_ofNat]
  have h1 : 1 / 2 ≤ ‖1 - u‖ := by
    have := norm_sub_norm_le (1 : ℂ) u; rw [norm_one] at this; linarith
  rw [div_le_iff₀ (by linarith), ← hun]
  nlinarith [norm_nonneg u]

lemma cot_sub_I_bound {w : ℂ} (hw : w.im ≤ -1) :
    ‖cot (π * w) - I‖ ≤ 4 * Real.exp (2 * π * w.im) := by
  have h := cot_add_I_bound (w := (starRingEnd ℂ) w) (by simp; linarith)
  have e : cot (π * w) - I = (starRingEnd ℂ) (cot (π * (starRingEnd ℂ) w) + I) := by
    rw [map_add, ← cot_conj, map_mul, conj_ofReal, Complex.conj_conj, conj_I]; ring
  rw [e, RCLike.norm_conj]
  simpa using h

lemma summable_geom_exp (c : ℝ) : Summable fun k : ℕ ↦ 4 * Real.exp c * Real.exp (-2 * π) ^ k :=
  (summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos]))).mul_left _

lemma summable_tk (z : ℂ) : Summable (tk z) := by
  rw [summable_int_iff_summable_nat_and_neg]
  obtain ⟨N, hN⟩ := exists_nat_ge (1 + |z.im|)
  constructor
  · refine Summable.of_norm_bounded_eventually_nat (summable_geom_exp (-2 * π * z.im)) ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    have hk1 : (1 : ℝ) ≤ k := by
      have : (N : ℝ) ≤ k := by exact_mod_cast hk
      linarith [abs_nonneg z.im]
    have hkpos : 0 < (k : ℤ) := by exact_mod_cast (show 0 < k by exact_mod_cast (by linarith : (0:ℝ) < k))
    have him : 1 ≤ (z + (k : ℂ) * I).im := by
      simp; have : (N : ℝ) ≤ k := by exact_mod_cast hk
      linarith [neg_abs_le z.im]
    rw [tk, Int.sign_eq_one_of_pos hkpos]
    simp only [Int.cast_natCast, Int.cast_one, mul_one]
    refine (cot_add_I_bound him).trans (le_of_eq ?_)
    rw [← Real.exp_natCast_mul, mul_assoc 4, ← Real.exp_add]
    congr 2; simp; ring
  · refine Summable.of_norm_bounded_eventually_nat (summable_geom_exp (2 * π * z.im)) ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    have hkN : (N : ℝ) ≤ k := by exact_mod_cast hk
    have hkpos : (-(k : ℤ)) < 0 := by
      have : (0 : ℝ) < k := by linarith [abs_nonneg z.im]
      have : 0 < (k : ℤ) := by exact_mod_cast this
      omega
    have him : (z + ((-(k : ℤ) : ℤ) : ℂ) * I).im ≤ -1 := by
      simp; linarith [le_abs_self z.im]
    rw [tk, Int.sign_eq_neg_one_of_neg hkpos]
    simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, ← sub_eq_add_neg]
    refine (cot_sub_I_bound him).trans (le_of_eq ?_)
    rw [← Real.exp_natCast_mul, mul_assoc 4, ← Real.exp_add]
    congr 2; simp; ring

/-- `Σ_n 1/(n + k i)²`. -/
def ck (k : ℤ) : ℂ := ∑' n : ℤ, 1 / ((n : ℂ) + k * I) ^ 2

lemma summable_hk (k : ℤ) : Summable fun n : ℤ ↦ 1 / ((n : ℂ) + k * I) ^ 2 := by
  refine Summable.of_norm_bounded_eventually (g := fun n : ℤ ↦ 1 / (n : ℝ) ^ 2)
    (Real.summable_one_div_int_pow.2 (by norm_num)) ?_
  filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with n hn
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [norm_div, norm_one, norm_pow]
  have h1 : |(n : ℝ)| ≤ ‖(n : ℂ) + k * I‖ := by
    have := Complex.abs_re_le_norm ((n : ℂ) + k * I); simpa using this
  have h2 : 0 < |(n : ℝ)| := abs_pos.2 hn
  have h3 : 0 < ‖(n : ℂ) + k * I‖ := h2.trans_le h1
  rw [← sq_abs (n : ℝ)]
  exact one_div_le_one_div_of_le (pow_pos h2 2) (pow_le_pow_left₀ h2.le h1 2)

lemma hasSum_cotTerm_I (k : ℤ) :
    HasSum (cotTerm (k * I)) (π * cot (π * (k * I)) - 1 / (k * I)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [Int.cast_zero, zero_mul, mul_zero, div_zero, sub_zero]
    have : cotTerm 0 = 0 := by
      funext n; simp only [cotTerm, zero_sub, zero_add, one_div, Pi.zero_apply, inv_neg]; ring
    rw [this, Complex.cot_eq_cos_div_sin]; simp only [mul_zero, Complex.sin_zero, div_zero]; exact hasSum_zero
  · have hy : (k : ℂ) * I ∈ integerComplement := by
      rintro ⟨m, hm⟩
      have := congrArg Complex.im hm; simp at this; exact hk (by exact_mod_cast this.symm)
    have h := (summable_cotTerm hy).hasSum
    simp only [cotTerm] at h ⊢
    rw [cot_series_rep' hy]; exact h

lemma sub_mem_integerComplement {z : ℂ} (hz : z ∉ Lg.lattice) (k : ℤ) :
    z - k * I ∈ integerComplement := by
  rintro ⟨m, hm⟩
  exact hz (PeriodPair.mem_lattice.2 ⟨m, k, by simp only [Lg]; rw [hm]; ring⟩)

/-- The `k`-th row of the `ζ` series. -/
lemma hasSum_row {z : ℂ} (hz : z ∉ Lg.lattice) (k : ℤ)
    (hF : Summable fun n : ℤ ↦ 1 / (z - (n + k * I)) + 1 / ((n : ℂ) + k * I) +
      z / ((n : ℂ) + k * I) ^ 2) :
    HasSum (fun n : ℤ ↦ 1 / (z - (n + k * I)) + 1 / ((n : ℂ) + k * I) +
      z / ((n : ℂ) + k * I) ^ 2) (π * cot (π * (z - k * I)) + π * cot (π * (k * I)) + z * ck k) := by
  set x := z - k * I
  set y := (k : ℂ) * I
  set U : ℤ → ℂ := fun n ↦ 1 / (x - n) + 1 / ((n : ℂ) + y)
  have hH := (summable_hk k).hasSum.mul_left z
  have hU : Summable U := by
    refine (hF.sub hH.summable).congr fun n ↦ ?_
    simp only [U, x, y]; ring
  have h1 := hU.hasSum.nat_add_neg
  have hA : HasSum (fun n : ℕ ↦ U (n + 1) + U (-(n + 1 : ℕ)))
      ((π * cot (π * x) - 1 / x) + (π * cot (π * y) - 1 / y)) := by
    have hx := (summable_cotTerm (sub_mem_integerComplement hz k)).hasSum
    simp only [cotTerm] at hx
    rw [← cot_series_rep' (sub_mem_integerComplement hz k)] at hx
    refine (hx.add (hasSum_cotTerm_I k)).congr_fun fun n ↦ ?_
    simp only [U, cotTerm]; push_cast; ring
  have h2 := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ U n + U (-n))
    (g := ((π : ℂ) * cot (π * x) - 1 / x) + ((π : ℂ) * cot (π * y) - 1 / y) + (U 0 + U 0)) 1).1 (by
      simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, neg_zero]
      convert hA using 1
      · funext n; push_cast; rfl
      · ring)
  have e := h1.unique h2
  have hU0 : U 0 = 1 / x + 1 / y := by simp [U]
  have hsum : ∑' n, U n = π * cot (π * x) + π * cot (π * y) := by
    rw [hU0] at e; linear_combination e
  convert (hU.hasSum.add hH) using 1
  · funext n; simp only [U, x, y]; ring
  · rw [hsum, ck]

lemma cot_neg' (w : ℂ) : cot (-w) = -cot w := by
  rw [Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin, Complex.cos_neg, Complex.sin_neg,
    div_neg]

/-- The `ζ` series of `ℤ[i]`, summed row by row. -/
lemma hasSum_zeta_rows {z : ℂ} (hz : z ∉ Lg.lattice) :
    HasSum (fun k : ℤ ↦ π * cot (π * (z - k * I)) + π * cot (π * (k * I)) + z * ck k)
      (zeta Lg z) := by
  have h : HasSum (fun l : Lg.lattice ↦ 1 / (z - l) + 1 / l + z / (l : ℂ) ^ 2) (zeta Lg z) :=
    (hasSumLocallyUniformly_zeta Lg).hasSum
  have key : ∀ p : ℤ × ℤ, ((Lg.latticeEquivProd.symm p : Lg.lattice) : ℂ) = p.1 + p.2 * I := by
    intro p; rw [Lg.latticeEquiv_symm_apply]; simp [Lg]
  have h2 : HasSum (fun p : ℤ × ℤ ↦ 1 / (z - (p.1 + p.2 * I)) + 1 / ((p.1 : ℂ) + p.2 * I) +
      z / ((p.1 : ℂ) + p.2 * I) ^ 2) (zeta Lg z) := by
    have := (Lg.latticeEquivProd.symm.toEquiv.hasSum_iff).2 h
    refine this.congr_fun fun p ↦ ?_
    simp only [Function.comp_apply, LinearEquiv.coe_toEquiv]
    rw [key p]
  have h4 : HasSum (fun p : ℤ × ℤ ↦ 1 / (z - (p.2 + p.1 * I)) + 1 / ((p.2 : ℂ) + p.1 * I) +
      z / ((p.2 : ℂ) + p.1 * I) ^ 2) (zeta Lg z) :=
    ((Equiv.prodComm ℤ ℤ).hasSum_iff).2 h2
  refine h4.prod_fiberwise fun k ↦ ?_
  exact hasSum_row hz k (h4.summable.prod_factor k)

lemma tk_zero_neg (k : ℤ) : tk 0 (-k) = -tk 0 k := by
  simp only [tk, zero_add, Int.cast_neg, Int.sign_neg, neg_mul, mul_neg, cot_neg']; push_cast; ring

lemma tsum_tk_zero : ∑' k, tk 0 k = 0 := by
  have h := (Equiv.neg ℤ).tsum_eq (tk 0)
  simp only [Equiv.neg_apply, tk_zero_neg, tsum_neg] at h
  linear_combination -h / 2

/-- The cotangent sum `E(z) = Σ_k (cot(π(z + k i)) + i sgn k)`. -/
def E (z : ℂ) : ℂ := ∑' k, tk z k

/-- The constant `C = Σ_k Σ_n 1/(n + k i)²` (Eisenstein summation order). -/
def C : ℂ := ∑' k, ck k

theorem zeta_eq_E {z : ℂ} (hz : z ∉ Lg.lattice) : zeta Lg z = π * E z + C * z := by
  have h := ((Equiv.neg ℤ).hasSum_iff).2 (hasSum_zeta_rows hz)
  have h' : HasSum (fun k : ℤ ↦ π * tk z k - π * tk 0 k + z * ck (-k)) (zeta Lg z) := by
    refine h.congr_fun fun k ↦ ?_
    simp only [Function.comp, Equiv.neg_apply, tk, Int.cast_neg, zero_add]
    rw [show (π : ℂ) * (-(k : ℂ) * I) = -(π * (k * I)) by ring, cot_neg']
    push_cast; ring_nf
  have hs := ((summable_tk z).mul_left (π : ℂ)).sub ((summable_tk 0).mul_left (π : ℂ))
  have hc : HasSum (fun k : ℤ ↦ z * ck (-k)) (zeta Lg z - (π * E z - π * ∑' k, tk 0 k)) := by
    have := h'.sub hs.hasSum
    convert this using 1
    · funext k; ring
    · rw [((summable_tk z).mul_left _).tsum_sub ((summable_tk 0).mul_left _), tsum_mul_left,
        tsum_mul_left, E]
  have hz0 : z ≠ 0 := fun h0 ↦ hz (h0 ▸ zero_mem _)
  have hc2 : HasSum (fun k : ℤ ↦ ck (-k)) ((zeta Lg z - (π * E z - π * ∑' k, tk 0 k)) / z) := by
    have := hc.div_const z
    convert this using 1; funext k; field_simp
  have hC : ∑' k, ck (-k) = C := by rw [C]; exact (Equiv.neg ℤ).tsum_eq ck
  rw [← hC, hc2.tsum_eq, tsum_tk_zero]
  field_simp
  ring

lemma cot_add_pi' (w : ℂ) : cot (w + π) = cot w := by
  rw [Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin, Complex.cos_add_pi,
    Complex.sin_add_pi, neg_div_neg_eq]

lemma E_add_one (z : ℂ) : E (z + 1) = E z := by
  have h : tk (z + 1) = tk z := by
    funext k
    rw [tk, tk, show (π : ℂ) * (z + 1 + k * I) = π * (z + k * I) + π by ring, cot_add_pi']
  rw [E, E, h]

lemma sign_sub_eq_zero {k : ℤ} (hk : k ∉ ({-1, 0} : Finset ℤ)) :
    I * ((Int.sign k : ℂ) - (Int.sign (k + 1) : ℂ)) = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  rcases lt_or_gt_of_ne hk.2 with h | h
  · have h' : k + 1 < 0 := by omega
    rw [Int.sign_eq_neg_one_of_neg h, Int.sign_eq_neg_one_of_neg h']; ring
  · have h' : 0 < k + 1 := by omega
    rw [Int.sign_eq_one_of_pos h, Int.sign_eq_one_of_pos h']; ring

lemma E_add_I (z : ℂ) : E (z + I) = E z - 2 * I := by
  have h1 : HasSum (fun k : ℤ ↦ tk z (k + 1)) (E z) :=
    ((Equiv.addRight (1 : ℤ)).hasSum_iff).2 (summable_tk z).hasSum
  have h2 : HasSum (fun k : ℤ ↦ I * ((Int.sign k : ℂ) - (Int.sign (k + 1) : ℂ))) (-2 * I) := by
    have : HasSum (fun k : ℤ ↦ I * ((Int.sign k : ℂ) - (Int.sign (k + 1) : ℂ)))
        (∑ k ∈ ({-1, 0} : Finset ℤ), I * ((Int.sign k : ℂ) - (Int.sign (k + 1) : ℂ))) :=
      hasSum_sum_of_ne_finset_zero (fun k hk ↦ sign_sub_eq_zero hk)
    convert this using 1
    simp [Finset.sum_pair (show (-1 : ℤ) ≠ 0 by norm_num)]; ring
  have := (h1.add h2).tsum_eq
  rw [E]
  convert this using 1
  · congr 1; funext k
    simp only [tk]
    rw [show (π : ℂ) * (z + I + k * I) = π * (z + ((k + 1 : ℤ) : ℂ) * I) by push_cast; ring]
    ring
  · ring

lemma zeta_I_mul (z : ℂ) : zeta Lg (I * z) = -I * zeta Lg z := by
  unfold zeta
  rw [← rot.tsum_eq, ← tsum_mul_left]
  congr 1; funext l
  simp only [rot, Equiv.coe_fn_mk]
  have e1 : ∀ w : ℂ, 1 / (I * w) = -I * (1 / w) := by
    intro w; rw [one_div, one_div, mul_inv, Complex.inv_I]
  rw [show I * z - I * l = I * (z - l) by ring, e1, e1, mul_pow, I_sq]
  rw [show I * z / (-1 * (l : ℂ) ^ 2) = -I * (z / (l : ℂ) ^ 2) by
    rw [neg_one_mul, div_neg, mul_div_assoc, neg_mul]]
  ring

lemma re_im_of_mem {z : ℂ} (hz : z ∈ Lg.lattice) : (∃ m : ℤ, z.re = m) ∧ ∃ n : ℤ, z.im = n := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hz
  exact ⟨⟨m, by simp [Lg]⟩, ⟨n, by simp [Lg]⟩⟩

lemma half_ne_int (m : ℤ) : (1 / 2 : ℝ) ≠ m := by
  intro h
  rcases le_or_gt m 0 with hm | hm
  · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm
    linarith
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith

lemma three_half_ne_int (m : ℤ) : (3 / 2 : ℝ) ≠ m := by
  intro h
  rcases le_or_gt m 1 with hm | hm
  · have : (m : ℝ) ≤ 1 := by exact_mod_cast hm
    linarith
  · have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith

theorem C_eq_pi : C = π := by
  have m1 : (1 : ℂ) ∈ Lg.lattice := PeriodPair.mem_lattice.2 ⟨1, 0, by simp [Lg]⟩
  have mI : I ∈ Lg.lattice := PeriodPair.mem_lattice.2 ⟨0, 1, by simp [Lg]⟩
  obtain ⟨η₁, h₁⟩ := zeta_add_coe Lg ⟨1, m1⟩
  obtain ⟨η₂, h₂⟩ := zeta_add_coe Lg ⟨I, mI⟩
  simp only at h₁ h₂
  set z₀ : ℂ := 1 / 2
  have nz : z₀ ∉ Lg.lattice := fun h ↦ by
    obtain ⟨⟨m, hm⟩, -⟩ := re_im_of_mem h; exact half_ne_int m (by simpa [z₀] using hm)
  have nz1 : z₀ + 1 ∉ Lg.lattice := fun h ↦ by
    obtain ⟨⟨m, hm⟩, -⟩ := re_im_of_mem h
    exact three_half_ne_int m (by norm_num [z₀] at hm; linarith)
  have nzI : z₀ + I ∉ Lg.lattice := fun h ↦ by
    obtain ⟨⟨m, hm⟩, -⟩ := re_im_of_mem h; exact half_ne_int m (by simpa [z₀] using hm)
  have nIz : I * z₀ ∉ Lg.lattice := fun h ↦ by
    obtain ⟨-, ⟨n, hn⟩⟩ := re_im_of_mem h; exact half_ne_int n (by simpa [z₀] using hn)
  have eA := h₁ z₀ nz
  rw [zeta_eq_E nz1, zeta_eq_E nz, E_add_one] at eA
  have eB := h₂ z₀ nz
  rw [zeta_eq_E nzI, zeta_eq_E nz, E_add_I] at eB
  have eR := h₂ (I * z₀) nIz
  rw [show I * z₀ + I = I * (z₀ + 1) by ring, zeta_I_mul, zeta_I_mul, h₁ z₀ nz] at eR
  have hI : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  have : (C - π) * (2 * I) = 0 := by linear_combination I * eA + eB - eR
  have := (mul_eq_zero.1 this).resolve_right hI
  linear_combination this

/-- **Kronecker formula for `ℤ[i]`.** For `z ∉ ℤ[i]`, `ζ(z) = π E(z) + π z`. -/
theorem zeta_eq_pi_E {z : ℂ} (hz : z ∉ Lg.lattice) : zeta Lg z = π * E z + π * z := by
  rw [zeta_eq_E hz, C_eq_pi]

/-- **Kronecker formula, class form.** For `a ∉ ℤ`,
`Σ_m Re cot(π(a + i(m+b))) = (Re ζ(a + b i) - π a) / π`. -/
theorem hasSum_re_cot_zeta {a : ℝ} (ha : ∀ k : ℤ, a ≠ k) (b : ℝ) :
    HasSum (fun m : ℤ ↦ (cot (π * (a + ((m + b : ℝ) : ℂ) * I))).re)
      (((zeta Lg (a + b * I)).re - π * a) / π) := by
  set w : ℂ := a + b * I
  have hw : w ∉ Lg.lattice := fun h ↦ by
    obtain ⟨⟨m, hm⟩, -⟩ := re_im_of_mem h; exact ha m (by simpa [w] using hm)
  have h := ((summable_tk w).hasSum.mapL reCLM)
  have hE : E w = (zeta Lg w - π * w) / π := by
    rw [zeta_eq_pi_E hw]; field_simp; ring
  have hval : reCLM (E w) = ((zeta Lg w).re - π * a) / π := by
    rw [reCLM_apply, hE, Complex.div_ofReal_re]
    simp [w]
  rw [← hval]
  refine h.congr_fun fun m ↦ ?_
  simp only [reCLM_apply, tk, add_re, mul_re, I_re, I_im, intCast_re, intCast_im]
  rw [show (π : ℂ) * (w + m * I) = π * (a + ((m + b : ℝ) : ℂ) * I) by simp only [w]; push_cast; ring]
  ring

/-- **The class value.** For `a ∉ ℤ`, `Zc a b 1 = (Re ζ(a + b i) - π a) / π`. -/
theorem Zc_one_eq_zeta {a : ℝ} (ha : ∀ k : ℤ, a ≠ k) (b : ℝ) :
    BSDTrackA.Zhao.Zc a b 1 = ((((zeta Lg (a + b * I)).re - π * a) / π : ℝ) : ℂ) := by
  rw [BSDTrackA.Kron.Zc_one_eq_integral,
    (BSDTrackA.Kron.hasSum_oddEven ha b).unique (hasSum_re_cot_zeta ha b)]

end BSDTrackA.KronZ
