import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Weierstrass `℘` for the Gaussian lattice `ℤ[i]`

For `L = ℤ + ℤ i`: the lattice is stable under multiplication by `i`, hence `g₃ = 0` and
`℘'² = 4 ℘³ - g₂ ℘`.
-/

open Complex PeriodPair

namespace BSDTrackA.ZhaoW

/-- The Gaussian period pair `(1, i)`. -/
noncomputable def Lg : PeriodPair where
  ω₁ := 1
  ω₂ := I
  indep := by
    refine LinearIndependent.pair_iff.2 fun a b h ↦ ?_
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    exact ⟨h1, h2⟩

lemma I_mul_mem {x : ℂ} (hx : x ∈ Lg.lattice) : I * x ∈ Lg.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hx
  refine PeriodPair.mem_lattice.2 ⟨-n, m, ?_⟩
  simp only [Lg]; push_cast; ring_nf; rw [I_sq]; ring

/-- Multiplication by `i` on the lattice. -/
noncomputable def rot : Lg.lattice ≃ Lg.lattice where
  toFun l := ⟨I * l, I_mul_mem l.2⟩
  invFun l := ⟨I * (I * (I * l)), I_mul_mem (I_mul_mem (I_mul_mem l.2))⟩
  left_inv l := by
    ext; simp only; rw [← mul_assoc, ← mul_assoc, ← mul_assoc, I_mul_I]; ring_nf; simp [I_sq]
  right_inv l := by
    ext; simp only; rw [← mul_assoc, ← mul_assoc, ← mul_assoc, I_mul_I]; ring_nf; simp [I_sq]

lemma G_six : Lg.G 6 = 0 := by
  have h : Lg.G 6 = -Lg.G 6 := by
    conv_lhs => rw [PeriodPair.G, ← rot.tsum_eq]
    rw [PeriodPair.G, ← tsum_neg]
    congr 1; funext l
    simp only [rot, Equiv.coe_fn_mk]
    rw [mul_pow, show I ^ 6 = -1 by rw [show 6 = 2 * 3 by rfl, pow_mul, I_sq]; norm_num]
    rw [neg_one_mul, inv_neg]
  have := CharZero.eq_neg_self_iff.1 h
  exact this

lemma g₃_eq : Lg.g₃ = 0 := by simp [PeriodPair.g₃, G_six]

lemma derivWeierstrassP_sq_Lg (z : ℂ) (hz : z ∉ Lg.lattice) :
    ℘'[Lg] z ^ 2 = 4 * ℘[Lg] z ^ 3 - Lg.g₂ * ℘[Lg] z := by
  rw [Lg.derivWeierstrassP_sq z hz, g₃_eq, sub_zero]

/-! ### `G₄(ℤ[i]) ≠ 0` by an explicit estimate -/

/-- `u k = 1 / (1 + k²)`. -/
noncomputable def u (k : ℤ) : ℝ := 1 / (1 + (k : ℝ) ^ 2)

lemma u_pos (k : ℤ) : 0 < u k := by unfold u; positivity

lemma partial_le (n : ℕ) : ∑ i ∈ Finset.range n, u i ≤ 21 / 10 := by
  have key : ∀ n : ℕ, 3 ≤ n → ∑ i ∈ Finset.range n, u i ≤ 21 / 10 - 1 / ((n : ℝ) - 1 / 2) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp [Finset.sum_range_succ, u]; norm_num
    | succ m hm ih =>
      rw [Finset.sum_range_succ]
      have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
      have h1 : u m ≤ 1 / ((m : ℝ) - 1 / 2) - 1 / ((m : ℝ) + 1 / 2) := by
        unfold u
        rw [div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by positivity)
          (by nlinarith)]
        push_cast; nlinarith
      push_cast
      have : (m : ℝ) + 1 - 1 / 2 = m + 1 / 2 := by ring
      rw [this]; push_cast at ih h1; linarith
  rcases lt_or_ge n 3 with h | h
  · interval_cases n <;> simp [Finset.sum_range_succ, u] <;> norm_num
  · have := key n h
    have : 0 < 1 / ((n : ℝ) - 1 / 2) := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast h
      apply div_pos one_pos; linarith
    linarith

lemma partial_le' (n : ℕ) : ∑ i ∈ Finset.range n, u (-((i : ℤ) + 1)) ≤ 11 / 10 := by
  have h := partial_le (n + 1)
  rw [Finset.sum_range_succ'] at h
  have e : ∀ i : ℕ, u (-((i : ℤ) + 1)) = u ((i + 1 : ℕ) : ℤ) := fun i ↦ by
    simp [u]; ring
  simp only [e]
  have : u ((0 : ℕ) : ℤ) = 1 := by simp [u]
  rw [this] at h; linarith

lemma summable_u_nat : Summable fun n : ℕ ↦ u n :=
  summable_of_sum_range_le (fun n ↦ (u_pos n).le) partial_le

lemma summable_u_neg : Summable fun n : ℕ ↦ u (-((n : ℤ) + 1)) :=
  summable_of_sum_range_le (fun n ↦ (u_pos _).le) partial_le'

/-- `S = Σ_{k ∈ ℤ} 1/(1+k²) ≤ 3.2`. -/
lemma hasSum_u : HasSum u ((∑' n : ℕ, u n) + ∑' n : ℕ, u (-((n : ℤ) + 1))) :=
  HasSum.of_nat_of_neg_add_one summable_u_nat.hasSum summable_u_neg.hasSum

lemma S_le : (∑' n : ℕ, u n) + ∑' n : ℕ, u (-((n : ℤ) + 1)) ≤ 16 / 5 := by
  have h1 := summable_u_nat.tsum_le_of_sum_range_le partial_le
  have h2 := summable_u_neg.tsum_le_of_sum_range_le partial_le'
  linarith

lemma S_nonneg : 0 ≤ (∑' n : ℕ, u n) + ∑' n : ℕ, u (-((n : ℤ) + 1)) :=
  add_nonneg (tsum_nonneg fun _ ↦ (u_pos _).le) (tsum_nonneg fun _ ↦ (u_pos _).le)

/-- The Eisenstein summand on `ℤ²`. -/
noncomputable def F4 (x : ℤ × ℤ) : ℂ := (((x.1 : ℂ) + x.2 * I) ^ 4)⁻¹

lemma hasSum_F4 : HasSum F4 (Lg.G 4) := by
  have h := Lg.hasSum_sumInvPow 0 (r := 4) (by norm_num)
  rw [congrFun Lg.sumInvPow_zero 4] at h
  have h2 := (Lg.latticeEquivProd.symm.toEquiv.hasSum_iff).2 h
  refine h2.congr_fun fun x ↦ ?_
  simp only [Function.comp, LinearEquiv.coe_toEquiv, Lg.latticeEquiv_symm_apply, sub_zero, F4]
  simp [Lg]

lemma norm_F4 (x : ℤ × ℤ) : ‖F4 x‖ = 1 / (((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) ^ 2) := by
  have h : ‖(x.1 : ℂ) + x.2 * I‖ ^ 2 = (x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  rw [F4, norm_inv, norm_pow, one_div]
  congr 1
  rw [← h]; ring

lemma key_ineq (m n : ℤ) (h : 2 ≤ |m| ∨ 2 ≤ |n|) :
    5 * (1 + (m : ℝ) ^ 2) * (1 + (n : ℝ) ^ 2) ≤ 2 * (((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ^ 2) := by
  have hm : ((m : ℝ) ^ 2 - 1) * ((m : ℝ) ^ 2 - 4) ≥ 0 := by
    have : ((m ^ 2 - 1) * (m ^ 2 - 4) : ℤ) ≥ 0 := by
      have : (m - 1) * (m + 1) * (m - 2) * (m + 2) ≥ 0 := by
        rcases le_or_gt m (-2) with h1 | h1
        · have : m - 1 ≤ 0 := by omega
          have : m + 1 ≤ 0 := by omega
          have : m - 2 ≤ 0 := by omega
          have : m + 2 ≤ 0 := by omega
          have := mul_nonneg_of_nonpos_of_nonpos ‹m - 1 ≤ 0› ‹m + 1 ≤ 0›
          have := mul_nonneg_of_nonpos_of_nonpos ‹m - 2 ≤ 0› ‹m + 2 ≤ 0›
          nlinarith
        rcases le_or_gt 2 m with h2 | h2
        · have := mul_nonneg (mul_nonneg (mul_nonneg (show 0 ≤ m - 1 by omega)
            (show 0 ≤ m + 1 by omega)) (show 0 ≤ m - 2 by omega)) (show 0 ≤ m + 2 by omega)
          exact this
        · have : m = -1 ∨ m = 0 ∨ m = 1 := by omega
          rcases this with rfl | rfl | rfl <;> norm_num
      nlinarith
    exact_mod_cast this
  have hn : ((n : ℝ) ^ 2 - 1) * ((n : ℝ) ^ 2 - 4) ≥ 0 := by
    have : ((n ^ 2 - 1) * (n ^ 2 - 4) : ℤ) ≥ 0 := by
      have : (n - 1) * (n + 1) * (n - 2) * (n + 2) ≥ 0 := by
        rcases le_or_gt n (-2) with h1 | h1
        · have := mul_nonneg_of_nonpos_of_nonpos (show n - 1 ≤ 0 by omega) (show n + 1 ≤ 0 by omega)
          have := mul_nonneg_of_nonpos_of_nonpos (show n - 2 ≤ 0 by omega) (show n + 2 ≤ 0 by omega)
          nlinarith
        rcases le_or_gt 2 n with h2 | h2
        · exact mul_nonneg (mul_nonneg (mul_nonneg (show 0 ≤ n - 1 by omega)
            (show 0 ≤ n + 1 by omega)) (show 0 ≤ n - 2 by omega)) (show 0 ≤ n + 2 by omega)
        · have : n = -1 ∨ n = 0 ∨ n = 1 := by omega
          rcases this with rfl | rfl | rfl <;> norm_num
      nlinarith
    exact_mod_cast this
  have hbig : (4 : ℝ) ≤ (m : ℝ) ^ 2 ∨ (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
    rcases h with h | h
    · left
      have : (2 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast h
      nlinarith [sq_abs (m : ℝ), abs_nonneg (m : ℝ)]
    · right
      have : (2 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast h
      nlinarith [sq_abs (n : ℝ), abs_nonneg (n : ℝ)]
  have ha := sq_nonneg (m : ℝ)
  have hb := sq_nonneg (n : ℝ)
  set a := (m : ℝ) ^ 2
  set b := (n : ℝ) ^ 2
  rcases hbig with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 h) hb, mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h) ha, mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h)]

/-- The box `{-1,0,1}²`. -/
def box1 : Finset (ℤ × ℤ) := (Finset.Icc (-1) 1) ×ˢ (Finset.Icc (-1) 1)

lemma box1_eq : box1 = {(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0),
    (1, 1)} := by decide

lemma notMem_box1 {x : ℤ × ℤ} (hx : x ∉ box1) : 2 ≤ |x.1| ∨ 2 ≤ |x.2| := by
  simp only [box1, Finset.mem_product, Finset.mem_Icc, not_and_or, not_le] at hx
  rcases hx with (h | h) | (h | h)
  · left; exact le_abs.2 (Or.inr (by omega))
  · left; exact le_abs.2 (Or.inl (by omega))
  · right; exact le_abs.2 (Or.inr (by omega))
  · right; exact le_abs.2 (Or.inl (by omega))

lemma box1_value : ∑ x ∈ box1, ((F4 x).re + 2 / 5 * (u x.1 * u x.2)) = 23 / 5 := by
  rw [box1_eq]
  simp [Finset.sum_insert, F4, u]
  norm_num [pow_succ, Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im,
    Complex.normSq_apply]

theorem G_four_re_pos : 0 < (Lg.G 4).re := by
  set S := (∑' n : ℕ, u n) + ∑' n : ℕ, u (-((n : ℤ) + 1))
  have hU : HasSum (fun x : ℤ × ℤ ↦ u x.1 * u x.2) (S * S) :=
    hasSum_u.mul hasSum_u (summable_mul_of_summable_norm
      (by simpa only [Real.norm_eq_abs] using hasSum_u.summable.abs)
      (by simpa only [Real.norm_eq_abs] using hasSum_u.summable.abs))
  have hc : HasSum (fun x : ℤ × ℤ ↦ -(2 / 5) * (u x.1 * u x.2) +
      (if x ∈ box1 then (F4 x).re + 2 / 5 * (u x.1 * u x.2) else 0))
      (-(2 / 5) * (S * S) + 23 / 5) := by
    refine (hU.mul_left _).add ?_
    have h : HasSum (fun x : ℤ × ℤ ↦ if x ∈ box1 then (F4 x).re + 2 / 5 * (u x.1 * u x.2) else 0)
        (∑ x ∈ box1, if x ∈ box1 then (F4 x).re + 2 / 5 * (u x.1 * u x.2) else 0) :=
      hasSum_sum_of_ne_finset_zero (fun x hx ↦ by simp [hx])
    rw [Finset.sum_ite_mem, Finset.inter_self, box1_value] at h
    exact h
  have hle := hasSum_le (fun x ↦ ?_) hc (Complex.hasSum_re hasSum_F4)
  · have h1 := S_le
    have h0 := S_nonneg
    nlinarith
  · by_cases hx : x ∈ box1
    · simp only [hx, ite_true]; linarith
    · simp only [hx, ite_false, add_zero]
      have hk := key_ineq x.1 x.2 (notMem_box1 hx)
      have h1 : -‖F4 x‖ ≤ (F4 x).re := by
        have := Complex.abs_re_le_norm (F4 x); rw [abs_le] at this; exact this.1
      have hn := norm_F4 x
      have hp : 0 < (x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2 := by
        rcases notMem_box1 hx with h | h
        · have : (2 : ℝ) ≤ |(x.1 : ℝ)| := by exact_mod_cast h
          nlinarith [sq_abs (x.1 : ℝ), sq_nonneg (x.2 : ℝ)]
        · have : (2 : ℝ) ≤ |(x.2 : ℝ)| := by exact_mod_cast h
          nlinarith [sq_abs (x.2 : ℝ), sq_nonneg (x.1 : ℝ)]
      have h2 : ‖F4 x‖ ≤ 2 / 5 * (u x.1 * u x.2) := by
        rw [hn, u, u, div_mul_div_comm, one_mul, mul_one_div, div_le_div_iff₀ (by positivity)
          (by positivity)]
        linarith
      linarith

lemma g₂_ne_zero : Lg.g₂ ≠ 0 := by
  intro h
  have : Lg.G 4 = 0 := by
    have := h; simp only [PeriodPair.g₂] at this
    exact (mul_eq_zero.1 this).resolve_left (by norm_num)
  have := G_four_re_pos
  rw [‹Lg.G 4 = 0›, Complex.zero_re] at this
  exact lt_irrefl _ this

/-! ### The curve `y² = x³ - x` -/

/-- A fixed scaling: `c² = g₂/4`, `v² = c`. -/
lemma exists_scale : ∃ c v : ℂ, c ≠ 0 ∧ v ≠ 0 ∧ c ^ 2 = Lg.g₂ / 4 ∧ v ^ 2 = c := by
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c ^ 2 = Lg.g₂ / 4 :=
    ⟨_, Complex.cpow_nat_inv_pow (Lg.g₂ / 4) (n := 2) (by norm_num)⟩
  obtain ⟨v, hv⟩ : ∃ v : ℂ, v ^ 2 = c := ⟨_, Complex.cpow_nat_inv_pow c (n := 2) (by norm_num)⟩
  have hc0 : c ≠ 0 := by
    rintro rfl; apply g₂_ne_zero; linear_combination -4 * hc
  refine ⟨c, v, hc0, ?_, hc, hv⟩
  rintro rfl; apply hc0; rw [← hv]; ring

/-- **`(℘/c, ℘'/(2 c v))` lies on `y² = x³ - x`** (as the Mathlib affine equation of the
curve `⟨0, 0, 0, -1, 0⟩`, i.e. Track B's `EK ℂ`). -/
theorem weierstrass_point_equation {c v : ℂ} (hc : c ≠ 0) (hv0 : v ≠ 0) (hc2 : c ^ 2 = Lg.g₂ / 4)
    (hv : v ^ 2 = c) (z : ℂ) (hz : z ∉ Lg.lattice) :
    (WeierstrassCurve.mk 0 0 0 (-1) 0 : WeierstrassCurve ℂ).toAffine.Equation
      (℘[Lg] z / c) (℘'[Lg] z / (2 * c * v)) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  have h := derivWeierstrassP_sq_Lg z hz
  have hg : Lg.g₂ = 4 * c ^ 2 := by rw [hc2]; ring
  rw [hg] at h
  have hy : (℘'[Lg] z / (2 * c * v)) ^ 2 = ℘'[Lg] z ^ 2 / (4 * c ^ 3) := by
    rw [div_pow, mul_pow, mul_pow, hv]; ring
  rw [hy, h]
  field_simp
  ring

end BSDTrackA.ZhaoW
