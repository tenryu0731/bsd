import BSDTrackA.FamilyNum
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# `L(y² = x³ - 121x, 1) ≠ 0` and the rank part of BSD for `y² = x³ - 121x`

A rational certificate: `∫_1^∞ Re G ≥ Σ_{v ∈ box 10} (lower bound of a(v) e^{-βN}/(βN)) - tail`,
checked by `decide +kernel`.
-/

open Real Set MeasureTheory

set_option linter.constructorNameAsVariable false

namespace BSDTrackA.Family

open CM32

/-- Legendre symbol mod 11 as a table. -/
def jt11 (k : ℤ) : ℤ :=
  if k % 11 = 0 then 0 else
    if k % 11 = 1 ∨ k % 11 = 3 ∨ k % 11 = 4 ∨ k % 11 = 5 ∨ k % 11 = 9 then 1 else -1

lemma jacobi_eleven (k : ℤ) : jacobiSym k 11 = jt11 k := by
  rw [jacobiSym.mod_left, jt11]
  have h0 : 0 ≤ k % 11 := Int.emod_nonneg _ (by norm_num)
  have h1 : k % 11 < 11 := Int.emod_lt_of_pos _ (by norm_num)
  push_cast
  generalize k % 11 = r at *
  interval_cases r <;> norm_num

/-- Computable coefficients. -/
def a11 (v : ℤ × ℤ) : ℤ := aco v * jt11 (nrm v)

lemma acon_eleven (v : ℤ × ℤ) : acon 11 v = a11 v := by
  simp only [acon, a11]
  rw [jacobi_eleven]

lemma a11_zero_or (v : ℤ × ℤ) : a11 v = 0 ∨ 0 < nrm v := by
  rw [← acon_eleven]; exact acon_eq_zero_or_nrm_pos 11 v

set_option maxRecDepth 100000 in
theorem certificate_eleven :
    (0 : ℚ) < ∑ v ∈ box 10, Lq' (a11 v) (nrm v) (4519731 / 5000000) (9039573 / 10000000)
      (201949 / 2000000) (1009747 / 10000000) -
      (10 / 27) ^ 9 * ((1 + 2 * (1 / 40)) ^ 2 / (2 * (1 / 40) ^ 2)) *
        (1 + (1 + 2 * (1 / 40)) / (1 / 40)) / ((201949 / 2000000) * 121) := by
  decide +kernel

theorem integral_pos_eleven (hsq : Squarefree 11) (hn : Odd 11) :
    0 < ∫ x in Ioi 1, (Gn 11 x).re := by
  set β := 2 * π / cN 11 with hβdef
  have hπ1 := Real.pi_gt_d6
  have hπ2 := Real.pi_lt_d6
  have hs1 : (5656854 / 1000000 : ℝ) < √32 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : √32 < 5656855 / 1000000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hβl : (((201949 / 2000000 : ℚ)) : ℝ) ≤ β := by
    rw [hβdef, cN, le_div_iff₀ (by positivity)]; push_cast; nlinarith
  have hβh : β ≤ (((1009747 / 10000000 : ℚ)) : ℝ) := by
    rw [hβdef, cN, div_le_iff₀ (by positivity)]; push_cast; nlinarith
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num) hβl
  have hrl : (((4519731 / 5000000 : ℚ)) : ℝ) ≤ rexp (-β) := by
    have h := (exp_neg_bounds (c := (((1009747 / 10000000 : ℚ)) : ℝ)) (by norm_num)
      (by norm_num)).1
    have hm : rexp (-(((1009747 / 10000000 : ℚ)) : ℝ)) ≤ rexp (-β) :=
      Real.exp_le_exp.2 (by linarith)
    refine le_trans ?_ (h.trans hm); norm_num
  have hrh : rexp (-β) ≤ (((9039573 / 10000000 : ℚ)) : ℝ) := by
    have h := (exp_neg_bounds (c := (((201949 / 2000000 : ℚ)) : ℝ)) (by norm_num)
      (by norm_num)).2
    have hm : rexp (-β) ≤ rexp (-(((201949 / 2000000 : ℚ)) : ℝ)) :=
      Real.exp_le_exp.2 (by linarith)
    refine hm.trans (h.trans ?_); norm_num
  obtain ⟨T, hT, hTle⟩ := tail_le (β := β) 10 (γ := 1 / 40) (δ := β - 1 / 40) (by norm_num)
    (by push_cast at hβl; linarith) (by ring)
  have hexp : rexp (-((β - 1 / 40) * (((10 : ℕ) : ℝ) + 1) ^ 2)) ≤ (10 / 27) ^ 9 := by
    refine le_trans (Real.exp_le_exp.2 ?_) (exp_neg_nat_le 9)
    push_cast at hβl ⊢; nlinarith
  have hT0 : 0 ≤ T := hT.nonneg fun v ↦ by unfold tau; split_ifs <;> positivity
  have hL := integral_lower (a := fun v ↦ (acon 11 v : ℝ)) (g := fun x ↦ (Gn 11 x).re) hβ0 10
    (fun v ↦ abs_acon_le 11 v)
    (fun v ↦ (acon_eq_zero_or_nrm_pos 11 v).imp (fun h ↦ by simp [h])
      (fun h ↦ by rw [nR_eq]; exact_mod_cast h))
    (fun x hx ↦ hasSum_Gn_re (by norm_num) (by linarith))
    ((integrableOn_Gn_re hsq hn).mono_set (Ioi_subset_Ioi zero_le_one)) hT
  have hS : ∑ v ∈ box 10, ((Lq' (a11 v) (nrm v) (4519731 / 5000000) (9039573 / 10000000)
      (201949 / 2000000) (1009747 / 10000000) : ℚ) : ℝ) ≤
      ∑ v ∈ box 10, (acon 11 v : ℝ) * (rexp (-(β * nR v)) / (β * nR v)) := by
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [nR_eq, acon_eleven]
    exact term_ge (a11_zero_or v) (by norm_num) hβl hβh (by norm_num) hrl hrh
  have hTq : T / (β * (((10 : ℕ) : ℝ) + 1) ^ 2) ≤
      (((10 / 27) ^ 9 * ((1 + 2 * (1 / 40)) ^ 2 / (2 * (1 / 40) ^ 2)) *
        (1 + (1 + 2 * (1 / 40)) / (1 / 40)) / ((201949 / 2000000) * 121) : ℚ) : ℝ) := by
    have hC : T ≤ (10 / 27) ^ 9 * ((1 + 2 * (1 / 40 : ℝ)) ^ 2 / (2 * (1 / 40) ^ 2)) *
        (1 + (1 + 2 * (1 / 40 : ℝ)) / (1 / 40)) := by
      refine hTle.trans ?_
      gcongr
    push_cast at hβl ⊢
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (201949 / 2000000 : ℝ) * 121 ≤ β * (10 + 1) ^ 2 := by nlinarith
    calc T * ((201949 / 2000000 : ℝ) * 121) ≤ T * (β * (10 + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left this hT0
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right hC (by positivity)
  have hcert := certificate_eleven
  have hcertR : (0 : ℝ) < ∑ v ∈ box 10, ((Lq' (a11 v) (nrm v) (4519731 / 5000000)
      (9039573 / 10000000) (201949 / 2000000) (1009747 / 10000000) : ℚ) : ℝ) -
      (((10 / 27) ^ 9 * ((1 + 2 * (1 / 40)) ^ 2 / (2 * (1 / 40) ^ 2)) *
        (1 + (1 + 2 * (1 / 40)) / (1 / 40)) / ((201949 / 2000000) * 121) : ℚ) : ℝ) := by
    rw [← Rat.cast_sum, ← Rat.cast_sub]; exact_mod_cast hcert
  linarith

theorem Ln_eleven_one_ne_zero (hsq : Squarefree 11) (hn : Odd 11) : Ln 11 hsq hn 1 ≠ 0 := by
  refine Ln_one_ne_zero_of_integral hsq hn ?_ (integral_pos_eleven hsq hn)
  rw [εn, jacobiSym.at_two (by decide)]
  have h1 : ZMod.χ₄ ((11 : ℕ) : ZMod 4) = -1 := by decide
  have h2 : ZMod.χ₈ ((11 : ℕ) : ZMod 8) = -1 := by decide
  rw [h1, h2]; norm_num

end BSDTrackA.Family

namespace BSDTrackA

/-- **The rank part of BSD for `y² = x³ - 121x`** (conductor `3872`, rank `0`). Unconditional. -/
theorem bsdRank_ECN_eleven : BSDRank (BsdB.ECN 11) :=
  (bsdRank_ECN_iff (p := 11) (by decide : Nat.Prime 11) (by norm_num)).2 (Family.Ln_eleven_one_ne_zero _ _)

end BSDTrackA
