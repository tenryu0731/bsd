import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic

/-!
# A single-slope Newton polygon lemma for nonarchimedean absolute values

Track B, Zhao route (2-adic half).  If a polynomial `∑ a_j t^j` of degree `n` has
`|a_n| = 1`, `|a_0| = s^n` and `|a_j| ≤ s^(n-j)` for all `j`, then every root `t`
satisfies `|t| = s`.  This is the statement "the Newton polygon has a single slope".
-/

open Finset

namespace BsdB.Zhao

variable {K : Type*} [Field K]

/-- Ultrametric bound for finite sums, strict version. -/
lemma av_sum_lt (v : AbsoluteValue K ℝ) (hv : ∀ a b, v (a + b) ≤ max (v a) (v b))
    {ι : Type*} (S : Finset ι) (f : ι → K) {M : ℝ} (hM : 0 < M)
    (h : ∀ j ∈ S, v (f j) < M) : v (∑ j ∈ S, f j) < M := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hM
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (hv _ _) (max_lt (h a (Finset.mem_insert_self a S))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- Single-slope Newton polygon lemma. -/
theorem av_root_eq_of_slope (v : AbsoluteValue K ℝ) (hv : ∀ a b, v (a + b) ≤ max (v a) (v b))
    (n : ℕ) (a : ℕ → K) (s : ℝ) (hs : 0 ≤ s)
    (han : v (a n) = 1) (ha0 : v (a 0) = s ^ n)
    (haj : ∀ j ≤ n, v (a j) ≤ s ^ (n - j))
    (t : K) (ht : ∑ j ∈ range (n + 1), a j * t ^ j = 0) : v t = s := by
  set r := v t with hr
  have hr0 : 0 ≤ r := v.nonneg t
  rcases lt_trichotomy r s with h | h | h
  · -- the constant term dominates
    exfalso
    have hspos : 0 < s := lt_of_le_of_lt hr0 h
    rw [Finset.sum_range_succ', add_eq_zero_iff_neg_eq] at ht
    have key : v (∑ j ∈ range n, a (j + 1) * t ^ (j + 1)) < s ^ n := by
      apply av_sum_lt v hv _ _ (pow_pos hspos n)
      intro j hj
      have hj : j < n := Finset.mem_range.mp hj
      rw [map_mul, map_pow]
      calc v (a (j + 1)) * r ^ (j + 1) ≤ s ^ (n - (j + 1)) * r ^ (j + 1) :=
            mul_le_mul_of_nonneg_right (haj _ hj) (pow_nonneg hr0 _)
        _ < s ^ (n - (j + 1)) * s ^ (j + 1) :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h hr0 (Nat.succ_ne_zero j))
              (pow_pos hspos _)
        _ = s ^ n := by rw [← pow_add]; congr 1; omega
    have : v (a 0 * t ^ 0) = s ^ n := by simp [ha0]
    rw [← ht, AbsoluteValue.map_neg] at this
    linarith
  · exact h
  · -- the leading term dominates
    exfalso
    have hrpos : 0 < r := lt_of_le_of_lt hs h
    rw [Finset.sum_range_succ, add_eq_zero_iff_eq_neg'] at ht
    have key : v (∑ j ∈ range n, a j * t ^ j) < r ^ n := by
      apply av_sum_lt v hv _ _ (pow_pos hrpos n)
      intro j hj
      have hj : j < n := Finset.mem_range.mp hj
      rw [map_mul, map_pow]
      calc v (a j) * r ^ j ≤ s ^ (n - j) * r ^ j :=
            mul_le_mul_of_nonneg_right (haj _ hj.le) (pow_nonneg hr0 _)
        _ < r ^ (n - j) * r ^ j :=
            mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h hs (by omega)) (pow_pos hrpos _)
        _ = r ^ n := by rw [← pow_add]; congr 1; omega
    have : v (a n * t ^ n) = r ^ n := by rw [map_mul, map_pow, han, one_mul]
    rw [ht, AbsoluteValue.map_neg] at this
    linarith

end BsdB.Zhao
