import BsdB.ZhaoCancel

/-!
# Nonvanishing of the twisted torsion sum for `y² = x³ - x`  (Track B)

Let `m ≡ 3 (mod 8)`.  If the roots of `ψ̃_m` (the x-coordinates of the nonzero `m`-torsion up to
sign) are split as `M + N + (-N)` (the class `N + (-N)` being closed under `x ↦ -x`, which is
the action of `[i]`), and every root satisfies Zhao's 2-adic estimate `|x - i|⁴ = |2|³`, then
`∑_M 1/(x²+1) - ∑_{N + (-N)} 1/(x²+1)` is a 2-adic unit; in particular it is nonzero.

Numerically (methods-log B33), for a prime `p ≡ 3 (mod 8)` and the quadratic character
`χ(u) = (8 N(pu) / p)` on `E[p]`, `L(E_p, 1)/Ω_p = (1/(2√p)) ∑_{u ≠ 0} χ(u)/(x(u)²+1)`, and the
two character classes give exactly such a splitting.
-/

namespace BsdB.Zhao
open Polynomial
variable {K : Type*} [Field K]

/-- **Trivial-character sum, symmetric form**: `∑_{ψ̃_m(x)=0} 1/(x²+1) = m · ⌊(m+1)/4⌋`. -/
theorem sum_roots_inv_sq_add_one {i : K} (hi : i ^ 2 = -1) (h2 : (2 : K) ≠ 0) {m : ℕ}
    (hm : Odd m) (hs : ((Wi K).preΨ' m).Splits) :
    (((Wi K).preΨ' m).roots.map fun z ↦ 1 / (z ^ 2 + 1)).sum =
      (m : K) * (((m + 1) / 4 : ℕ) : K) := by
  have hi' : (-i) ^ 2 = -1 := by rw [neg_sq, hi]
  have hi0 : i ≠ 0 := by rintro rfl; norm_num at hi
  have h0 := preΨ'_eval_i_ne_zero_of_odd hi h2 hm
  have h0' := preΨ'_eval_i_ne_zero_of_odd hi' h2 hm
  have key : ∀ z ∈ ((Wi K).preΨ' m).roots,
      1 / (z ^ 2 + 1) = (1 / (2 * i)) * (1 / (z - i) - 1 / (z - -i)) := by
    intro z hz
    have hz0 := (mem_roots'.mp hz).2
    have e1 : z - i ≠ 0 := fun h ↦ h0 (by rw [← sub_eq_zero.mp h]; exact hz0)
    have e2 : z - -i ≠ 0 := fun h ↦ h0' (by rw [← sub_eq_zero.mp h]; exact hz0)
    have e3 : z ^ 2 + 1 = (z - i) * (z - -i) := by linear_combination hi
    rw [e3]; field_simp; ring
  rw [Multiset.map_congr rfl key, Multiset.sum_map_mul_left, Multiset.sum_map_sub,
    sum_roots_inv_sub_i hi h2 hm hs, sum_roots_inv_sub_i hi' h2 hm hs]
  field_simp; ring

/-- Nonarchimedean bound for a multiset sum. -/
lemma av_multiset_sum_le (v : AbsoluteValue K ℝ) (hv : ∀ a b, v (a + b) ≤ max (v a) (v b))
    {c : ℝ} (hc : 0 ≤ c) (s : Multiset K) (h : ∀ x ∈ s, v x ≤ c) : v s.sum ≤ c := by
  induction s using Multiset.induction with
  | empty => simpa using hc
  | cons a s ih =>
    rw [Multiset.sum_cons]
    exact (hv _ _).trans (max_le (h a (Multiset.mem_cons_self _ _))
      (ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)))

/-- Each term `1/(x²+1)` is 2-adically large: `(|4| · |1/(x²+1)|)² = |2|`. -/
lemma av_four_inv_sq_add_one (v : AbsoluteValue K ℝ) (hv : ∀ a b, v (a + b) ≤ max (v a) (v b))
    (h2 : v 2 < 1) (h20 : (2 : K) ≠ 0) {i : K} (hi : i ^ 2 = -1) {x : K}
    (hx : v (x - i) ^ 4 = v 2 ^ 3) : (v 4 * v (1 / (x ^ 2 + 1))) ^ 2 = v 2 := by
  have hv2 : 0 < v 2 := v.pos h20
  have hlt : v (2 * i) < v (x - i) := by
    rw [map_mul, av_i v hi, mul_one]
    by_contra hle
    push Not at hle
    have : v (x - i) ^ 4 ≤ v 2 ^ 4 := pow_le_pow_left₀ (v.nonneg _) hle 4
    rw [hx] at this
    have : v 2 ^ 4 < v 2 ^ 3 := pow_lt_pow_right_of_lt_one₀ hv2 h2 (by norm_num)
    linarith
  have hplus : v (x + i) = v (x - i) := by
    rw [show x + i = (x - i) + 2 * i by ring]; exact av_add_eq_of_lt v hv hlt
  have hsq : v (x ^ 2 + 1) = v (x - i) ^ 2 := by
    rw [show x ^ 2 + 1 = (x - i) * (x + i) by linear_combination hi, map_mul, hplus, sq]
  have hne : v (x - i) ≠ 0 := by
    intro h; rw [h] at hx; have := pow_pos hv2 3; rw [← hx] at this; norm_num at this
  have h4 : v (4 : K) = v 2 ^ 2 := by rw [← map_pow]; norm_num
  rw [map_div₀, map_one, hsq, h4]
  field_simp
  linear_combination -hx

/-- **The twisted sum is a 2-adic unit.**  For `m ≡ 3 (mod 8)`, if the roots of `ψ̃_m` split as
`M + N + (-N)` and all satisfy `|x - i|⁴ = |2|³`, then
`|∑_M 1/(x²+1) - ∑_{N+(-N)} 1/(x²+1)| = 1`. -/
theorem av_twisted_sum_eq_one (v : AbsoluteValue K ℝ) (hv : ∀ a b, v (a + b) ≤ max (v a) (v b))
    (h2 : v 2 < 1) (h20 : (2 : K) ≠ 0) {i : K} (hi : i ^ 2 = -1) {m : ℕ} (hm : m % 8 = 3)
    (hs : ((Wi K).preΨ' m).Splits) (M N : Multiset K)
    (hMN : ((Wi K).preΨ' m).roots = M + N + N.map Neg.neg)
    (hval : ∀ x ∈ ((Wi K).preΨ' m).roots, v (x - i) ^ 4 = v 2 ^ 3) :
    v ((M.map fun z ↦ 1 / (z ^ 2 + 1)).sum -
      ((N + N.map Neg.neg).map fun z ↦ 1 / (z ^ 2 + 1)).sum) = 1 := by
  set h : K → K := fun z ↦ 1 / (z ^ 2 + 1) with hh
  have hodd : Odd m := ⟨m / 2, by omega⟩
  have hS := sum_roots_inv_sq_add_one hi h20 hodd hs
  rw [hMN] at hS
  have hneg : ((N.map Neg.neg).map h) = N.map h := by
    rw [Multiset.map_map]; congr 1; funext z; simp [hh]
  simp only [Multiset.map_add, Multiset.sum_add] at hS ⊢
  rw [hneg] at hS ⊢
  have hD : (M.map h).sum - ((N.map h).sum + (N.map h).sum) =
      (m : K) * (((m + 1) / 4 : ℕ) : K) + -(4 * (N.map h).sum) := by
    rw [← hS]; ring
  rw [hD]
  have hunit : v ((m : K) * (((m + 1) / 4 : ℕ) : K)) = 1 := by
    obtain ⟨k, hk⟩ : ∃ k, m * ((m + 1) / 4) = 2 * k + 1 := by
      have h1 : (m + 1) / 4 % 2 = 1 := by omega
      have h3 : (m * ((m + 1) / 4)) % 2 = 1 := by
        rw [Nat.mul_mod, h1, show m % 2 = 1 by omega]
      exact ⟨m * ((m + 1) / 4) / 2, by omega⟩
    have e : ((m : K) * (((m + 1) / 4 : ℕ) : K)) = ((2 * (k : ℤ) + 1 : ℤ) : K) := by
      rw [← Nat.cast_mul, hk]; push_cast; ring
    rw [e]; exact av_odd_intCast v hv h2 _
  rw [av_add_eq_of_lt v hv, hunit]
  rw [AbsoluteValue.map_neg, hunit, map_mul]
  -- `|4 ∑_N h| < 1`
  have hb : ∀ x ∈ N, v 4 * v (h x) < 1 := by
    intro x hx
    have hxr : x ∈ ((Wi K).preΨ' m).roots := by
      rw [hMN]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hx)))
    have e := av_four_inv_sq_add_one v hv h2 h20 hi (hval x hxr)
    have hnn : 0 ≤ v 4 * v (h x) := mul_nonneg (v.nonneg _) (v.nonneg _)
    nlinarith
  have hv4 : 0 < v (4 : K) := v.pos (by
    rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h20 h20)
  rcases N.empty_or_exists_mem with rfl | ⟨x0, hx0⟩
  · simp
  · -- bound by the maximum over `N`
    obtain ⟨c, hcN, hcmax⟩ : ∃ c ∈ N, ∀ x ∈ N, v (h x) ≤ v (h c) := by
      classical
      exact N.toFinset.exists_max_image (fun x ↦ v (h x))
        ⟨x0, Multiset.mem_toFinset.mpr hx0⟩ |>.imp fun c ⟨hc, hm⟩ ↦
          ⟨Multiset.mem_toFinset.mp hc, fun x hx ↦ hm x (Multiset.mem_toFinset.mpr hx)⟩
    have hle := av_multiset_sum_le v hv (v.nonneg (h c)) (N.map h) (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
      exact hcmax x hx)
    calc v 4 * v (N.map h).sum ≤ v 4 * v (h c) := mul_le_mul_of_nonneg_left hle hv4.le
      _ < 1 := hb c hcN

/-- **Corollary**: the twisted sum is nonzero. -/
theorem twisted_sum_ne_zero (v : AbsoluteValue K ℝ) (hv : ∀ a b, v (a + b) ≤ max (v a) (v b))
    (h2 : v 2 < 1) (h20 : (2 : K) ≠ 0) {i : K} (hi : i ^ 2 = -1) {m : ℕ} (hm : m % 8 = 3)
    (hs : ((Wi K).preΨ' m).Splits) (M N : Multiset K)
    (hMN : ((Wi K).preΨ' m).roots = M + N + N.map Neg.neg)
    (hval : ∀ x ∈ ((Wi K).preΨ' m).roots, v (x - i) ^ 4 = v 2 ^ 3) :
    (M.map fun z ↦ 1 / (z ^ 2 + 1)).sum -
      ((N + N.map Neg.neg).map fun z ↦ 1 / (z ^ 2 + 1)).sum ≠ 0 := by
  intro h0
  have := av_twisted_sum_eq_one v hv h2 h20 hi hm hs M N hMN hval
  rw [h0, map_zero] at this; norm_num at this

end BsdB.Zhao
