import BsdB.ZhaoThree
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.FieldSimp

/-!
# Zhao's 2-adic lemma for all periodic points of the `[1+i]`-map

Track B, Zhao route.  On `y² = x³ - x` the complex multiplication `[1+i] = 1 + [i]`, with
`[i](x, y) = (-x, iy)`, acts on x-coordinates by `φ(x) = -i (x² - 1) / (2x)`.  The x-coordinates
of the points of odd order are periodic for `φ` (because `[1+i]` permutes them).  We prove,
for every field `K ∋ i` and every nonarchimedean absolute value with `|2| < 1`:

* `av_eq_one_of_periodic`: a nonzero periodic point `x` of `φ` has `|x| = 1`
  (if `|x| ≠ 1`, then `|φ^k(x)|` grows strictly, which is impossible on a cycle);
* `av_sub_i_pow_four_of_periodic`: it satisfies `|x - i|⁴ = |2|³`, i.e. `v₂(x - i) = 3/4`.
  This is the key 2-adic input of Zhao's method, now for all odd orders at once.
-/

namespace BsdB.Zhao

variable {K : Type*} [Field K]

/-- The action of `[1+i]` on x-coordinates of `y² = x³ - x`. -/
def phi (i x : K) : K := -i * (x ^ 2 - 1) / (2 * x)

lemma phi_zero (i : K) : phi i 0 = 0 := by simp [phi]

lemma phi_sub_one {i x : K} (hi : i ^ 2 = -1) (h2 : (2 : K) ≠ 0) (hx : x ≠ 0) :
    phi i x - 1 = -i * (x - i) ^ 2 / (2 * x) := by
  unfold phi
  field_simp
  linear_combination (i - 2 * x) * hi

lemma phi_iterate_zero (i : K) (k : ℕ) : (phi i)^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, phi_zero]

variable (v : AbsoluteValue K ℝ) (hv : ∀ a b, v (a + b) ≤ max (v a) (v b)) (h2 : v 2 < 1)
include hv h2

/-- If `|x| > 1`, then `|φ(x)| > |x|`. -/
lemma av_phi_gt_of_gt {i : K} (hi : i ^ 2 = -1) (h20 : (2 : K) ≠ 0) {x : K} (hx : 1 < v x) :
    v x < v (phi i x) := by
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
  have hc : 0 < v 2 := v.pos h20
  have hsq : v (x ^ 2 - 1) = v x ^ 2 := by
    rw [sub_eq_add_neg, av_add_eq_of_lt v hv, map_pow]
    rw [AbsoluteValue.map_neg, map_one, map_pow]; nlinarith
  have hvx : 0 < v x := by linarith
  unfold phi
  rw [map_div₀, map_mul, map_mul, AbsoluteValue.map_neg, av_i v hi, hsq, one_mul,
    lt_div_iff₀ (mul_pos hc hvx)]
  nlinarith [mul_pos (pow_pos hvx 2) (sub_pos.mpr h2)]

/-- If `0 < |x| < 1`, then `|φ(x)| > 1`. -/
lemma av_phi_gt_one_of_lt {i : K} (hi : i ^ 2 = -1) (h20 : (2 : K) ≠ 0) {x : K} (hx0 : x ≠ 0)
    (hx : v x < 1) : 1 < v (phi i x) := by
  have hc : 0 < v 2 := v.pos h20
  have hvx : 0 < v x := v.pos hx0
  have hsq : v (x ^ 2 - 1) = 1 := by
    rw [sub_eq_neg_add, av_add_eq_of_lt v hv] <;> rw [AbsoluteValue.map_neg, map_one]
    rw [map_pow]; nlinarith
  unfold phi
  rw [map_div₀, map_mul, map_mul, AbsoluteValue.map_neg, av_i v hi, hsq, one_mul,
    lt_div_iff₀ (mul_pos hc hvx), one_mul]
  nlinarith

omit hv h2 in
lemma iterate_ne_zero_of_periodic {i x : K} (hx0 : x ≠ 0) {n : ℕ} (hn : 0 < n) (hper : (phi i)^[n] x = x)
    (k : ℕ) : (phi i)^[k] x ≠ 0 := by
  intro hk
  -- `φ^[k n] x = x`, and `φ^[k n] x = φ^[k n - k] 0 = 0` once `k ≤ k n`
  have hkn : (phi i)^[n * k] x = x := by
    rw [Function.iterate_mul]; exact Function.iterate_fixed hper k
  have : (phi i)^[n * k] x = 0 := by
    obtain ⟨d, hd⟩ : ∃ d, n * k = d + k := ⟨n * k - k, by
      have : k ≤ n * k := Nat.le_mul_of_pos_left k hn
      omega⟩
    rw [hd, Function.iterate_add_apply, hk, phi_iterate_zero]
  exact hx0 (hkn ▸ this)

omit hv h2 in
lemma two_ne_zero_of_periodic {i x : K} (hx0 : x ≠ 0) {n : ℕ} (hn : 0 < n)
    (hper : (phi i)^[n] x = x) : (2 : K) ≠ 0 := by
  intro h
  apply iterate_ne_zero_of_periodic hx0 hn hper 1
  simp [phi, h]

omit hv h2 in
lemma periodic_phi {i x : K} {n : ℕ} (hper : (phi i)^[n] x = x) :
    (phi i)^[n] (phi i x) = phi i x := by
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hper]

lemma not_periodic_of_gt {i : K} (hi : i ^ 2 = -1) {y : K} (hy : 1 < v y) {n : ℕ} (hn : 0 < n)
    (hper : (phi i)^[n] y = y) : False := by
  have hy0 : y ≠ 0 := by rintro rfl; norm_num at hy
  have h20 := two_ne_zero_of_periodic hy0 hn hper
  have key : ∀ k, v y < v ((phi i)^[k + 1] y) := by
    intro k
    induction k with
    | zero => simpa using av_phi_gt_of_gt v hv h2 hi h20 hy
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (av_phi_gt_of_gt v hv h2 hi h20 (hy.trans ih))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have := key m
  rw [hper] at this
  exact lt_irrefl _ this

/-- A nonzero periodic point of `φ` is a unit: `|x| = 1`. -/
theorem av_eq_one_of_periodic {i : K} (hi : i ^ 2 = -1) {x : K} (hx0 : x ≠ 0) {n : ℕ}
    (hn : 0 < n) (hper : (phi i)^[n] x = x) : v x = 1 := by
  have h20 := two_ne_zero_of_periodic hx0 hn hper
  rcases lt_trichotomy (v x) 1 with h | h | h
  · exfalso
    have hy0 : phi i x ≠ 0 := by
      simpa using iterate_ne_zero_of_periodic hx0 hn hper 1
    exact not_periodic_of_gt v hv h2 hi (av_phi_gt_one_of_lt v hv h2 hi h20 hx0 h) hn
      (periodic_phi hper)
  · exact h
  · exact (not_periodic_of_gt v hv h2 hi h hn hper).elim

/-- **Zhao's lemma for all periodic points of `[1+i]`**: if `x ≠ 0` is periodic for `φ`, then
`|x - i|⁴ = |2|³` for every nonarchimedean absolute value over 2. -/
theorem av_sub_i_pow_four_of_periodic {i : K} (hi : i ^ 2 = -1) {x : K} (hx0 : x ≠ 0) {n : ℕ}
    (hn : 0 < n) (hper : (phi i)^[n] x = x) : v (x - i) ^ 4 = v 2 ^ 3 := by
  have h20 := two_ne_zero_of_periodic hx0 hn hper
  set c := v 2 with hc
  have hc0 : 0 < c := v.pos h20
  set x' := phi i x with hx'
  have hx'0 : x' ≠ 0 := by simpa using iterate_ne_zero_of_periodic hx0 hn hper 1
  have hper' := periodic_phi hper
  have hper'' := periodic_phi hper'
  have hx''0 : phi i x' ≠ 0 := by simpa using iterate_ne_zero_of_periodic hx'0 hn hper' 1
  have hvx := av_eq_one_of_periodic v hv h2 hi hx0 hn hper
  have hvx' := av_eq_one_of_periodic v hv h2 hi hx'0 hn hper'
  have hvx'' := av_eq_one_of_periodic v hv h2 hi hx''0 hn hper''
  -- `|x' - 1| |x' + 1| = |2|`
  have hprod : v (x' - 1) * v (x' + 1) = c := by
    have e : phi i x' = -i * ((x' - 1) * (x' + 1)) / (2 * x') := by unfold phi; ring_nf
    rw [e, map_div₀, map_mul, map_mul, map_mul, AbsoluteValue.map_neg, av_i v hi, hvx',
      one_mul, mul_one, div_eq_one_iff_eq hc0.ne'] at hvx''
    exact hvx''
  -- hence `|x' - 1|² = |2|`
  have ha : v (x' - 1) ^ 2 = c := by
    set a := v (x' - 1)
    have hplus : x' + 1 = (x' - 1) + 2 := by ring
    rcases lt_trichotomy a c with h | h | h
    · exfalso
      have hb : v (x' + 1) = c := by
        rw [hplus, add_comm, av_add_eq_of_lt v hv h]
      rw [hb] at hprod
      have : a = 1 := by
        have := mul_right_cancel₀ hc0.ne' (hprod.trans (one_mul c).symm)
        exact this
      linarith
    · exfalso
      have hb : v (x' + 1) ≤ c := by
        rw [hplus]; exact (hv _ _).trans (max_le h.le le_rfl)
      have : a * v (x' + 1) ≤ c * c := mul_le_mul h.le hb (v.nonneg _) hc0.le
      nlinarith
    · have hb : v (x' + 1) = a := by rw [hplus, av_add_eq_of_lt v hv h]
      rw [hb] at hprod
      rw [sq]; exact hprod
  -- `x' - 1 = -i (x - i)² / (2x)`
  have hsub := phi_sub_one hi h20 hx0
  rw [← hx'] at hsub
  have hval : v (x' - 1) = v (x - i) ^ 2 / c := by
    rw [hsub, map_div₀, map_mul, map_mul, map_pow, AbsoluteValue.map_neg, av_i v hi, hvx,
      one_mul, mul_one]
  rw [hval, div_pow, div_eq_iff (by positivity)] at ha
  have : v (x - i) ^ 4 = (v (x - i) ^ 2) ^ 2 := by ring
  rw [this, ha]; ring

end BsdB.Zhao
