import BsdB.ZhaoCM

/-!
# The 2-adic valuations of `℘` at odd-order torsion points of `y² = x³ - x`

Track B, Zhao route.  The 2-adic input of Zhao's method (and of its extension by Nomoto,
arXiv 2207.10380, Lemma 3.1, citing Birch–Swinnerton-Dyer, *Notes on elliptic curves II*,
Lemma 5) consists of the valuations, at every point `(℘, ℘'/2) = (x, y)` of odd order,
`v₂(℘) = 0, v₂(℘ - 1) = v₂(℘ + 1) = 1/2, v₂(℘² - 1) = 1, v₂(℘² + 1) = 3/2,`
`v₂(℘² ∓ 2℘ - 1) = 7/4, v₂(℘') = 3/2`.
We prove all of them, for every field `K ∋ i` with `2 ≠ 0` and every nonarchimedean absolute
value with `|2| < 1` (written with integer powers: `|a|^k = |2|^l` means `v₂(a) = l/k`).
-/

namespace BsdB.Zhao

open WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type*} [Field K] [DecidableEq K]

lemma sq_inj_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {k : ℕ} (hk : k ≠ 0)
    (h : a ^ k = b ^ k) : a = b := (pow_left_inj₀ ha hb hk).mp h

/-- **Birch–Swinnerton-Dyer's Lemma 5 / Nomoto's Lemma 3.1, for all odd orders.** -/
theorem odd_order_valuations (v : AbsoluteValue K ℝ)
    (hv : ∀ a b, v (a + b) ≤ max (v a) (v b)) (h2 : v 2 < 1) (h20 : (2 : K) ≠ 0)
    {i : K} (hi : i ^ 2 = -1)
    {x y : K} (h : (EK K).Nonsingular x y) {m : ℕ} (hm : Odd m)
    (hP : m • (Point.some x y h : (EK K).Point) = 0) :
    v x = 1 ∧ v (x - 1) ^ 2 = v 2 ∧ v (x + 1) ^ 2 = v 2 ∧ v (x ^ 2 - 1) = v 2 ∧
      v (x ^ 2 + 1) ^ 2 = v 2 ^ 3 ∧ v (x ^ 2 - 2 * x - 1) ^ 4 = v 2 ^ 7 ∧
      v (x ^ 2 + 2 * x - 1) ^ 4 = v 2 ^ 7 ∧ v (2 * y) ^ 2 = v 2 ^ 3 := by
  set c := v 2 with hc
  have hc0 : 0 < c := v.pos h20
  have hi' : (-i) ^ 2 = -1 := by rw [neg_sq]; exact hi
  obtain ⟨hx0, hn, hper⟩ := periodic_of_odd_order hi h20 h hm hP
  have hvx : v x = 1 := av_eq_one_of_periodic v hv h2 hi hx0 hn hper
  have hA := av_sub_i_pow_four_of_odd_order hi v hv h2 h20 h hm hP
  have hB := av_sub_i_pow_four_of_odd_order hi' v hv h2 h20 h hm hP
  rw [sub_neg_eq_add] at hB
  -- `|x² + 1|² = |2|³`
  have h1 : v (x ^ 2 + 1) ^ 2 = c ^ 3 := by
    have e : x ^ 2 + 1 = (x - i) * (x + i) := by linear_combination hi
    apply sq_inj_nonneg (pow_nonneg (v.nonneg _) 2) (pow_nonneg hc0.le 3) (k := 2) two_ne_zero
    rw [e, map_mul]
    calc ((v (x - i) * v (x + i)) ^ 2) ^ 2 = v (x - i) ^ 4 * v (x + i) ^ 4 := by ring
      _ = (c ^ 3) ^ 2 := by rw [hA, hB]; ring
  have hlt : v (x ^ 2 + 1) < c := by
    apply lt_of_pow_lt_pow_left₀ 2 hc0.le
    rw [h1]
    have : c ^ 3 = c * c ^ 2 := by ring
    rw [this]
    exact mul_lt_of_lt_one_left (pow_pos hc0 2) h2
  have hv2x : v (2 * x) = c := by rw [map_mul, hvx, mul_one]
  -- `|x ∓ 1|² = |2|`
  have hm1 : v (x - 1) ^ 2 = c := by
    have e : (x - 1) ^ 2 = -(2 * x) + (x ^ 2 + 1) := by ring
    rw [← map_pow, e, av_add_eq_of_lt v hv (by rwa [AbsoluteValue.map_neg, hv2x]),
      AbsoluteValue.map_neg, hv2x]
  have hp1 : v (x + 1) ^ 2 = c := by
    have e : (x + 1) ^ 2 = 2 * x + (x ^ 2 + 1) := by ring
    rw [← map_pow, e, av_add_eq_of_lt v hv (by rwa [hv2x]), hv2x]
  have hsq1 : v (x ^ 2 - 1) = c := by
    have e : x ^ 2 - 1 = (x - 1) * (x + 1) := by ring
    apply sq_inj_nonneg (v.nonneg _) hc0.le (k := 2) two_ne_zero
    rw [e, map_mul, mul_pow, hm1, hp1]; ring
  -- the point `[1+i] P`, of odd order, has x-coordinate `φ(x)`
  set P : (EK K).Point := .some x y h with hPdef
  have hP0 : P ≠ 0 := by rw [hPdef]; exact Point.some_ne_zero h
  have hQm := psi_nsmul_eq_zero hi P hP
  have hQ0 := psi_ne_zero_of_odd hi hm P hP hP0
  have hQx := xc_psi_of_odd hi hm h20 P hP hP0
  obtain ⟨hφm, hφp⟩ : v (phi i x - i) ^ 4 = c ^ 3 ∧ v (phi i x + i) ^ 4 = c ^ 3 := by
    revert hQm hQ0 hQx
    rcases psi hi P with _ | ⟨x₁, y₁, h₁⟩
    · intro _ h0; exact absurd rfl h0
    · intro hQm _ hQx
      simp only [xc] at hQx
      rw [← hQx]
      refine ⟨av_sub_i_pow_four_of_odd_order hi v hv h2 h20 h₁ hm hQm, ?_⟩
      have := av_sub_i_pow_four_of_odd_order hi' v hv h2 h20 h₁ hm hQm
      rwa [sub_neg_eq_add] at this
  have hvi := av_i v hi
  have hm2 : v (x ^ 2 - 2 * x - 1) ^ 4 = c ^ 7 := by
    have e : x ^ 2 - 2 * x - 1 = (2 * x) * i * (phi i x + i) := by
      unfold phi; field_simp; linear_combination (x ^ 2 - 2 * x - 1) * hi
    rw [e, map_mul, map_mul, hv2x, hvi, mul_one, mul_pow, hφp]; ring
  have hp2 : v (x ^ 2 + 2 * x - 1) ^ 4 = c ^ 7 := by
    have e : x ^ 2 + 2 * x - 1 = (2 * x) * i * (phi i x - i) := by
      unfold phi; field_simp; linear_combination (x ^ 2 + 2 * x - 1) * hi
    rw [e, map_mul, map_mul, hv2x, hvi, mul_one, mul_pow, hφm]; ring
  have hy : v (2 * y) ^ 2 = c ^ 3 := by
    have he := Wi_equation.mp h.1
    have e : (2 * y) ^ 2 = 2 * 2 * x * (x ^ 2 - 1) := by linear_combination 4 * he
    rw [← map_pow, e, map_mul, map_mul, map_mul, hvx, hsq1]; ring
  exact ⟨hvx, hm1, hp1, hsq1, h1, hm2, hp2, hy⟩

end BsdB.Zhao
