import BsdExp.Conjectures
import BsdB.ParityEven
import BsdB.MonskyBSD
import BsdB.RightTriangle

/-!
# The parity conjecture implies the congruent number conjecture for `n ≡ 5, 6, 7 (mod 8)`

`congruent567_of_parity`: **assuming the parity conjecture** `[AS-02] Conj.Parity`, every
squarefree `n ≡ 5, 6, 7 (mod 8)` is a congruent number (`[AS-03] Conj.CongruentNumber567`).

The proof uses, unconditionally, Track B's functional-equation parity of the analytic rank of
`E_n : y² = x³ - n²x` (`OrderParity.ECN_order_even_or_odd`, `ParityEven.ECN_even_order_even_iff`:
the order of vanishing at `s = 1` is odd exactly in these classes). Parity then makes the rank
odd, hence positive; a point with `y ≠ 0` gives the triangle
`a = |(x² - n²)/y|, b = |2nx/y|, c = (x² + n²)/y`.

Only the parity conjecture for the curves `E_n` is used. The implication is classical
(folklore since Tunnell); what is new here is the formal proof with the analytic side proved.
-/

open WeierstrassCurve BSDTrackA

namespace BsdExp.CongruentParity

/-- Sanity check of `IsCongruent`: `6` is congruent (the `3, 4, 5` triangle). -/
theorem isCongruent_six : Conj.IsCongruent 6 :=
  ⟨3, 4, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Sanity check of `IsCongruent`: `1` is not congruent (Fermat, `BsdB.one_not_congruent`). -/
theorem not_isCongruent_one : ¬ Conj.IsCongruent 1 := by
  rintro ⟨a, b, c, -, -, h1, h2⟩
  exact BsdB.one_not_congruent ⟨a, b, c, h1, by exact_mod_cast h2⟩

/-- Two entire functions continuing the same L-series agree (identity theorem). -/
lemma eq_of_continuations {W : WeierstrassCurve ℚ} {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hfL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    (hgL : ∀ s : ℂ, 3 / 2 < s.re → W.LSeries s = g s) : f = g := by
  have hev : f =ᶠ[nhds (2 : ℂ)] g := by
    have : {s : ℂ | 3 / 2 < s.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [this] with s hs
    rw [hfL s hs, hgL s hs]
  have := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun z _ ↦ hf.analyticAt z) (fun z _ ↦ hg.analyticAt z) isPreconnected_univ
    (Set.mem_univ 2) hev
  funext z
  exact this (Set.mem_univ z)

/-- For `n ≡ 5, 6, 7 (mod 8)` squarefree, every entire continuation of `L(E_n, s)` has odd
order of vanishing at `s = 1` (unconditional, from the functional equation). -/
lemma order_odd {n : ℕ} (hn : Squarefree n) (h8 : n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hfL : ∀ s : ℂ, 3 / 2 < s.re → f s = (BsdB.ECN n).LSeries s) {m : ℕ}
    (hm : analyticOrderAt f 1 = (m : ℕ∞)) : ¬ Even m := by
  rcases Nat.even_or_odd n with hev | hodd
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by obtain ⟨r, hr⟩ := hev; omega⟩
    have hk : Odd k := by
      rcases Nat.even_or_odd k with ⟨r, rfl⟩ | h
      · exfalso
        have := hn 2 ⟨r, by ring⟩
        exact absurd (Nat.isUnit_iff.1 this) (by norm_num)
      · exact h
    have hsq : Squarefree k := hn.squarefree_of_dvd (dvd_mul_left k 2)
    obtain ⟨L, hL, hLS, hord⟩ := BsdB.ParityEven.ECN_even_order_even_iff hsq hk
    have hfL' : f = L := eq_of_continuations hf hL hfL hLS
    rw [hfL'] at hm
    rw [hord m hm]
    omega
  · obtain ⟨L, hL, hLS, hord⟩ := BsdB.OrderParity.ECN_order_even_or_odd hn hodd
    have hfL' : f = L := eq_of_continuations hf hL hfL hLS
    rw [hfL'] at hm
    rw [hord m hm]
    omega

/-- If `E_n(ℚ)` has positive rank, it has a point with `y ≠ 0` (all points with `y = 0` are
`2`-torsion, so a group made of them has rank `0`). -/
lemma exists_point_of_rank_ne_zero {n : ℕ} (hr : mwRank (BsdB.ECN n) ≠ 0) :
    ∃ x y : ℚ, y ≠ 0 ∧ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := by
  by_contra hcon
  push_neg at hcon
  apply hr
  unfold mwRank
  apply Module.finrank_eq_zero_of_rank_eq_zero
  rw [rank_eq_zero_iff]
  intro P
  refine ⟨2, two_ne_zero, ?_⟩
  rcases P with _ | ⟨x, y, h⟩
  · rw [two_zsmul]
    first
      | rfl
      | exact add_zero (0 : (BsdB.ECN n).toAffine.Point)
      | exact zsmul_zero (2 : ℤ)
  · have hy : y = 0 := by
      by_contra hy0
      have heq := (Affine.equation_iff x y).1 h.1
      apply hcon x y hy0
      simp only [BsdB.ECN] at heq
      linear_combination heq
    subst hy
    rw [two_zsmul]
    exact Affine.Point.add_self_of_Y_eq (by simp [Affine.negY, BsdB.ECN])

/-- A rational point with `y ≠ 0` on `y² = x³ - n²x` gives a rational right triangle of area
`n`. -/
lemma isCongruent_of_point {n : ℕ} (hn : 0 < n) {x y : ℚ} (hy : y ≠ 0)
    (h : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x) : Conj.IsCongruent n := by
  set u := (x ^ 2 - (n : ℚ) ^ 2) / y with hu
  set v := 2 * (n : ℚ) * x / y with hv
  set c := (x ^ 2 + (n : ℚ) ^ 2) / y with hc
  have huv : u * v = 2 * n := by
    rw [hu, hv, div_mul_div_comm, div_eq_iff (mul_ne_zero hy hy)]
    linear_combination (-2 * (n : ℚ)) * h
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hu0 : u ≠ 0 := by rintro h0; rw [h0, zero_mul] at huv; linarith
  have hv0 : v ≠ 0 := by rintro h0; rw [h0, mul_zero] at huv; linarith
  have hpy : u ^ 2 + v ^ 2 = c ^ 2 := by
    rw [hu, hv, hc]
    field_simp
    ring
  refine ⟨|u|, |v|, c, abs_pos.2 hu0, abs_pos.2 hv0, by rw [sq_abs, sq_abs]; exact hpy, ?_⟩
  rw [← abs_mul, huv, abs_of_pos (by linarith)]
  ring

/-- **Assuming the parity conjecture** `[AS-02]`, every squarefree `n ≡ 5, 6, 7 (mod 8)` is a
congruent number `[AS-03]`. Experimental: assumes `Conj.Parity` (open). -/
theorem congruent567_of_parity (hP : Conj.Parity) : Conj.CongruentNumber567 := by
  intro n hn h8
  have hn0 : n ≠ 0 := by rintro rfl; exact not_squarefree_zero hn
  have hE := BsdB.MonskyBSD.isElliptic_ECN (n := n) hn0
  obtain ⟨f, hf, hfL, m, hm, hpar⟩ := hP (BsdB.ECN n) hE
  have hodd := order_odd hn h8 hf hfL hm
  have hr : mwRank (BsdB.ECN n) ≠ 0 := by
    intro h0
    rw [h0] at hpar
    exact hodd (Nat.even_iff.2 hpar)
  obtain ⟨x, y, hy, hxy⟩ := exists_point_of_rank_ne_zero hr
  exact isCongruent_of_point (Nat.pos_of_ne_zero hn0) hy hxy

end BsdExp.CongruentParity
