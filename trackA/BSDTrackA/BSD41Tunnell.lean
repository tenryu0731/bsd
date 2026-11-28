import BSDTrackA.BSD41
import BsdB.Tunnell

/-!
# `E₄₁ : y² = x³ - 41² x` (rank 2): Tunnell's converse reduces BSD to `L''(E₄₁, 1) ≠ 0`

`TunnellConverse` is the "if" half of Tunnell's theorem (Tunnell 1983, via Waldspurger; not
formalized here): for odd square-free `n`, `A(n) = 2 B(n)` forces `L(E_n, 1) = 0`. It is a
**hypothesis** of the theorem below, not an axiom.

* `tunnellA 41 = 32 = 2 · tunnellB 41` (finite count);
* the root number of `E₄₁` is `+1`, so `Λ'(1) = 0` once `Λ(1) = 0`;
* hence `ord_{s=1} L ≥ 2`, and with Track B's `rank E₄₁(ℚ) = 2` the rank part of BSD is
  equivalent to `L''(E₄₁, 1) ≠ 0`.
-/

open WeierstrassCurve Real

namespace BSDTrackA

open Family

/-- The "if" half of Tunnell's theorem for odd square-free `n`: `A(n) = 2 B(n)` forces the
(entire continuation of the) `L`-series of `y² = x³ - n²x` to vanish at `s = 1`. -/
def TunnellConverse : Prop :=
  ∀ n : ℕ, Squarefree n → Odd n → BsdB.tunnellA n = 2 * BsdB.tunnellB n →
    ∀ f : ℂ → ℂ, Differentiable ℂ f →
      (∀ s : ℂ, 3 / 2 < s.re → f s = (BsdB.ECN n).LSeries s) → f 1 = 0

/-! ### `A(41) = 32`, `B(41) = 16` -/

lemma abs_le_of_sq_lt {x : ℤ} (k : ℤ) (hk : 0 ≤ k) (h : x ^ 2 < (k + 1) ^ 2) : -k ≤ x ∧ x ≤ k := by
  have := abs_lt_of_sq_lt_sq h (by omega)
  rw [abs_lt] at this
  omega

/-- Solutions of `x² + 2y² + c z² = 41` for `c ∈ {8, 32}` lie in a small box. -/
lemma sol41_eq (c : ℕ) (hc : 8 ≤ c) :
    {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + (c : ℤ) * v.2.2 ^ 2 = 41} =
      ↑((Finset.Icc (-6 : ℤ) 6 ×ˢ Finset.Icc (-4 : ℤ) 4 ×ˢ Finset.Icc (-2 : ℤ) 2).filter
        fun v : ℤ × ℤ × ℤ ↦ v.1 ^ 2 + 2 * v.2.1 ^ 2 + (c : ℤ) * v.2.2 ^ 2 = 41) := by
  ext ⟨x, y, z⟩
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_product, Finset.mem_Icc]
  have hc' : (8 : ℤ) ≤ c := by exact_mod_cast hc
  constructor
  · intro h
    have hx := abs_le_of_sq_lt 6 (by norm_num) (x := x) (by nlinarith [sq_nonneg y, sq_nonneg z])
    have hy := abs_le_of_sq_lt 4 (by norm_num) (x := y) (by nlinarith [sq_nonneg x, sq_nonneg z])
    have hz := abs_le_of_sq_lt 2 (by norm_num) (x := z) (by nlinarith [sq_nonneg x, sq_nonneg y])
    exact ⟨⟨hx, hy, hz⟩, h⟩
  · exact fun h ↦ h.2

theorem tunnellA_41 : BsdB.tunnellA 41 = 32 := by
  have h := sol41_eq 8 le_rfl
  simp only [Nat.cast_ofNat] at h
  simp only [BsdB.tunnellA, Nat.cast_ofNat]
  rw [h, Set.ncard_coe_finset]
  decide

theorem tunnellB_41 : BsdB.tunnellB 41 = 16 := by
  have h := sol41_eq 32 (by norm_num)
  simp only [Nat.cast_ofNat] at h
  simp only [BsdB.tunnellB, Nat.cast_ofNat]
  rw [h, Set.ncard_coe_finset]
  decide

/-! ### Order of vanishing -/

/-- If `f(a) = f'(a) = 0` then `ord_a f = ord_a f'' + 2`. -/
lemma analyticOrderAt_eq_add_two {f : ℂ → ℂ} {a : ℂ} (hf : Differentiable ℂ f) (h0 : f a = 0)
    (h1 : deriv f a = 0) :
    analyticOrderAt f a = analyticOrderAt (deriv (deriv f)) a + 2 := by
  have hA : AnalyticAt ℂ f a := hf.analyticAt a
  have e1 := hA.analyticOrderAt_deriv_add_one
  have e2 := hA.deriv.analyticOrderAt_deriv_add_one
  simp only [h0, h1, sub_zero] at e1 e2
  rw [← e1, ← e2, add_assoc]
  rfl

/-- `ord_a f ≥ 2` gives `f(a) = f'(a) = 0`. -/
lemma eq_zero_of_two_le_order {f : ℂ → ℂ} {a : ℂ} (hf : Differentiable ℂ f)
    (h : 2 ≤ analyticOrderAt f a) : f a = 0 ∧ deriv f a = 0 := by
  have hA : AnalyticAt ℂ f a := hf.analyticAt a
  have h0 : f a = 0 := by
    by_contra hne
    rw [hA.analyticOrderAt_eq_zero.2 hne] at h
    simp at h
  refine ⟨h0, ?_⟩
  have e1 := hA.analyticOrderAt_deriv_add_one
  simp only [h0, sub_zero] at e1
  by_contra hne
  rw [← e1, hA.deriv.analyticOrderAt_eq_zero.2 hne] at h
  simp at h

lemma enat_add_two_eq_two {x : ℕ∞} : x + 2 = 2 ↔ x = 0 := by
  induction x using ENat.recTopCoe with
  | top => simp
  | coe m => norm_cast; omega

lemma εn_41 : εn 41 = 1 := by
  rw [εn, jacobiSym.at_two (by decide), ZMod.χ₄_nat_eq_if_mod_four, ZMod.χ₈_nat_eq_if_mod_eight]
  norm_num

/-- For root number `+1`, `L(E_n, 1) = 0` already forces `ord_{s=1} L(E_n, s) ≥ 2`. -/
theorem two_le_order_Ln {n : ℕ} (hsq : Squarefree n) (hn : Odd n) (hε : εn n = 1)
    (h0 : Ln n hsq hn 1 = 0) : 2 ≤ analyticOrderAt (Ln n hsq hn) 1 := by
  set Λ := Λn n hsq hn
  have hΛ := differentiable_Λn hsq hn
  set A : ℂ := ((2 * π / cN n : ℝ) : ℂ)
  have hc := cN_pos (show n ≠ 0 by rintro rfl; simp at hn)
  have hA0 : A ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  -- `Λ(1) = 0`
  have hΛ0 : Λ 1 = 0 := by
    have h := h0
    simp [Ln] at h
    rcases h with h | h
    · exact absurd h hc.ne'
    · exact h
  -- `Λ'(1) = 0` from `Λ(2 - s) = Λ(s)`
  have hfe : (fun s ↦ Λ (2 - s)) = Λ := funext fun s ↦ by
    show Λn n hsq hn (2 - s) = Λn n hsq hn s
    rw [Λn_functional_equation hsq hn s, hε, one_mul]
  have hΛ1 : deriv Λ 1 = 0 := by
    have := deriv_comp_const_sub (f := Λ) (a := 2) (x := 1)
    rw [hfe, show (2 : ℂ) - 1 = 1 by norm_num] at this
    linear_combination this / 2
  -- `Ln = h · Λ` with `h(1) ≠ 0`
  set h : ℂ → ℂ := fun s ↦ A ^ s * (Complex.Gamma s)⁻¹
  have hh : Differentiable ℂ h :=
    (differentiable_id.const_cpow (Or.inl hA0)).mul Complex.differentiable_one_div_Gamma
  have hLeq : Ln n hsq hn = h * Λ := funext fun s ↦ by
    simp only [Ln, h, Pi.mul_apply, A, Λ]; ring
  have hh1 : h 1 ≠ 0 := by simp [h, hA0]
  rw [hLeq, analyticOrderAt_mul (hh.analyticAt 1) (hΛ.analyticAt 1),
    (hh.analyticAt 1).analyticOrderAt_eq_zero.2 hh1, zero_add,
    analyticOrderAt_eq_add_two hΛ hΛ0 hΛ1]
  exact le_add_self

/-- **Tunnell's converse ⇒ for every odd square-free `n` with root number `+1`,
`A(n) = 2 B(n)` and `rank E_n(ℚ) = 2`: BSD (rank part) for `E_n` ⇔ `L''(E_n, 1) ≠ 0`.** -/
theorem bsdRank_ECN_iff_of_tunnell (hT : TunnellConverse) {n : ℕ} (hsq : Squarefree n)
    (hn : Odd n) (hε : εn n = 1) (hAB : BsdB.tunnellA n = 2 * BsdB.tunnellB n)
    (hr : mwRank (BsdB.ECN n) = 2) :
    BSDRank (BsdB.ECN n) ↔ deriv (deriv (Ln n hsq hn)) 1 ≠ 0 := by
  have hL := differentiable_Ln hsq hn
  have h0 : Ln n hsq hn 1 = 0 :=
    hT n hsq hn hAB _ hL (fun s hs ↦ (LSeries_ECN_eq_Ln hsq hn hs).symm)
  obtain ⟨-, h1⟩ := eq_zero_of_two_le_order hL (two_le_order_Ln hsq hn hε h0)
  rw [bsdRank_ECN_iff_order hsq hn, hr, analyticOrderAt_eq_add_two hL h0 h1,
    ← (hL.analyticAt 1).deriv.deriv.analyticOrderAt_eq_zero]
  exact enat_add_two_eq_two

open BsdB.Rank41 in
/-- **Tunnell's converse ⇒ (BSD rank part for the rank-2 curve `y² = x³ - 41²x` ⇔
`L''(E₄₁, 1) ≠ 0`).** -/
theorem bsdRank_ECN41_iff_of_tunnell (hT : TunnellConverse) :
    BSDRank (BsdB.ECN 41) ↔ deriv (deriv (Ln 41 sq41 odd41)) 1 ≠ 0 :=
  bsdRank_ECN_iff_of_tunnell hT sq41 odd41 εn_41 (by rw [tunnellA_41, tunnellB_41])
    rank_eq_two

end BSDTrackA
