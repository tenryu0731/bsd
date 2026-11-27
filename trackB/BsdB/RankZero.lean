import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.NumberTheory.FLT.Four

/-!
# Track B, step 1: exact Mordell–Weil groups of two rank-0 curves over ℚ

* `E₁ : y² = x³ + x`   (Cremona 64a4 up to isomorphism class; Δ = -64)
* `E₂ : y² = x³ - 4x`  (the congruent-number curve for n = 2; Δ = 4096)

We prove, using only Mathlib's own `WeierstrassCurve` / `Affine.Point` definitions,
* `E₁(ℚ) = {O, (0,0)}`, so `E₁(ℚ)` has exactly 2 elements and Mordell–Weil rank 0;
* `E₂(ℚ) = {O, (0,0), (2,0), (-2,0)}`, so it has exactly 4 elements and rank 0;
* corollary: 2 is not a congruent number.

Method: Fermat's infinite descent (`not_fermat_42` in Mathlib) for `E₁`,
then the rational 2-isogeny `E₂ → E₁` to transfer the result to `E₂`.
-/

namespace BsdB

open WeierstrassCurve

/-! ### Elementary lemmas -/

/-- A rational number whose square is an integer is an integer. -/
lemma Rat.exists_int_of_sq_eq_int {r : ℚ} {n : ℤ} (h : r ^ 2 = n) : ∃ m : ℤ, r = m := by
  have hden : (r ^ 2).den = 1 := by rw [h]; exact Rat.den_intCast n
  rw [Rat.den_pow] at hden
  have h1 : r.den = 1 := by
    rcases Nat.pow_eq_one.mp hden with h' | h'
    · exact h'
    · exact absurd h' (by norm_num)
  exact ⟨r.num, (Rat.intCast_num_of_den_eq_one h1).symm⟩

lemma sq_eq_pow_four_of {p a : ℤ} (h : p = a ^ 2 ∨ p = -a ^ 2) : p ^ 2 = a ^ 4 := by
  rcases h with h | h <;> subst h <;> ring

/-- Core descent: if `p, q` are coprime, `q ≠ 0` and `p q (p² + q²)` is a square, then `p = 0`. -/
theorem key_descent {p q t : ℤ} (hq : q ≠ 0) (hpq : IsCoprime p q)
    (h : p * q * (p ^ 2 + q ^ 2) = t ^ 2) : p = 0 := by
  by_contra hp
  have hc : IsCoprime (p ^ 2 + q ^ 2) (p * q) := Int.isCoprime_of_sq_sum' hpq
  have hpos : 0 < p ^ 2 + q ^ 2 := by positivity
  -- `p² + q²` is a square
  obtain ⟨u, hu⟩ := Int.sq_of_isCoprime hc (by rw [← h]; ring)
  have hu' : p ^ 2 + q ^ 2 = u ^ 2 := by
    rcases hu with hu | hu
    · exact hu
    · nlinarith [sq_nonneg u]
  -- `p * q` is ± a square
  obtain ⟨d, hd⟩ := Int.sq_of_isCoprime hc.symm h
  -- hence `p² = a⁴` and `q² = b⁴`
  obtain ⟨a, ha⟩ : ∃ a : ℤ, p ^ 2 = a ^ 4 := by
    rcases hd with hd | hd
    · obtain ⟨a, ha⟩ := Int.sq_of_isCoprime hpq hd
      exact ⟨a, sq_eq_pow_four_of ha⟩
    · obtain ⟨a, ha⟩ := Int.sq_of_isCoprime hpq.neg_left (c := d) (by rw [neg_mul, hd]; ring)
      refine ⟨a, ?_⟩
      have := sq_eq_pow_four_of ha
      rw [neg_sq] at this
      exact this
  obtain ⟨b, hb⟩ : ∃ b : ℤ, q ^ 2 = b ^ 4 := by
    rcases hd with hd | hd
    · obtain ⟨b, hb⟩ := Int.sq_of_isCoprime hpq.symm (c := d) (by rw [mul_comm, hd])
      exact ⟨b, sq_eq_pow_four_of hb⟩
    · obtain ⟨b, hb⟩ := Int.sq_of_isCoprime hpq.neg_left.symm (c := d)
        (by rw [mul_neg, mul_comm, hd]; ring)
      exact ⟨b, sq_eq_pow_four_of hb⟩
  have ha0 : a ≠ 0 := by rintro rfl; exact hp (by simpa using ha)
  have hb0 : b ≠ 0 := by rintro rfl; exact hq (by simpa using hb)
  exact not_fermat_42 ha0 hb0 (by rw [← ha, ← hb, hu'])

/-! ### The curve `E₁ : y² = x³ + x` -/

/-- `E₁ : y² = x³ + x` over `ℚ`, as a Mathlib `WeierstrassCurve`. -/
def E₁ : WeierstrassCurve ℚ := { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 1, a₆ := 0 }

lemma E₁_Δ : E₁.Δ = -64 := by
  simp [E₁, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]; norm_num

instance : E₁.IsElliptic := ⟨by rw [E₁_Δ]; exact Ne.isUnit (by norm_num)⟩

lemma E₁_equation_iff (x y : ℚ) : E₁.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + x := by
  rw [Affine.equation_iff]; simp [E₁]

/-- The only rational affine solutions of `y² = x³ + x` are `(0,0)`. -/
theorem E₁_affine_solutions {x y : ℚ} (h : y ^ 2 = x ^ 3 + x) : x = 0 ∧ y = 0 := by
  set p := x.num
  set q : ℤ := (x.den : ℤ)
  have hq : q ≠ 0 := by simp [q]
  have hpq : IsCoprime p q := Int.isCoprime_iff_gcd_eq_one.mpr x.reduced
  have hx : x = p / q := (Rat.num_div_den x).symm
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have ht : (y * q ^ 2) ^ 2 = ((p * q * (p ^ 2 + q ^ 2) : ℤ) : ℚ) := by
    push_cast
    rw [mul_pow, h, hx]
    field_simp
  obtain ⟨m, hm⟩ := Rat.exists_int_of_sq_eq_int ht
  have hm' : p * q * (p ^ 2 + q ^ 2) = m ^ 2 := by
    have := ht; rw [hm] at this; exact_mod_cast this.symm
  have hp0 : p = 0 := key_descent hq hpq hm'
  have hx0 : x = 0 := by rw [hx, hp0]; simp
  refine ⟨hx0, ?_⟩
  rw [hx0] at h
  simpa using h

lemma E₁_nonsingular_zero : E₁.toAffine.Nonsingular 0 0 :=
  Affine.equation_iff_nonsingular.mp ((E₁_equation_iff 0 0).mpr (by norm_num))

/-- **Mordell–Weil group of `E₁`**: every rational point is `O` or `(0,0)`. -/
theorem E₁_points (P : E₁.toAffine.Point) : P = 0 ∨ P = .some 0 0 E₁_nonsingular_zero := by
  rcases P with _ | ⟨x, y, h⟩
  · exact Or.inl rfl
  · right
    obtain ⟨rfl, rfl⟩ := E₁_affine_solutions ((E₁_equation_iff x y).mp h.1)
    rfl

theorem E₁_card : Nat.card E₁.toAffine.Point = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨0, .some 0 0 E₁_nonsingular_zero, by simp, ?_⟩
  ext P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  exact E₁_points P

instance : Finite E₁.toAffine.Point := Nat.finite_of_card_ne_zero (by rw [E₁_card]; norm_num)


/-- **Mordell–Weil rank of `E₁` is `0`** (Mathlib's `AddCommGroup.freeRank`). -/
theorem E₁_freeRank : AddCommGroup.freeRank E₁.toAffine.Point = 0 :=
  AddCommGroup.freeRank_eq_zero_of_finite

/-- Same statement with `Module.rank ℤ`. -/
theorem E₁_rank : Module.rank ℤ E₁.toAffine.Point = 0 := by
  rw [rank_eq_zero_iff]
  intro P
  refine ⟨2, by norm_num, ?_⟩
  have := card_nsmul_eq_zero' (G := E₁.toAffine.Point) (x := P)
  rw [E₁_card] at this
  rw [← this]; norm_cast

/-! ### The curve `E₂ : y² = x³ - 4x` (congruent-number curve for `n = 2`) -/

/-- `E₂ : y² = x³ - 4x` over `ℚ`. -/
def E₂ : WeierstrassCurve ℚ := { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -4, a₆ := 0 }

lemma E₂_Δ : E₂.Δ = 4096 := by
  simp [E₂, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]; norm_num

instance : E₂.IsElliptic := ⟨by rw [E₂_Δ]; exact Ne.isUnit (by norm_num)⟩

lemma E₂_equation_iff (x y : ℚ) : E₂.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - 4 * x := by
  rw [Affine.equation_iff]; simp [E₂]; constructor <;> intro h <;> linarith

/-- Rational solutions of `y² = x³ - 4x`: only the 2-torsion points. Proof via the 2-isogeny
`(x, y) ↦ (y² / (4x²), -y (x² + 4) / (8x²))` from `E₂` to `E₁`. -/
theorem E₂_affine_solutions {x y : ℚ} (h : y ^ 2 = x ^ 3 - 4 * x) :
    y = 0 ∧ (x = 0 ∨ x = 2 ∨ x = -2) := by
  by_cases hx : x = 0
  · subst hx; exact ⟨by simpa using h, Or.inl rfl⟩
  have hiso : (-y * (x ^ 2 + 4) / (8 * x ^ 2)) ^ 2
      = (y ^ 2 / (4 * x ^ 2)) ^ 3 + y ^ 2 / (4 * x ^ 2) := by
    field_simp
    have h4 : y ^ 4 = (x ^ 3 - 4 * x) ^ 2 := by rw [← h]; ring
    have h6 : y ^ 6 = (x ^ 3 - 4 * x) ^ 3 := by rw [← h]; ring
    rw [h4]
    ring
  have hu := (E₁_affine_solutions hiso).1
  have hy : y = 0 := by
    have : y ^ 2 = 0 := by
      field_simp at hu
      simpa using hu
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  refine ⟨hy, Or.inr ?_⟩
  subst hy
  have : x * (x - 2) * (x + 2) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp this with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 hx
    · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

lemma E₂_ns (x : ℚ) (hx : x ^ 3 - 4 * x = 0) : E₂.toAffine.Nonsingular x 0 :=
  Affine.equation_iff_nonsingular.mp ((E₂_equation_iff x 0).mpr (by rw [hx]; ring))

/-- **Mordell–Weil group of `E₂`**: `E₂(ℚ) = {O, (0,0), (2,0), (-2,0)}`. -/
theorem E₂_points (P : E₂.toAffine.Point) :
    P = 0 ∨ P = .some 0 0 (E₂_ns 0 (by norm_num)) ∨ P = .some 2 0 (E₂_ns 2 (by norm_num))
      ∨ P = .some (-2) 0 (E₂_ns (-2) (by norm_num)) := by
  rcases P with _ | ⟨x, y, h⟩
  · exact Or.inl rfl
  · obtain ⟨rfl, hx⟩ := E₂_affine_solutions ((E₂_equation_iff x y).mp h.1)
    rcases hx with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

theorem E₂_card : Nat.card E₂.toAffine.Point = 4 := by
  classical
  let f : Fin 4 → E₂.toAffine.Point := ![0, .some 0 0 (E₂_ns 0 (by norm_num)),
    .some 2 0 (E₂_ns 2 (by norm_num)), .some (-2) 0 (E₂_ns (-2) (by norm_num))]
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [f] <;> norm_num at hij
    · intro P
      rcases E₂_points P with h | h | h | h
      · exact ⟨0, h.symm⟩
      · exact ⟨1, h.symm⟩
      · exact ⟨2, h.symm⟩
      · exact ⟨3, h.symm⟩
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_fin]

instance : Finite E₂.toAffine.Point := Nat.finite_of_card_ne_zero (by rw [E₂_card]; norm_num)


/-- **Mordell–Weil rank of `E₂` is `0`.** -/
theorem E₂_freeRank : AddCommGroup.freeRank E₂.toAffine.Point = 0 :=
  AddCommGroup.freeRank_eq_zero_of_finite

/-! ### Corollary: 2 is not a congruent number -/

/-- There is no right triangle with rational sides and area `2`. -/
theorem two_not_congruent :
    ¬ ∃ a b c : ℚ, a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = 2 := by
  rintro ⟨a, b, c, hpy, harea⟩
  have hab : a * b = 4 := by linarith
  have hE : (c * (a ^ 2 - b ^ 2) / 8) ^ 2 = (c ^ 2 / 4) ^ 3 - 4 * (c ^ 2 / 4) := by
    have : (a ^ 2 - b ^ 2) ^ 2 = (a ^ 2 + b ^ 2) ^ 2 - 4 * (a * b) ^ 2 := by ring
    rw [hab, hpy] at this
    field_simp
    nlinarith [this]
  obtain ⟨-, hx⟩ := E₂_affine_solutions hE
  rcases hx with hx | hx | hx
  · have hc : c = 0 := by
      have : c ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    subst hc
    nlinarith [sq_nonneg a, sq_nonneg b]
  · have h8 : c ^ 2 = ((8 : ℤ) : ℚ) := by push_cast; linarith
    obtain ⟨m, rfl⟩ := Rat.exists_int_of_sq_eq_int h8
    have hm : m ^ 2 = 8 := by exact_mod_cast h8
    have h1 : m ≤ 3 := by nlinarith
    have h2 : -3 ≤ m := by nlinarith
    interval_cases m <;> simp_all
  · nlinarith [sq_nonneg c]

end BsdB
