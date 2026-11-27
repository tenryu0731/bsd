import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.Data.Int.Lemmas
import BsdB.RankZero

/-!
# Track B, step 3: Fermat's right-triangle theorem and `y² = x³ - x`

* `fermat_right_triangle`: `a⁴ - b⁴ = c²` over `ℤ` forces `b = 0` or `c = 0`
  (Fermat's infinite descent; not in Mathlib).
* `E₃ : y² = x³ - x` (congruent-number curve for `n = 1`, conductor 32):
  `E₃(ℚ) = {O, (0,0), (1,0), (-1,0)}`, rank 0.
* `one_not_congruent`: no rational right triangle has area `1`.
-/

namespace BsdB

open WeierstrassCurve

/-- `u` is `±` a perfect square, with witness `α`. -/
def PmSq (u α : ℤ) : Prop := u = α ^ 2 ∨ u = -α ^ 2

lemma PmSq.sq {u α : ℤ} (h : PmSq u α) : u ^ 2 = α ^ 4 := sq_eq_pow_four_of h

lemma PmSq.natAbs {u α : ℤ} (h : PmSq u α) : u.natAbs = α.natAbs ^ 2 := by
  rcases h with h | h <;> subst h <;> simp [Int.natAbs_pow]

lemma PmSq.dvd {u α : ℤ} (h : PmSq u α) : α ∣ u := by
  rcases h with h | h <;> subst h
  · exact Dvd.intro α (by ring)
  · exact Dvd.intro (-α) (by ring)

lemma PmSq.ne_zero {u α : ℤ} (h : PmSq u α) (hu : u ≠ 0) : α ≠ 0 := by
  rintro rfl; rcases h with h | h <;> simp_all

/-- If coprime `u, v` have `u v = ± w²`, then both are `±` squares. -/
lemma pm_split {u v w : ℤ} (hc : IsCoprime u v) (h : u * v = w ^ 2 ∨ u * v = -w ^ 2) :
    (∃ α, PmSq u α) ∧ ∃ β, PmSq v β := by
  rcases h with hw | hw
  · exact ⟨Int.sq_of_isCoprime hc hw, Int.sq_of_isCoprime hc.symm (by rw [mul_comm]; exact hw)⟩
  · obtain ⟨α, hα⟩ := Int.sq_of_isCoprime hc.neg_left (c := w) (by rw [neg_mul, hw, neg_neg])
    refine ⟨⟨α, ?_⟩, Int.sq_of_isCoprime hc.neg_left.symm (c := w)
      (by rw [mul_comm, neg_mul, hw, neg_neg])⟩
    rcases hα with h | h
    · right; linarith
    · left; linarith

lemma natAbs_le_sq (r : ℤ) : r.natAbs ≤ r.natAbs ^ 2 := by
  rcases Nat.eq_zero_or_pos r.natAbs with h | h
  · simp [h]
  · nlinarith

/-- The even case of the descent: from a primitive triple `u² + v² = a²` (`u` odd) with
`2uv = b²`, produce a smaller nontrivial solution of `α⁴ - β⁴ = γ²`. -/
lemma descent_even {a b u v : ℤ} (hc : IsCoprime u v) (hu : u % 2 = 1)
    (hpy : a ^ 2 = u ^ 2 + v ^ 2) (hb2 : b ^ 2 = 2 * u * v) (hb : b ≠ 0) (ha : a ≠ 0) :
    ∃ α β γ : ℤ, α.natAbs < a.natAbs ∧ IsCoprime α β ∧ β ≠ 0 ∧ γ ≠ 0 ∧
      α ^ 4 - β ^ 4 = γ ^ 2 := by
  have hPT : PythagoreanTriple u v |a| := by
    unfold PythagoreanTriple; rw [← sq, ← sq, ← sq, sq_abs]; linarith
  obtain ⟨r, s, h1, h2, h3, hrs, -, -⟩ :=
    PythagoreanTriple.coprime_classification' hPT (Int.isCoprime_iff_gcd_eq_one.mp hc) hu
      (abs_pos.mpr ha)
  have hrs' : IsCoprime r s := Int.isCoprime_iff_gcd_eq_one.mpr hrs
  -- `b` is even
  obtain ⟨k, hk⟩ : Even b := by
    have : Even (b ^ 2) := ⟨u * v, by rw [hb2]; ring⟩
    exact (Int.even_pow' two_ne_zero).mp this
  have hk2 : u * (r * s) = k ^ 2 := by
    have hh := hb2
    rw [hk, h2] at hh
    have h4 : 4 * (u * (r * s)) = 4 * k ^ 2 := by linear_combination -hh
    exact mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) h4
  -- coprimality of `u = r² - s²` with `r s`
  have hur : IsCoprime u r := by
    have : IsCoprime (-s ^ 2) r := (hrs'.symm.pow_left).neg_left
    have := this.add_mul_left_left r
    rw [h1]; convert this using 1; ring
  have hus : IsCoprime u s := by
    have : IsCoprime (r ^ 2) s := hrs'.pow_left
    have := this.add_mul_left_left (-s)
    rw [h1]; convert this using 1; ring
  obtain ⟨⟨μ, hμ⟩, ρ, hρ⟩ := pm_split (hur.mul_right hus) (Or.inl hk2)
  obtain ⟨⟨α, hα⟩, β, hβ⟩ := pm_split hrs' (w := ρ) (by
    rcases hρ with h | h
    · exact Or.inl h
    · exact Or.inr h)
  have hv0 : v ≠ 0 := by rintro rfl; apply hb; simpa using hb2
  have hr0 : r ≠ 0 := by rintro rfl; apply hv0; simp [h2]
  have hs0 : s ≠ 0 := by rintro rfl; apply hv0; simp [h2]
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hα0 := hα.ne_zero hr0
  have hβ0 := hβ.ne_zero hs0
  have hμ0 := hμ.ne_zero hu0
  have hcop : IsCoprime α β :=
    (hrs'.of_isCoprime_of_dvd_left hα.dvd).of_isCoprime_of_dvd_right hβ.dvd
  have hdiff : u = α ^ 4 - β ^ 4 := by rw [h1, hα.sq, hβ.sq]
  -- size bounds
  have hA : (a.natAbs : ℤ) = r ^ 2 + s ^ 2 := by
    rw [Int.natCast_natAbs]; exact h3
  have hrA : r.natAbs ^ 2 < a.natAbs := by
    have : (r.natAbs ^ 2 : ℤ) < a.natAbs := by
      rw [hA]; push_cast; rw [sq_abs]; exact lt_add_of_pos_right _ (by positivity)
    exact_mod_cast this
  have hsA : s.natAbs ^ 2 < a.natAbs := by
    have : (s.natAbs ^ 2 : ℤ) < a.natAbs := by
      rw [hA]; push_cast; rw [sq_abs]; exact lt_add_of_pos_left _ (by positivity)
    exact_mod_cast this
  rcases hμ with hμ | hμ
  · refine ⟨α, β, μ, ?_, hcop, hβ0, hμ0, by rw [← hdiff, hμ]⟩
    have := hα.natAbs; have := natAbs_le_sq α; have := natAbs_le_sq r; omega
  · refine ⟨β, α, μ, ?_, hcop.symm, hα0, hμ0, by linarith⟩
    have := hβ.natAbs; have := natAbs_le_sq β; have := natAbs_le_sq s; omega

/-- Coprime version of Fermat's right-triangle theorem, by strong induction on `|a|`. -/
theorem fermat_right_triangle_coprime :
    ∀ n : ℕ, ∀ a b c : ℤ, a.natAbs = n → IsCoprime a b → b ≠ 0 → c ≠ 0 →
      a ^ 4 - b ^ 4 = c ^ 2 → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b c hn hab hb hc h
  subst hn
  have ha : a ≠ 0 := by
    rintro rfl
    have : b ^ 4 + c ^ 2 = 0 := by linarith
    have : b ^ 4 = 0 := by nlinarith [sq_nonneg (b ^ 2), sq_nonneg c]
    exact hb (pow_eq_zero_iff (n := 4) (by norm_num) |>.mp this)
  have hbc2 : IsCoprime (b ^ 2) (c ^ 2) := by
    have : IsCoprime (b ^ 2) (a ^ 4) := hab.symm.pow
    have := this.add_mul_left_right (-b ^ 2)
    convert this using 1; linear_combination -h
  have hbc : IsCoprime (b ^ 2) c := (IsCoprime.pow_right_iff (by norm_num)).mp hbc2
  have hPT : PythagoreanTriple (b ^ 2) c (a ^ 2) := by
    unfold PythagoreanTriple; linear_combination -h
  rcases Int.emod_two_eq_zero_or_one b with hb2 | hb2
  · -- `b` even, hence `a` odd and `c` odd
    have hbe : Even b := Int.even_iff.mpr hb2
    have hao : Odd a := by
      rcases Int.even_or_odd a with ⟨x, hx⟩ | hx
      · exfalso
        obtain ⟨y, hy⟩ := hbe
        have := hab.isUnit_of_dvd' (x := 2) ⟨x, by rw [hx]; ring⟩ ⟨y, by rw [hy]; ring⟩
        rw [Int.isUnit_iff] at this; omega
      · exact hx
    have hco : Odd c := by
      have h4 : Odd (a ^ 4 - b ^ 4) := (hao.pow).sub_even (hbe.pow_of_ne_zero (by norm_num))
      rw [h] at h4
      exact (Int.odd_pow' two_ne_zero).mp h4
    obtain ⟨m, n, h1, h2, h3, hmn, hpar, -⟩ :=
      PythagoreanTriple.coprime_classification' hPT.symm
        (Int.isCoprime_iff_gcd_eq_one.mp hbc.symm) (Int.odd_iff.mp hco) (by positivity)
    have hmn' : IsCoprime m n := Int.isCoprime_iff_gcd_eq_one.mpr hmn
    obtain ⟨α, β, γ, hlt, hαβ, hβ, hγ, hsol⟩ : ∃ α β γ : ℤ, α.natAbs < a.natAbs ∧
        IsCoprime α β ∧ β ≠ 0 ∧ γ ≠ 0 ∧ α ^ 4 - β ^ 4 = γ ^ 2 := by
      rcases hpar with ⟨hm, hn⟩ | ⟨hm, hn⟩
      · exact descent_even hmn'.symm hn (by rw [h3]; ring) (by rw [h2]; ring) hb ha
      · exact descent_even hmn' hm (by rw [h3]) (by rw [h2]) hb ha
    exact ih _ hlt α β γ rfl hαβ hβ hγ hsol
  · -- `b` odd
    have hb2' : b ^ 2 % 2 = 1 := Int.odd_iff.mp ((Int.odd_iff.mpr hb2).pow)
    obtain ⟨m, n, h1, h2, h3, hmn, -, -⟩ :=
      PythagoreanTriple.coprime_classification' hPT (Int.isCoprime_iff_gcd_eq_one.mp hbc) hb2'
        (by positivity)
    have hn0 : n ≠ 0 := by rintro rfl; apply hc; simp [h2]
    have hlt : m.natAbs < a.natAbs := by
      rw [Int.natAbs_lt_iff_sq_lt, h3]; exact lt_add_of_pos_right _ (by positivity)
    exact ih _ hlt m n (a * b) rfl (Int.isCoprime_iff_gcd_eq_one.mpr hmn) hn0
      (mul_ne_zero ha hb) (by linear_combination (-(m ^ 2 + n ^ 2)) * h1 + (-b ^ 2) * h3)

/-- **Fermat's right-triangle theorem**: `a⁴ - b⁴ = c²` in integers forces `b = 0` or `c = 0`. -/
theorem fermat_right_triangle {a b c : ℤ} (h : a ^ 4 - b ^ 4 = c ^ 2) : b = 0 ∨ c = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨hb, hc⟩ := hne
  obtain ⟨g0, a', b', hg0, hcop0, ha', hb'⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right a hb)
  set g : ℤ := (g0 : ℤ)
  have hg : 0 < g := by simp only [g]; exact_mod_cast hg0
  rw [mul_comm] at ha' hb'
  have hcop : IsCoprime a' b' := Int.isCoprime_iff_gcd_eq_one.mpr hcop0
  have hg4 : g ^ 4 ∣ c ^ 2 := ⟨a' ^ 4 - b' ^ 4, by rw [← h, ha', hb']; ring⟩
  obtain ⟨c', hc'⟩ : g ^ 2 ∣ c := by
    rw [show g ^ 4 = (g ^ 2) ^ 2 by ring] at hg4
    exact (Int.pow_dvd_pow_iff two_ne_zero).mp hg4
  have hsol : a' ^ 4 - b' ^ 4 = c' ^ 2 := by
    have : g ^ 4 * (a' ^ 4 - b' ^ 4) = g ^ 4 * c' ^ 2 := by
      rw [ha', hb', hc'] at h; linear_combination h
    exact mul_left_cancel₀ (pow_ne_zero 4 hg.ne') this
  exact fermat_right_triangle_coprime _ a' b' c' rfl hcop (by rintro rfl; simp_all)
    (by rintro rfl; simp_all) hsol

/-! ### The curve `E₃ : y² = x³ - x` -/

/-- `E₃ : y² = x³ - x` over `ℚ` (the congruent-number curve for `n = 1`). -/
def E₃ : WeierstrassCurve ℚ := { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1, a₆ := 0 }

lemma E₃_Δ : E₃.Δ = 64 := by
  simp [E₃, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]; norm_num

instance : E₃.IsElliptic := ⟨by rw [E₃_Δ]; exact Ne.isUnit (by norm_num)⟩

lemma E₃_equation_iff (x y : ℚ) : E₃.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - x := by
  rw [Affine.equation_iff]; simp [E₃]; constructor <;> intro h <;> linarith

/-- Integer core for `E₃`: if `p, q` coprime, `q > 0`, and `p q (p² - q²)` is a square,
then `p = 0` or `p² = q²`. -/
theorem key_descent₃ {p q t : ℤ} (hq : q ≠ 0) (hpq : IsCoprime p q)
    (h : p * q * (p ^ 2 - q ^ 2) = t ^ 2) : p = 0 ∨ p ^ 2 = q ^ 2 := by
  have hcp : IsCoprime (p ^ 2 - q ^ 2) p := by
    have := ((hpq.symm.pow_left (m := 2)).neg_left).add_mul_left_left p
    convert this using 1; ring
  have hcq : IsCoprime (p ^ 2 - q ^ 2) q := by
    have := (hpq.pow_left (m := 2)).add_mul_left_left (-q)
    convert this using 1; ring
  obtain ⟨⟨u, hu⟩, d, hd⟩ := pm_split (hcp.mul_right hcq) (w := t) (Or.inl (by rw [← h]; ring))
  obtain ⟨⟨a, ha⟩, b, hb⟩ := pm_split hpq (w := d) hd
  have hb0 : b ≠ 0 := hb.ne_zero hq
  rcases hu with hu | hu
  · have : a ^ 4 - b ^ 4 = u ^ 2 := by rw [← ha.sq, ← hb.sq, hu]
    rcases fermat_right_triangle this with h0 | h0
    · exact absurd h0 hb0
    · right; subst h0; linarith
  · have : b ^ 4 - a ^ 4 = u ^ 2 := by rw [← ha.sq, ← hb.sq]; linarith
    rcases fermat_right_triangle this with h0 | h0
    · left; subst h0; rcases ha with ha | ha <;> simpa using ha
    · right; subst h0; linarith

/-- Rational solutions of `y² = x³ - x`: only the 2-torsion points. -/
theorem E₃_affine_solutions {x y : ℚ} (h : y ^ 2 = x ^ 3 - x) :
    y = 0 ∧ (x = 0 ∨ x = 1 ∨ x = -1) := by
  set p := x.num
  set q : ℤ := (x.den : ℤ)
  have hq : q ≠ 0 := by simp [q]
  have hqpos : 0 < q := by simp [q]; exact x.pos
  have hpq : IsCoprime p q := Int.isCoprime_iff_gcd_eq_one.mpr x.reduced
  have hx : x = p / q := (Rat.num_div_den x).symm
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have ht : (y * q ^ 2) ^ 2 = ((p * q * (p ^ 2 - q ^ 2) : ℤ) : ℚ) := by
    push_cast
    rw [mul_pow, h, hx]
    field_simp
  obtain ⟨m, hm⟩ := Rat.exists_int_of_sq_eq_int ht
  have hm' : p * q * (p ^ 2 - q ^ 2) = m ^ 2 := by
    have := ht; rw [hm] at this; exact_mod_cast this.symm
  have hxs : x = 0 ∨ x = 1 ∨ x = -1 := by
    rcases key_descent₃ hq hpq hm' with hp0 | hpq2
    · left; rw [hx, hp0]; simp
    · right
      have hq1 : q = 1 := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hpq2 with h1 | h1
        · have : IsCoprime q q := by have h0 := hpq; rwa [h1] at h0
          have hu := this.isUnit_of_dvd' (x := q) dvd_rfl dvd_rfl
          rw [Int.isUnit_iff] at hu; omega
        · have hu := hpq.isUnit_of_dvd' (x := q) (by rw [h1]; exact (dvd_neg).mpr dvd_rfl) dvd_rfl
          rw [Int.isUnit_iff] at hu; omega
      have hp : p = 1 ∨ p = -1 := by
        rw [hq1] at hpq2
        have : (p - 1) * (p + 1) = 0 := by linear_combination hpq2
        rcases mul_eq_zero.mp this with h1 | h1
        · left; linarith
        · right; linarith
      rw [hx, hq1]
      rcases hp with hp | hp <;> rw [hp] <;> norm_num
  refine ⟨?_, hxs⟩
  have : y ^ 2 = 0 := by
    rcases hxs with hx0 | hx0 | hx0 <;> rw [h, hx0] <;> norm_num
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this

lemma E₃_ns (x : ℚ) (hx : x ^ 3 - x = 0) : E₃.toAffine.Nonsingular x 0 :=
  Affine.equation_iff_nonsingular.mp ((E₃_equation_iff x 0).mpr (by rw [hx]; ring))

/-- **Mordell–Weil group of `E₃`**: `E₃(ℚ) = {O, (0,0), (1,0), (-1,0)}`. -/
theorem E₃_points (P : E₃.toAffine.Point) :
    P = 0 ∨ P = .some 0 0 (E₃_ns 0 (by norm_num)) ∨ P = .some 1 0 (E₃_ns 1 (by norm_num))
      ∨ P = .some (-1) 0 (E₃_ns (-1) (by norm_num)) := by
  rcases P with _ | ⟨x, y, h⟩
  · exact Or.inl rfl
  · obtain ⟨rfl, hx⟩ := E₃_affine_solutions ((E₃_equation_iff x y).mp h.1)
    rcases hx with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

theorem E₃_card : Nat.card E₃.toAffine.Point = 4 := by
  classical
  let f : Fin 4 → E₃.toAffine.Point := ![0, .some 0 0 (E₃_ns 0 (by norm_num)),
    .some 1 0 (E₃_ns 1 (by norm_num)), .some (-1) 0 (E₃_ns (-1) (by norm_num))]
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [f] <;> norm_num at hij
    · intro P
      rcases E₃_points P with h | h | h | h
      · exact ⟨0, h.symm⟩
      · exact ⟨1, h.symm⟩
      · exact ⟨2, h.symm⟩
      · exact ⟨3, h.symm⟩
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_fin]

instance : Finite E₃.toAffine.Point := Nat.finite_of_card_ne_zero (by rw [E₃_card]; norm_num)

/-- **Mordell–Weil rank of `E₃` is `0`.** -/
theorem E₃_freeRank : AddCommGroup.freeRank E₃.toAffine.Point = 0 :=
  AddCommGroup.freeRank_eq_zero_of_finite

/-- **1 is not a congruent number** (Fermat): no rational right triangle has area `1`. -/
theorem one_not_congruent :
    ¬ ∃ a b c : ℚ, a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = 1 := by
  rintro ⟨a, b, c, hpy, harea⟩
  have hab : a * b = 2 := by linarith
  have hE : (c * (a ^ 2 - b ^ 2) / 8) ^ 2 = (c ^ 2 / 4) ^ 3 - c ^ 2 / 4 := by
    have : (a ^ 2 - b ^ 2) ^ 2 = (a ^ 2 + b ^ 2) ^ 2 - 4 * (a * b) ^ 2 := by ring
    rw [hab, hpy] at this
    field_simp
    nlinarith [this]
  obtain ⟨hy, hx⟩ := E₃_affine_solutions hE
  rcases hx with hx | hx | hx
  · have hc : c = 0 := by
      have : c ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    subst hc
    nlinarith [sq_nonneg a, sq_nonneg b]
  · have hc : c ≠ 0 := by rintro rfl; norm_num at hx
    have hab2 : a ^ 2 = b ^ 2 := by
      have : c * (a ^ 2 - b ^ 2) = 0 := by linarith [hy]
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hc
      · linarith
    have ha2 : a ^ 2 = ((2 : ℤ) : ℚ) := by
      have h4 : (a ^ 2) ^ 2 = 4 := by
        calc (a ^ 2) ^ 2 = a ^ 2 * b ^ 2 := by rw [← hab2]; ring
          _ = (a * b) ^ 2 := by ring
          _ = 4 := by rw [hab]; norm_num
      have hpos : 0 ≤ a ^ 2 := sq_nonneg a
      push_cast
      nlinarith [h4, hpos]
    obtain ⟨m, rfl⟩ := Rat.exists_int_of_sq_eq_int ha2
    have hm : m ^ 2 = 2 := by exact_mod_cast ha2
    have h1 : m ≤ 2 := by nlinarith
    have h2 : -2 ≤ m := by nlinarith
    interval_cases m <;> simp_all
  · nlinarith [sq_nonneg c]

end BsdB
