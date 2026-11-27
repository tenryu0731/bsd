import BSDTrackA.RankDescent
import BSDTrackA.RatDescent
import BSDTrackA.Statement
import BsdB.RankZero

/-!
# Track B: the Mordell–Weil rank of `y² = x³ - 36x` is `1`

Complete 2-descent (Track A's `two_pow_rank_add_two`): the image of
`P ↦ (x, x - 6)` in `(ℚˣ/ℚˣ²)²` is exactly the 8 classes coming from the 2-torsion and the
point `(-3, 9)`. The other 56 candidate classes are excluded by the sign of `x(x-6)(x+6)` or by
a conic `aX² + bY² = cZ²` with no non-trivial solution modulo `9` (checked by `decide`).
-/

namespace BsdB

open WeierstrassCurve BSDTrackA

/-- `E₃₆ : y² = x³ - 36x` (the congruent-number curve for `n = 6`). -/
def E₃₆ : WeierstrassCurve ℚ := { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -36, a₆ := 0 }

lemma E₃₆_isRoots : IsRoots E₃₆ 0 6 (-6) := by
  constructor <;> simp [E₃₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;>
    norm_num

lemma E₃₆_equation_iff (x y : ℚ) :
    E₃₆.toAffine.Equation x y ↔ y ^ 2 = x * (x - 6) * (x + 6) := by
  rw [Affine.equation_iff]; simp [E₃₆]; constructor <;> intro h <;> linear_combination h

/-! ### Conics without rational points -/

lemma three_dvd_of_val {X : ℤ} (h : 3 ∣ (X : ZMod 9).val) : 3 ∣ X := by
  have hv := ZMod.val_intCast (n := 9) X
  obtain ⟨k, hk⟩ := h
  have : ((X : ZMod 9).val : ℤ) = 3 * k := by exact_mod_cast hk
  omega

lemma no_conic (a b c : ℤ)
    (hdec : ∀ X Y Z : ZMod 9, (a : ZMod 9) * X ^ 2 + (b : ZMod 9) * Y ^ 2 = (c : ZMod 9) * Z ^ 2 →
      3 ∣ X.val ∧ 3 ∣ Y.val ∧ 3 ∣ Z.val) :
    ∀ n : ℕ, ∀ X Y Z : ℤ, Z.natAbs = n → Z ≠ 0 → a * X ^ 2 + b * Y ^ 2 = c * Z ^ 2 → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X Y Z hn hZ h
    have hc := congrArg (Int.cast : ℤ → ZMod 9) h
    push_cast at hc
    have hm := hdec X Y Z hc
    obtain ⟨x1, rfl⟩ := three_dvd_of_val hm.1
    obtain ⟨y1, rfl⟩ := three_dvd_of_val hm.2.1
    obtain ⟨z1, rfl⟩ := three_dvd_of_val hm.2.2
    have hz1 : z1 ≠ 0 := by rintro rfl; simp at hZ
    refine ih z1.natAbs ?_ x1 y1 z1 rfl hz1 ?_
    · rw [← hn, Int.natAbs_mul]
      have := Int.natAbs_pos.mpr hz1
      simp only [Int.reduceAbs]
      omega
    · have : (9 : ℤ) * (a * x1 ^ 2 + b * y1 ^ 2) = 9 * (c * z1 ^ 2) := by linear_combination h
      exact mul_left_cancel₀ (by norm_num) this

lemma no_conic_rat (a b c : ℤ)
    (hdec : ∀ X Y Z : ZMod 9, (a : ZMod 9) * X ^ 2 + (b : ZMod 9) * Y ^ 2 = (c : ZMod 9) * Z ^ 2 →
      3 ∣ X.val ∧ 3 ∣ Y.val ∧ 3 ∣ Z.val)
    (t s : ℚ) (h : (a : ℚ) * t ^ 2 + (b : ℚ) * s ^ 2 = c) : False := by
  have ht : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_nz
  have hs : (s.den : ℚ) ≠ 0 := by exact_mod_cast s.den_nz
  have e : (a : ℚ) * ((t.num * s.den : ℤ) : ℚ) ^ 2 + b * ((s.num * t.den : ℤ) : ℚ) ^ 2 =
      c * ((t.den * s.den : ℤ) : ℚ) ^ 2 := by
    push_cast
    rw [← Rat.mul_den_eq_num t, ← Rat.mul_den_eq_num s]
    linear_combination ((t.den : ℚ) * s.den) ^ 2 * h
  have e' : a * (t.num * s.den) ^ 2 + b * (s.num * t.den) ^ 2 = c * (t.den * s.den : ℤ) ^ 2 := by
    exact_mod_cast e
  exact no_conic a b c hdec _ _ _ _ rfl (by simp [t.den_nz, s.den_nz]) e'

lemma sign_contra {x y : ℚ} (hy : y ^ 2 = x * (x - 6) * (x + 6))
    (h : (0 < x ∧ x - 6 < 0) ∨ (x < 0 ∧ 0 < x - 6)) : False := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have : x * (x - 6) * (x + 6) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 h2) (by linarith)
    nlinarith [sq_nonneg y]
  · linarith

/-! ### Square-free parts -/

lemma padicValRat_eq_zero_of_coprime6 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {n : ℕ} (hn : n = 6 ∨ n = 12) : padicValRat p (n : ℚ) = 0 := by
  rw [padicValRat.of_nat]
  have hpp : p.Prime := Fact.out
  have : ¬ p ∣ n := by
    intro hd
    rcases hn with rfl | rfl
    · have := (Nat.Prime.dvd_mul hpp).mp (show p ∣ 2 * 3 by simpa using hd)
      rcases this with h | h
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h)
      · exact hp3 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).mp h)
    · have := (Nat.Prime.dvd_mul hpp).mp (show p ∣ 2 * 6 by simpa using hd)
      rcases this with h | h
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h)
      · have := (Nat.Prime.dvd_mul hpp).mp (show p ∣ 2 * 3 by simpa using h)
        rcases this with h | h
        · exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h)
        · exact hp3 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).mp h)
  simp [multiplicity_eq_zero_of_not_dvd this]

/-- The square-free set `{±1, ±2, ±3, ±6}`. -/
def D6 : Finset ℤ := {1, -1, 2, -2, 3, -3, 6, -6}

lemma sqfree_part {q : ℚ} (hq : q ≠ 0)
    (hS : ∀ p : ℕ, (hp : p.Prime) → p ≠ 2 → p ≠ 3 → have := Fact.mk hp; Even (padicValRat p q)) :
    ∃ d ∈ D6, ∃ t : ℚ, t ≠ 0 ∧ q = d * t ^ 2 := by
  obtain ⟨r, d, hrd, hd⟩ := IsFractionRing.exists_sq_mul_squarefree ℤ q
  simp only [algebraMap_int_eq, eq_intCast] at hrd
  have hr : r ≠ 0 := by rintro rfl; simp at hrd; exact hq hrd.symm
  have hd0 : (d : ℚ) ≠ 0 := by rintro h0; rw [h0, mul_zero] at hrd; exact hq hrd.symm
  refine ⟨d, ?_, r, hr, by rw [← hrd]; ring⟩
  have hsq : Squarefree d.natAbs := Int.squarefree_natAbs.2 hd
  have hsub : d.natAbs.primeFactors ⊆ ({2, 3} : Finset ℕ) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    by_contra hpS
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpS
    have := Fact.mk hpp
    have hev := hS p hpp hpS.1 hpS.2
    rw [← hrd, padicValRat.mul (pow_ne_zero 2 hr) hd0, padicValRat.pow,
      padicValRat.of_int, padicValInt] at hev
    have h1 : multiplicity p d.natAbs = 1 := by
      rw [← Nat.factorization_def _ hpp]
      exact Nat.factorization_eq_one_of_squarefree hsq hpp hpd
    rw [h1] at hev
    obtain ⟨k, hk⟩ := hev
    push_cast at hk
    omega
  have hdvd : d.natAbs ∣ 6 := by
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    calc ∏ p ∈ d.natAbs.primeFactors, p ∣ ∏ p ∈ ({2, 3} : Finset ℕ), p :=
          Finset.prod_dvd_prod_of_subset _ _ _ hsub
      _ = 6 := by decide
  have hmem : d.natAbs ∈ Nat.divisors 6 := Nat.mem_divisors.2 ⟨hdvd, by norm_num⟩
  have h6 : Nat.divisors 6 = {1, 2, 3, 6} := by decide
  rw [h6] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  simp only [D6, Finset.mem_insert, Finset.mem_singleton]
  omega

lemma v_six {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    padicValRat p (6 : ℚ) = 0 := by
  have := padicValRat_eq_zero_of_coprime6 (p := p) hp2 hp3 (n := 6) (Or.inl rfl)
  exact_mod_cast this

lemma v_twelve {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    padicValRat p (12 : ℚ) = 0 := by
  have := padicValRat_eq_zero_of_coprime6 (p := p) hp2 hp3 (n := 12) (Or.inr rfl)
  exact_mod_cast this

lemma even_val_x {x y : ℚ} (hy : y ^ 2 = x * (x - 6) * (x + 6)) (hx : x ≠ 0) :
    ∀ p : ℕ, (hp : p.Prime) → p ≠ 2 → p ≠ 3 → have := Fact.mk hp; Even (padicValRat p x) := by
  intro p hp hp2 hp3
  have := Fact.mk hp
  have v6 := v_six (p := p) hp2 hp3
  have h := even_padicValRat_sub (p := p) (e := 0) (e' := 6) (e'' := -6) (x := x) (y := y)
    (by rw [hy]; ring) hx (by simp) (by rw [v6]) (by rw [padicValRat.neg, v6])
    (by rw [show (0 : ℚ) - 6 = -6 by norm_num, padicValRat.neg, v6])
    (by rw [show (0 : ℚ) - -6 = 6 by norm_num, v6])
    (by norm_num) (by norm_num)
  simpa using h

lemma even_val_x6 {x y : ℚ} (hy : y ^ 2 = x * (x - 6) * (x + 6)) (hx : x ≠ 6) :
    ∀ p : ℕ, (hp : p.Prime) → p ≠ 2 → p ≠ 3 → have := Fact.mk hp; Even (padicValRat p (x - 6)) := by
  intro p hp hp2 hp3
  have := Fact.mk hp
  have v6 := v_six (p := p) hp2 hp3
  have v12 := v_twelve (p := p) hp2 hp3
  exact even_padicValRat_sub (p := p) (e := 6) (e' := 0) (e'' := -6) (x := x) (y := y)
    (by rw [hy]; ring) hx (by rw [v6]) (by simp) (by rw [padicValRat.neg, v6])
    (by rw [show (6 : ℚ) - 0 = 6 by norm_num, v6])
    (by rw [show (6 : ℚ) - -6 = 12 by norm_num, v12])
    (by norm_num) (by norm_num)

/-! ### The image of the descent map -/

def L6 : List (ℤ × ℤ) := [(1, 1), (-1, -6), (6, 2), (-6, -3), (-3, -1), (3, 6), (-2, -2), (2, 3)]

open Classical in
noncomputable def A6 : Finset (Additive (SqClass ℚ) × Additive (SqClass ℚ)) :=
  (L6.map fun p ↦ (Additive.ofMul (sqClass (p.1 : ℚ)), Additive.ofMul (sqClass (p.2 : ℚ)))).toFinset

lemma memA (d1 d2 : ℤ) (h : (d1, d2) ∈ L6) :
    (Additive.ofMul (sqClass (d1 : ℚ)), Additive.ofMul (sqClass (d2 : ℚ))) ∈ A6 := by
  classical
  unfold A6
  rw [List.mem_toFinset]
  exact List.mem_map.mpr ⟨_, h, rfl⟩

lemma card_A6 : A6.card ≤ 8 := by
  classical
  unfold A6
  exact (List.toFinset_card_le _).trans (by simp [L6])

lemma h12 : (0 : ℚ) ≠ 6 := by norm_num
lemma h13 : (0 : ℚ) ≠ -6 := by norm_num
lemma h23 : (6 : ℚ) ≠ -6 := by norm_num

noncomputable abbrev desc36 :=
  descentHom E₃₆ 0 6 (-6) E₃₆_isRoots two_ne_zero h12 h13 h23

lemma desc36_apply (P : E₃₆.toAffine.Point) :
    desc36 P = (Additive.ofMul (deltaPt E₃₆ 0 6 (-6) P), Additive.ofMul (deltaPt E₃₆ 6 0 (-6) P)) :=
  rfl

lemma desc36_some {x y : ℚ} (h : E₃₆.toAffine.Nonsingular x y) (hx0 : x ≠ 0) (hx6 : x ≠ 6) :
    desc36 (.some x y h) = (Additive.ofMul (sqClass x), Additive.ofMul (sqClass (x - 6))) := by
  rw [desc36_apply, deltaPt_some, deltaPt_some, delta_of_ne hx0, delta_of_ne hx6, sub_zero]

lemma sqClass_int_mul_sq {d : ℤ} {t : ℚ} (hd : d ∈ D6) (ht : t ≠ 0) :
    sqClass ((d : ℚ) * t ^ 2) = sqClass (d : ℚ) := by
  apply sqClass_mul_sq _ ht
  simp only [D6, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem desc36_mem (P : E₃₆.toAffine.Point) : desc36 P ∈ A6 := by
  rcases P with _ | ⟨x, y, h⟩
  · have h1 : sqClass ((1 : ℤ) : ℚ) = 1 := by simpa using sqClass_sq (1 : ℚ)
    have := memA 1 1 (by decide)
    rw [h1] at this
    exact this
  have hy := (E₃₆_equation_iff x y).mp h.1
  by_cases hx0 : x = 0
  · subst hx0
    have := memA (-1) (-6) (by decide)
    have e1 : sqClass ((0 - 6) * (0 - -6) : ℚ) = sqClass ((-1 : ℤ) : ℚ) := by
      rw [show ((0 - 6) * (0 - -6) : ℚ) = (-1 : ℚ) * 6 ^ 2 by norm_num]
      push_cast; exact sqClass_mul_sq (by norm_num) (by norm_num)
    rw [desc36_apply, deltaPt_some, deltaPt_some, delta_self,
      delta_of_ne (show (0 : ℚ) ≠ 6 by norm_num), e1]
    convert this using 4; push_cast; ring
  by_cases hx6 : x = 6
  · subst hx6
    have := memA 6 2 (by decide)
    have e2 : sqClass ((6 - 0) * (6 - -6) : ℚ) = sqClass ((2 : ℤ) : ℚ) := by
      rw [show ((6 - 0) * (6 - -6) : ℚ) = (2 : ℚ) * 6 ^ 2 by norm_num]
      push_cast; exact sqClass_mul_sq (by norm_num) (by norm_num)
    rw [desc36_apply, deltaPt_some, deltaPt_some, delta_self,
      delta_of_ne (show (6 : ℚ) ≠ 0 by norm_num), e2]
    convert this using 4; push_cast; ring
  rw [desc36_some h hx0 hx6]
  obtain ⟨d2, hD2, s, hs, hx6'⟩ := sqfree_part (sub_ne_zero.mpr hx6) (even_val_x6 hy hx6)
  obtain ⟨d1, hD1, t, ht, hx⟩ := sqfree_part hx0 (even_val_x hy hx0)
  rw [hx6', hx, sqClass_int_mul_sq hD1 ht, sqClass_int_mul_sq hD2 hs]
  subst hx
  have hd1 : (d1 : ℚ) ≠ 0 := by
    simp only [D6, Finset.mem_insert, Finset.mem_singleton] at hD1
    rcases hD1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hd2 : (d2 : ℚ) ≠ 0 := by
    simp only [D6, Finset.mem_insert, Finset.mem_singleton] at hD2
    rcases hD2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  obtain ⟨Q, hR⟩ : ∃ Q : ℚ, (d1 : ℚ) * t ^ 2 + 6 = d1 * d2 * Q ^ 2 := by
    refine ⟨y / (d1 * d2 * t * s), ?_⟩
    have hden : ((d1 : ℚ) * d2 * t * s) ^ 2 ≠ 0 := pow_ne_zero 2 (by simp [hd1, hd2, ht, hs])
    rw [div_pow, mul_div_assoc', eq_div_iff hden, hy]
    linear_combination (-(d1 : ℚ) ^ 2 * d2 * t ^ 2 * (d1 * t ^ 2 + 6)) * hx6'
  simp only [D6, Finset.mem_insert, Finset.mem_singleton] at hD1 hD2
  rcases hD1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hD2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    push_cast at hx6' hy hR
  · exact memA _ _ (by decide)
  · exact (sign_contra hy (by first | (left; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_rat (1) (-2) 6 (by decide) t s (by push_cast; linear_combination hx6')).elim
  · exact (sign_contra hy (by first | (left; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_rat (3) (-1) 6 (by decide) (1 * Q) t (by push_cast; linear_combination -hR)).elim
  · exact (sign_contra hy (by first | (left; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_rat (1) (-6) 6 (by decide) t s (by push_cast; linear_combination hx6')).elim
  · exact (sign_contra hy (by first | (left; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (sign_contra hy (by first | (left; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_rat (1) (1) 6 (by decide) (1 * Q) t (by push_cast; linear_combination -hR)).elim
  · exact (sign_contra hy (by first | (left; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_rat (-1) (2) 6 (by decide) t s (by push_cast; linear_combination hx6')).elim
  · exact (sign_contra hy (by first | (left; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_rat (-1) (3) 6 (by decide) t s (by push_cast; linear_combination hx6')).elim
  · exact (sign_contra hy (by first | (left; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact memA _ _ (by decide)
  · exact (no_conic_rat (2) (-1) 6 (by decide) t s (by push_cast; linear_combination hx6')).elim
  · exact (sign_contra hy (by first | (left; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_rat (1) (-2) 6 (by decide) (2 * Q) t (by push_cast; linear_combination -hR)).elim
  · exact (sign_contra hy (by first | (left; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact memA _ _ (by decide)
  · exact (sign_contra hy (by first | (left; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_rat (2) (-6) 6 (by decide) t s (by push_cast; linear_combination hx6')).elim
  · exact (sign_contra hy (by first | (left; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (sign_contra hy (by first | (left; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_rat (-2) (1) 6 (by decide) t s (by push_cast; linear_combination hx6')).elim
  · exact (sign_contra hy (by first | (left; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact memA _ _ (by decide)
  · exact (sign_contra hy (by first | (left; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_rat (-2) (3) 6 (by decide) t s (by push_cast; linear_combination hx6')).elim
  · exact (sign_contra hy (by first | (left; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_rat (3) (2) 6 (by decide) (2 * Q) t (by push_cast; linear_combination -hR)).elim
  · exact (no_conic_rat (3) (-1) 6 (by decide) t s (by push_cast; linear_combination hx6')).elim
  · exact (sign_contra hy (by first | (left; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_rat (3) (-2) 6 (by decide) t s (by push_cast; linear_combination hx6')).elim
  · exact (sign_contra hy (by first | (left; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_rat (1) (-3) 12 (by decide) (3 * Q) s (by push_cast; linear_combination -hR + hx6')).elim
  · exact (sign_contra hy (by first | (left; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact memA _ _ (by decide)
  · exact (sign_contra hy (by first | (left; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (sign_contra hy (by first | (left; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact memA _ _ (by decide)
  · exact (sign_contra hy (by first | (left; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_rat (6) (2) 12 (by decide) (1 * Q) s (by push_cast; linear_combination -hR + hx6')).elim
  · exact (sign_contra hy (by first | (left; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_rat (1) (3) 6 (by decide) (3 * Q) t (by push_cast; linear_combination -hR)).elim
  · exact (sign_contra hy (by first | (left; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_rat (2) (3) 6 (by decide) (3 * Q) t (by push_cast; linear_combination -hR)).elim
  · exact (no_conic_rat (6) (-1) 12 (by decide) (1 * Q) s (by push_cast; linear_combination -hR + hx6')).elim
  · exact (sign_contra hy (by first | (left; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact memA _ _ (by decide)
  · exact (sign_contra hy (by first | (left; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_rat (2) (-6) 6 (by decide) (3 * Q) t (by push_cast; linear_combination -hR)).elim
  · exact (sign_contra hy (by first | (left; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_rat (1) (-6) 6 (by decide) (6 * Q) t (by push_cast; linear_combination -hR)).elim
  · exact (sign_contra hy (by first | (left; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (sign_contra hy (by first | (left; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_rat (-6) (1) 6 (by decide) t s (by push_cast; linear_combination hx6')).elim
  · exact (sign_contra hy (by first | (left; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_rat (-6) (2) 6 (by decide) t s (by push_cast; linear_combination hx6')).elim
  · exact (sign_contra hy (by first | (left; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact memA _ _ (by decide)
  · exact (sign_contra hy (by first | (left; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hx6', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_rat (1) (6) 12 (by decide) (6 * Q) s (by push_cast; linear_combination -hR + hx6')).elim

/-! ### Lower bound: five distinct classes -/

lemma E₃₆_Δ : E₃₆.Δ = 2985984 := by
  simp [E₃₆, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]; norm_num

instance : E₃₆.IsElliptic := ⟨by rw [E₃₆_Δ]; exact Ne.isUnit (by norm_num)⟩

lemma E₃₆_ns {x y : ℚ} (h : y ^ 2 = x * (x - 6) * (x + 6)) : E₃₆.toAffine.Nonsingular x y :=
  Affine.equation_iff_nonsingular.mp ((E₃₆_equation_iff x y).mpr h)

/-- `O, (0,0), (6,0), (-6,0), (-3,9)`. -/
noncomputable def pts36 : Fin 5 → E₃₆.toAffine.Point :=
  ![0, .some 0 0 (E₃₆_ns (by norm_num)), .some 6 0 (E₃₆_ns (by norm_num)),
    .some (-6) 0 (E₃₆_ns (by norm_num)), .some (-3) 9 (E₃₆_ns (by norm_num))]

def v36 : Fin 5 → ℚ := ![1, -1, 6, -6, -3]

lemma desc36_pts_fst (i : Fin 5) : (desc36 (pts36 i)).1 = Additive.ofMul (sqClass (v36 i)) := by
  fin_cases i
  · show Additive.ofMul (1 : SqClass ℚ) = _
    simp [v36, show sqClass (1 : ℚ) = 1 by simpa using sqClass_sq (1 : ℚ)]
  · show Additive.ofMul (delta 0 6 (-6) 0) = _
    rw [delta_self, show ((0 : ℚ) - 6) * (0 - -6) = (-1) * 6 ^ 2 by norm_num,
      sqClass_mul_sq (by norm_num) (by norm_num)]
    rfl
  · show Additive.ofMul (delta 0 6 (-6) 6) = _
    rw [delta_of_ne (by norm_num)]; simp [v36]
  · show Additive.ofMul (delta 0 6 (-6) (-6)) = _
    rw [delta_of_ne (by norm_num)]; simp [v36]
  · show Additive.ofMul (delta 0 6 (-6) (-3)) = _
    rw [delta_of_ne (by norm_num)]; simp [v36]

lemma sqClass_ne {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (h : ∀ r : ℚ, r ^ 2 ≠ a * b) :
    sqClass a ≠ sqClass b := by
  intro e
  have : sqClass (a * b) = 1 := by rw [sqClass_mul ha hb, e, SqClass.mul_self]
  obtain ⟨r, hr⟩ := (sqClass_eq_one_iff (mul_ne_zero ha hb)).mp this
  exact h r hr

lemma not_sq_int (n : ℤ) (hn : ∀ m : ℤ, m ^ 2 ≠ n) (r : ℚ) : r ^ 2 ≠ (n : ℚ) := by
  intro h
  obtain ⟨m, rfl⟩ := Rat.exists_int_of_sq_eq_int h
  exact hn m (by exact_mod_cast h)

lemma v36_injective : Function.Injective fun i ↦ sqClass (v36 i) := by
  have h6 : ∀ m : ℤ, m ^ 2 ≠ 6 := by
    intro m h
    have : m ≤ 3 := by nlinarith
    have : -3 ≤ m := by nlinarith
    interval_cases m <;> omega
  have h3 : ∀ m : ℤ, m ^ 2 ≠ 3 := by
    intro m h
    have : m ≤ 2 := by nlinarith
    have : -2 ≤ m := by nlinarith
    interval_cases m <;> omega
  have h18 : ∀ m : ℤ, m ^ 2 ≠ 18 := by
    intro m h
    have : m ≤ 5 := by nlinarith
    have : -5 ≤ m := by nlinarith
    interval_cases m <;> omega
  have key : ∀ a b : ℚ, a ≠ 0 → b ≠ 0 → (a * b < 0 ∨ a * b = 6 ∨ a * b = 3 ∨ a * b = 18) →
      sqClass a ≠ sqClass b := by
    intro a b ha hb hab
    apply sqClass_ne ha hb
    intro r hr
    rcases hab with h | h | h | h
    · nlinarith [sq_nonneg r]
    · exact not_sq_int 6 h6 r (by rw [hr, h]; norm_num)
    · exact not_sq_int 3 h3 r (by rw [hr, h]; norm_num)
    · exact not_sq_int 18 h18 r (by rw [hr, h]; norm_num)
  intro i j hij
  simp only at hij
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso; revert hij; simp only [v36, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val]; apply key <;> norm_num)

/-- **The Mordell–Weil rank of `y² = x³ - 36x` is `1`.** -/
theorem E₃₆_rank : Module.finrank ℤ E₃₆.toAffine.Point = 1 := by
  have hup := rank_le_of_range_subset E₃₆_isRoots h12 h13 h23 A6 desc36_mem
  have heq := two_pow_rank_add_two E₃₆_isRoots h12 h13 h23
  have hfin : Finite (Set.range desc36) :=
    (A6.finite_toSet.subset (by rintro _ ⟨P, rfl⟩; exact desc36_mem P)).to_subtype
  let f : Fin 5 → Set.range desc36 := fun i ↦ ⟨desc36 (pts36 i), ⟨_, rfl⟩⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply v36_injective
    have := congrArg (fun z : Set.range desc36 ↦ Additive.toMul (z.1.1)) hij
    simpa [f, desc36_pts_fst] using this
  have hlow : 5 ≤ Nat.card (Set.range desc36) := by
    simpa using Nat.card_le_card_of_injective f hf
  have h8 := card_A6
  set r := Module.finrank ℤ E₃₆.toAffine.Point
  have hlow' : 5 ≤ 2 ^ (r + 2) := by rw [heq]; exact hlow
  have hup' : 2 ^ (r + 2) ≤ 8 := hup.trans h8
  rcases r with _ | _ | r
  · norm_num at hlow'
  · rfl
  · have := Nat.pow_le_pow_right (show 1 ≤ 2 by norm_num) (show 4 ≤ r + 1 + 1 + 2 by omega)
    norm_num at this
    omega

/-- In Track A's notation: `mwRank E₃₆ = 1`. -/
theorem mwRank_E₃₆ : mwRank E₃₆ = 1 := E₃₆_rank

end BsdB
