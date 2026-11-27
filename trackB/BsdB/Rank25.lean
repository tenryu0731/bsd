import BSDTrackA.RankDescent
import BSDTrackA.Statement
import BsdB.Rank36
import BsdB.CNDescent

/-!
# Track B: the Mordell–Weil rank of `y² = x³ - 25x` is `1`

Complete 2-descent (Track A's `two_pow_rank_add_two`): the image of `P ↦ (x, x - 5)` in
`(ℚˣ/ℚˣ²)²` is exactly the 8 classes coming from the 2-torsion and the point `(-4, 6)`.
The other 56 candidate classes are excluded by the sign of `x(x-5)(x+5)` or by a conic
`aX² + bY² = cZ²` with no non-trivial solution modulo `8` or `16` (checked by `decide`).
This file is produced by the Track B descent generator.
-/

namespace BsdB

open WeierstrassCurve BSDTrackA

/-- `E₂₅ : y² = x³ - 25x` (the congruent-number curve for `n = 5`). -/
def E₂₅ : WeierstrassCurve ℚ := { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -25, a₆ := 0 }

lemma E₂₅_isRoots : IsRoots E₂₅ 0 5 (-5) := by
  constructor <;> simp [E₂₅, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;>
    norm_num

lemma E₂₅_equation_iff (x y : ℚ) :
    E₂₅.toAffine.Equation x y ↔ y ^ 2 = x * (x - 5) * (x + 5) := by
  rw [Affine.equation_iff]; simp [E₂₅]; constructor <;> intro h <;> linear_combination h

/-- The square-free set `{1, -1, 2, -2, 5, -5, 10, -10}`. -/
def D25 : Finset ℤ := {1, -1, 2, -2, 5, -5, 10, -10}

lemma mem_D25 {d : ℤ} (h : d.natAbs ∣ 2 * 5) : d ∈ D25 := by
  have hmem : d.natAbs ∈ Nat.divisors (2 * 5) := Nat.mem_divisors.2 ⟨h, by norm_num⟩
  have h' : Nat.divisors (2 * 5) = {1, 2, 5, 10} := by decide
  rw [h'] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  simp only [D25, Finset.mem_insert, Finset.mem_singleton]
  omega

def L25 : List (ℤ × ℤ) := [(1, 1), (-1, -5), (5, 2), (-5, -10), (-1, -1), (1, 5), (-5, -2), (5, 10)]

open Classical in
noncomputable def A25 : Finset (Additive (SqClass ℚ) × Additive (SqClass ℚ)) :=
  (L25.map fun p ↦ (Additive.ofMul (sqClass (p.1 : ℚ)), Additive.ofMul (sqClass (p.2 : ℚ)))).toFinset

lemma memA25 (d1 d2 : ℤ) (h : (d1, d2) ∈ L25) :
    (Additive.ofMul (sqClass (d1 : ℚ)), Additive.ofMul (sqClass (d2 : ℚ))) ∈ A25 := by
  classical
  unfold A25
  rw [List.mem_toFinset]
  exact List.mem_map.mpr ⟨_, h, rfl⟩

lemma card_A25 : A25.card ≤ 8 := by
  classical
  unfold A25
  exact (List.toFinset_card_le _).trans (by simp [L25])

lemma h12_25 : (0 : ℚ) ≠ 5 := by norm_num
lemma h13_25 : (0 : ℚ) ≠ -5 := by norm_num
lemma h23_25 : (5 : ℚ) ≠ -5 := by norm_num

noncomputable abbrev desc25 :=
  descentHom E₂₅ 0 5 (-5) E₂₅_isRoots two_ne_zero h12_25 h13_25 h23_25

lemma desc25_apply (P : E₂₅.toAffine.Point) :
    desc25 P = (Additive.ofMul (deltaPt E₂₅ 0 5 (-5) P), Additive.ofMul (deltaPt E₂₅ 5 0 (-5) P)) :=
  rfl

lemma desc25_some {x y : ℚ} (h : E₂₅.toAffine.Nonsingular x y) (hx0 : x ≠ 0) (hxn : x ≠ 5) :
    desc25 (.some x y h) = (Additive.ofMul (sqClass x), Additive.ofMul (sqClass (x - 5))) := by
  rw [desc25_apply, deltaPt_some, deltaPt_some, delta_of_ne hx0, delta_of_ne hxn, sub_zero]

lemma sqClass_int_mul_sq_25 {d : ℤ} {t : ℚ} (hd : d ∈ D25) (ht : t ≠ 0) :
    sqClass ((d : ℚ) * t ^ 2) = sqClass (d : ℚ) := by
  apply sqClass_mul_sq _ ht
  simp only [D25, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem desc25_mem (P : E₂₅.toAffine.Point) : desc25 P ∈ A25 := by
  rcases P with _ | ⟨x, y, h⟩
  · have h1 : sqClass ((1 : ℤ) : ℚ) = 1 := by simpa using sqClass_sq (1 : ℚ)
    have := memA25 1 1 (by decide)
    rw [h1] at this
    exact this
  have hy := (E₂₅_equation_iff x y).mp h.1
  have hy' : y ^ 2 = x * (x - ((5 : ℕ) : ℚ)) * (x + ((5 : ℕ) : ℚ)) := by exact_mod_cast hy
  by_cases hx0 : x = 0
  · subst hx0
    have := memA25 (-1) (-5)
      (by decide)
    have e1 : sqClass ((0 - 5) * (0 - -5) : ℚ) = sqClass ((-1 : ℤ) : ℚ) := by
      rw [show ((0 - 5) * (0 - -5) : ℚ) = (-1 : ℚ) * 5 ^ 2 by norm_num]
      push_cast; exact sqClass_mul_sq (by norm_num) (by norm_num)
    rw [desc25_apply, deltaPt_some, deltaPt_some, delta_self,
      delta_of_ne (show (0 : ℚ) ≠ 5 by norm_num), e1]
    convert this using 4; push_cast; ring
  by_cases hxn : x = 5
  · subst hxn
    have := memA25 5 2 (by decide)
    have e2 : sqClass ((5 - 0) * (5 - -5) : ℚ) = sqClass ((2 : ℤ) : ℚ) := by
      rw [show ((5 - 0) * (5 - -5) : ℚ) = (2 : ℚ) * 5 ^ 2 by norm_num]
      push_cast; exact sqClass_mul_sq (by norm_num) (by norm_num)
    rw [desc25_apply, deltaPt_some, deltaPt_some, delta_self,
      delta_of_ne (show (5 : ℚ) ≠ 0 by norm_num), e2]
    convert this using 4; push_cast; ring
  rw [desc25_some h hx0 hxn]
  obtain ⟨d2, hD2, s, hs, hxn'⟩ := sqfree_part_N (2 * 5) (by norm_num) (sub_ne_zero.mpr hxn)
    (by have := even_val_xn_n 5 hy' (by exact_mod_cast hxn) (by norm_num); exact_mod_cast this)
  obtain ⟨d1, hD1, t, ht, hx⟩ := sqfree_part_N (2 * 5) (by norm_num) hx0
    (even_val_x_n 5 hy' hx0 (by norm_num))
  replace hD1 := mem_D25 hD1
  replace hD2 := mem_D25 hD2
  rw [hxn', hx, sqClass_int_mul_sq_25 hD1 ht, sqClass_int_mul_sq_25 hD2 hs]
  subst hx
  have hd1 : (d1 : ℚ) ≠ 0 := by
    simp only [D25, Finset.mem_insert, Finset.mem_singleton] at hD1
    rcases hD1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hd2 : (d2 : ℚ) ≠ 0 := by
    simp only [D25, Finset.mem_insert, Finset.mem_singleton] at hD2
    rcases hD2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  obtain ⟨Q, hR⟩ : ∃ Q : ℚ, (d1 : ℚ) * t ^ 2 + 5 = d1 * d2 * Q ^ 2 := by
    refine ⟨y / (d1 * d2 * t * s), ?_⟩
    have hden : ((d1 : ℚ) * d2 * t * s) ^ 2 ≠ 0 := pow_ne_zero 2 (by simp [hd1, hd2, ht, hs])
    rw [div_pow, mul_div_assoc', eq_div_iff hden, hy]
    linear_combination (-(d1 : ℚ) ^ 2 * d2 * t ^ 2 * (d1 * t ^ 2 + 5)) * hxn'
  clear hy'
  simp only [D25, Finset.mem_insert, Finset.mem_singleton] at hD1 hD2
  rcases hD1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hD2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    push_cast at hxn' hy hR
  · exact memA25 _ _ (by decide)
  · exact (sign_contra_n (n := 5) (by norm_num) hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_mod_rat 8 2 (by norm_num) (by norm_num) (1) (-2) 5 (by decide) t s (by push_cast; linear_combination hxn')).elim
  · exact (sign_contra_n (n := 5) (by norm_num) hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact memA25 _ _ (by decide)
  · exact (sign_contra_n (n := 5) (by norm_num) hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_mod_rat 8 2 (by norm_num) (by norm_num) (1) (-10) 5 (by decide) t s (by push_cast; linear_combination hxn')).elim
  · exact (sign_contra_n (n := 5) (by norm_num) hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (sign_contra_n (n := 5) (by norm_num) hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact memA25 _ _ (by decide)
  · exact (sign_contra_n (n := 5) (by norm_num) hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_mod_rat 8 2 (by norm_num) (by norm_num) (-1) (2) 5 (by decide) t s (by push_cast; linear_combination hxn')).elim
  · exact (sign_contra_n (n := 5) (by norm_num) hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact memA25 _ _ (by decide)
  · exact (sign_contra_n (n := 5) (by norm_num) hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_mod_rat 8 2 (by norm_num) (by norm_num) (-1) (10) 5 (by decide) t s (by push_cast; linear_combination hxn')).elim
  · exact (no_conic_mod_rat 8 2 (by norm_num) (by norm_num) (2) (-1) 5 (by decide) t s (by push_cast; linear_combination hxn')).elim
  · exact (sign_contra_n (n := 5) (by norm_num) hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_mod_rat 8 2 (by norm_num) (by norm_num) (1) (-2) 5 (by decide) (2 * Q) t (by push_cast; linear_combination -hR)).elim
  · exact (sign_contra_n (n := 5) (by norm_num) hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_mod_rat 16 2 (by norm_num) (by norm_num) (10) (-2) 5 (by decide) (1 * Q) t (by push_cast; linear_combination -hR)).elim
  · exact (sign_contra_n (n := 5) (by norm_num) hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_mod_rat 16 2 (by norm_num) (by norm_num) (2) (-10) 5 (by decide) t s (by push_cast; linear_combination hxn')).elim
  · exact (sign_contra_n (n := 5) (by norm_num) hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (sign_contra_n (n := 5) (by norm_num) hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_mod_rat 8 2 (by norm_num) (by norm_num) (-2) (1) 5 (by decide) t s (by push_cast; linear_combination hxn')).elim
  · exact (sign_contra_n (n := 5) (by norm_num) hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_mod_rat 8 2 (by norm_num) (by norm_num) (1) (2) 5 (by decide) (2 * Q) t (by push_cast; linear_combination -hR)).elim
  · exact (sign_contra_n (n := 5) (by norm_num) hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_mod_rat 16 2 (by norm_num) (by norm_num) (10) (2) 5 (by decide) (1 * Q) t (by push_cast; linear_combination -hR)).elim
  · exact (sign_contra_n (n := 5) (by norm_num) hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_mod_rat 16 2 (by norm_num) (by norm_num) (-2) (10) 5 (by decide) t s (by push_cast; linear_combination hxn')).elim
  · exact (no_conic_mod_rat 8 2 (by norm_num) (by norm_num) (5) (-1) 10 (by decide) (1 * Q) s (by push_cast; linear_combination -hR + hxn')).elim
  · exact (sign_contra_n (n := 5) (by norm_num) hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact memA25 _ _ (by decide)
  · exact (sign_contra_n (n := 5) (by norm_num) hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_mod_rat 8 2 (by norm_num) (by norm_num) (1) (-5) 10 (by decide) (5 * Q) s (by push_cast; linear_combination -hR + hxn')).elim
  · exact (sign_contra_n (n := 5) (by norm_num) hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact memA25 _ _ (by decide)
  · exact (sign_contra_n (n := 5) (by norm_num) hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (sign_contra_n (n := 5) (by norm_num) hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_mod_rat 8 2 (by norm_num) (by norm_num) (5) (1) 10 (by decide) (1 * Q) s (by push_cast; linear_combination -hR + hxn')).elim
  · exact (sign_contra_n (n := 5) (by norm_num) hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact memA25 _ _ (by decide)
  · exact (sign_contra_n (n := 5) (by norm_num) hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_mod_rat 8 2 (by norm_num) (by norm_num) (1) (5) 10 (by decide) (5 * Q) s (by push_cast; linear_combination -hR + hxn')).elim
  · exact (sign_contra_n (n := 5) (by norm_num) hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact memA25 _ _ (by decide)
  · exact (no_conic_mod_rat 8 2 (by norm_num) (by norm_num) (10) (-1) 5 (by decide) t s (by push_cast; linear_combination hxn')).elim
  · exact (sign_contra_n (n := 5) (by norm_num) hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_mod_rat 16 2 (by norm_num) (by norm_num) (10) (-2) 5 (by decide) t s (by push_cast; linear_combination hxn')).elim
  · exact (sign_contra_n (n := 5) (by norm_num) hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_mod_rat 16 2 (by norm_num) (by norm_num) (2) (-10) 5 (by decide) (5 * Q) t (by push_cast; linear_combination -hR)).elim
  · exact (sign_contra_n (n := 5) (by norm_num) hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_mod_rat 8 2 (by norm_num) (by norm_num) (1) (-10) 5 (by decide) (10 * Q) t (by push_cast; linear_combination -hR)).elim
  · exact (sign_contra_n (n := 5) (by norm_num) hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (sign_contra_n (n := 5) (by norm_num) hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_mod_rat 8 2 (by norm_num) (by norm_num) (-10) (1) 5 (by decide) t s (by push_cast; linear_combination hxn')).elim
  · exact (sign_contra_n (n := 5) (by norm_num) hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_mod_rat 16 2 (by norm_num) (by norm_num) (-10) (2) 5 (by decide) t s (by push_cast; linear_combination hxn')).elim
  · exact (sign_contra_n (n := 5) (by norm_num) hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_mod_rat 16 2 (by norm_num) (by norm_num) (2) (10) 5 (by decide) (5 * Q) t (by push_cast; linear_combination -hR)).elim
  · exact (sign_contra_n (n := 5) (by norm_num) hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim
  · exact (no_conic_mod_rat 8 2 (by norm_num) (by norm_num) (1) (10) 5 (by decide) (10 * Q) t (by push_cast; linear_combination -hR)).elim

/-! ### Lower bound: five distinct classes -/

lemma E₂₅_Δ : E₂₅.Δ = 1000000 := by
  norm_num [E₂₅, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]

instance : E₂₅.IsElliptic := ⟨by rw [E₂₅_Δ]; exact Ne.isUnit (by norm_num)⟩

lemma E₂₅_ns {x y : ℚ} (h : y ^ 2 = x * (x - 5) * (x + 5)) : E₂₅.toAffine.Nonsingular x y :=
  Affine.equation_iff_nonsingular.mp ((E₂₅_equation_iff x y).mpr h)

/-- `O, (0,0), (5,0), (-5,0), (-4,6)`. -/
noncomputable def pts25 : Fin 5 → E₂₅.toAffine.Point :=
  ![0, .some 0 0 (E₂₅_ns (by norm_num)), .some 5 0 (E₂₅_ns (by norm_num)),
    .some (-5) 0 (E₂₅_ns (by norm_num)), .some (-4) 6 (E₂₅_ns (by norm_num))]

def w25 : Fin 5 → ℚ := ![1, -5, 50, -10, -9]

lemma desc25_pts_snd (i : Fin 5) :
    (desc25 (pts25 i)).2 = Additive.ofMul (sqClass (w25 i)) := by
  fin_cases i
  · show Additive.ofMul (1 : SqClass ℚ) = _
    simp [w25, show sqClass (1 : ℚ) = 1 by simpa using sqClass_sq (1 : ℚ)]
  · show Additive.ofMul (delta 5 0 (-5) 0) = _
    rw [delta_of_ne (by norm_num)]; norm_num [w25]
  · show Additive.ofMul (delta 5 0 (-5) 5) = _
    rw [delta_self]; norm_num [w25]
  · show Additive.ofMul (delta 5 0 (-5) (-5)) = _
    rw [delta_of_ne (by norm_num)]; norm_num [w25]
  · show Additive.ofMul (delta 5 0 (-5) (-4)) = _
    rw [delta_of_ne (by norm_num)]; norm_num [w25]

lemma w25_injective : Function.Injective fun i ↦ sqClass (w25 i) := by
  have h50 : ∀ m : ℤ, m ^ 2 ≠ 50 := by
    intro m h
    have : m ≤ 8 := by nlinarith
    have : -8 ≤ m := by nlinarith
    interval_cases m <;> omega
  have h45 : ∀ m : ℤ, m ^ 2 ≠ 45 := by
    intro m h
    have : m ≤ 7 := by nlinarith
    have : -7 ≤ m := by nlinarith
    interval_cases m <;> omega
  have h90 : ∀ m : ℤ, m ^ 2 ≠ 90 := by
    intro m h
    have : m ≤ 10 := by nlinarith
    have : -10 ≤ m := by nlinarith
    interval_cases m <;> omega
  have key : ∀ a b : ℚ, a ≠ 0 → b ≠ 0 → (a * b < 0 ∨ a * b = 50 ∨ a * b = 45 ∨ a * b = 90) →
      sqClass a ≠ sqClass b := by
    intro a b ha hb hab
    apply sqClass_ne ha hb
    intro r hr
    rcases hab with h | h | h | h
    · nlinarith [sq_nonneg r]
    · exact not_sq_int 50 h50 r (by rw [hr, h]; norm_num)
    · exact not_sq_int 45 h45 r (by rw [hr, h]; norm_num)
    · exact not_sq_int 90 h90 r (by rw [hr, h]; norm_num)
  intro i j hij
  simp only at hij
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso; revert hij; simp only [w25, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val]; apply key <;> norm_num)

/-- **The Mordell–Weil rank of `y² = x³ - 25x` is `1`.** -/
theorem E₂₅_rank : Module.finrank ℤ E₂₅.toAffine.Point = 1 := by
  have hup := rank_le_of_range_subset E₂₅_isRoots h12_25 h13_25 h23_25 A25 desc25_mem
  have heq := two_pow_rank_add_two E₂₅_isRoots h12_25 h13_25 h23_25
  have hfin : Finite (Set.range desc25) :=
    (A25.finite_toSet.subset (by rintro _ ⟨P, rfl⟩; exact desc25_mem P)).to_subtype
  let f : Fin 5 → Set.range desc25 := fun i ↦ ⟨desc25 (pts25 i), ⟨_, rfl⟩⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply w25_injective
    have := congrArg (fun z : Set.range desc25 ↦ Additive.toMul (z.1.2)) hij
    simpa [f, desc25_pts_snd] using this
  have hlow : 5 ≤ Nat.card (Set.range desc25) := by
    simpa using Nat.card_le_card_of_injective f hf
  have h8 := card_A25
  set r := Module.finrank ℤ E₂₅.toAffine.Point
  have hlow' : 5 ≤ 2 ^ (r + 2) := by rw [heq]; exact hlow
  have hup' : 2 ^ (r + 2) ≤ 8 := hup.trans h8
  rcases r with _ | _ | r
  · norm_num at hlow'
  · rfl
  · have := Nat.pow_le_pow_right (show 1 ≤ 2 by norm_num) (show 4 ≤ r + 1 + 1 + 2 by omega)
    norm_num at this
    omega

/-- In Track A's notation: `mwRank E₂₅ = 1`. -/
theorem mwRank_E₂₅ : mwRank E₂₅ = 1 := E₂₅_rank

end BsdB
