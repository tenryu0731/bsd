import BSDTrackA.RankDescent
import BSDTrackA.Statement
import BsdB.Rank36
import BsdB.CNDescent
import BsdB.CNCoeff

/-!
# Track B: for every prime `p ≡ 3 (mod 8)`, the curve `y² = x³ - p²x` has rank `0`

A complete 2-descent, uniform in `p` (Genocchi's theorem: such `p` are not congruent numbers).
The image of `P ↦ (x, x - p)` in `(ℚˣ/ℚˣ²)²` lies in the 4 classes of the 2-torsion. Of the 64
candidate classes `(d₁, d₂)`, `d ∈ {±1, ±2, ±p, ±2p}`, the other 60 are excluded by the sign of
`x(x - p)(x + p)`, by a conic `aX² + bY² = cZ²` with no non-trivial solution modulo `16`, or by
a pair of such conics with no common non-trivial solution modulo `8`. The coefficients involve
`p`, but only through `p mod 16 ∈ {3, 11}`, so each check is a finite `decide`.
The case analysis is produced by `tools/gen_fam.py`.
-/

namespace BsdB

open WeierstrassCurve BSDTrackA

lemma ECN_isRoots (n : ℕ) : IsRoots (ECN n) 0 n (-n) := by
  constructor <;> simp [ECN, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;>
    ring

lemma ECN_equation_iff (n : ℕ) (x y : ℚ) :
    (ECN n).toAffine.Equation x y ↔ y ^ 2 = x * (x - n) * (x + n) := by
  rw [Affine.equation_iff]; simp [ECN]; constructor <;> intro h <;> linear_combination h

section Prime3mod8

variable (p : ℕ)

/-- The square-free set `{±1, ±2, ±p, ±2p}`. -/
def DP : Finset ℤ := {1, -1, 2, -2, (p : ℤ), -(p : ℤ), 2 * (p : ℤ), -(2 * (p : ℤ))}

lemma mem_DP (hp : p.Prime) {d : ℤ} (h : d.natAbs ∣ 2 * p) : d ∈ DP p := by
  obtain ⟨y, z, hy, hz, hyz⟩ := Nat.dvd_mul.mp h
  have hy' : y = 1 ∨ y = 2 := (Nat.dvd_prime Nat.prime_two).mp hy
  have hz' : z = 1 ∨ z = p := (Nat.dvd_prime hp).mp hz
  simp only [DP, Finset.mem_insert, Finset.mem_singleton]
  rcases Int.natAbs_eq d with hd | hd <;> rw [hd, ← hyz] <;>
    rcases hy' with rfl | rfl <;> rcases hz' with rfl | rfl <;> simp

lemma DP_ne_zero (hp : p.Prime) {d : ℤ} (h : d ∈ DP p) : (d : ℚ) ≠ 0 := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  simp only [DP, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> push_cast <;>
    simp [hp0]

def LP : List (ℤ × ℤ) := [(1, 1), (-1, -(p : ℤ)), ((p : ℤ), 2), (-(p : ℤ), -(2 * (p : ℤ)))]

open Classical in
noncomputable def AP : Finset (Additive (SqClass ℚ) × Additive (SqClass ℚ)) :=
  ((LP p).map fun q ↦ (Additive.ofMul (sqClass (q.1 : ℚ)), Additive.ofMul (sqClass (q.2 : ℚ)))).toFinset

lemma memAP (d1 d2 : ℤ) (h : (d1, d2) ∈ LP p) :
    (Additive.ofMul (sqClass (d1 : ℚ)), Additive.ofMul (sqClass (d2 : ℚ))) ∈ AP p := by
  classical
  unfold AP
  rw [List.mem_toFinset]
  exact List.mem_map.mpr ⟨_, h, rfl⟩

lemma card_AP : (AP p).card ≤ 4 := by
  classical
  unfold AP
  exact (List.toFinset_card_le _).trans (by simp [LP])

variable {p}

lemma hP12 (hp : p.Prime) : (0 : ℚ) ≠ p := by
  have : (0 : ℚ) < p := by exact_mod_cast hp.pos
  exact this.ne
lemma hP13 (hp : p.Prime) : (0 : ℚ) ≠ -p := by
  have : (0 : ℚ) < p := by exact_mod_cast hp.pos
  intro h; linarith
lemma hP23 (hp : p.Prime) : (p : ℚ) ≠ -p := by
  have : (0 : ℚ) < p := by exact_mod_cast hp.pos
  intro h; linarith

noncomputable abbrev descP (hp : p.Prime) :=
  descentHom (ECN p) 0 p (-p) (ECN_isRoots p) two_ne_zero (hP12 hp) (hP13 hp) (hP23 hp)

lemma descP_apply (hp : p.Prime) (P : (ECN p).toAffine.Point) :
    descP hp P = (Additive.ofMul (deltaPt (ECN p) 0 p (-p) P),
      Additive.ofMul (deltaPt (ECN p) p 0 (-p) P)) := rfl

lemma descP_some (hp : p.Prime) {x y : ℚ} (h : (ECN p).toAffine.Nonsingular x y) (hx0 : x ≠ 0)
    (hxn : x ≠ p) :
    descP hp (.some x y h) = (Additive.ofMul (sqClass x), Additive.ofMul (sqClass (x - p))) := by
  rw [descP_apply, deltaPt_some, deltaPt_some, delta_of_ne hx0, delta_of_ne hxn, sub_zero]

set_option maxHeartbeats 20000000 in
theorem descP_mem (hp : p.Prime) (h8 : p % 8 = 3) (P : (ECN p).toAffine.Point) :
    descP hp P ∈ AP p := by
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have h8' : (p : ZMod 8) = 3 := by
    rw [← ZMod.natCast_mod, h8]; rfl
  have h16 : (p : ZMod 16) = 3 ∨ (p : ZMod 16) = 11 := by
    have : p % 16 = 3 ∨ p % 16 = 11 := by omega
    rcases this with h | h <;> [left; right] <;> rw [← ZMod.natCast_mod, h] <;> rfl
  rcases P with _ | ⟨x, y, h⟩
  · have h1 : sqClass ((1 : ℤ) : ℚ) = 1 := by simpa using sqClass_sq (1 : ℚ)
    have := memAP p 1 1 (by simp [LP])
    rw [h1] at this
    exact this
  have hy := (ECN_equation_iff p x y).mp h.1
  by_cases hx0 : x = 0
  · subst hx0
    have := memAP p (-1) (-(p : ℤ)) (by simp [LP])
    have e1 : sqClass ((0 - p) * (0 - -p) : ℚ) = sqClass ((-1 : ℤ) : ℚ) := by
      rw [show ((0 - p) * (0 - -p) : ℚ) = (-1 : ℚ) * p ^ 2 by ring]
      push_cast; exact sqClass_mul_sq (by norm_num) hp0.ne'
    rw [descP_apply, deltaPt_some, deltaPt_some, delta_self,
      delta_of_ne (show (0 : ℚ) ≠ p from hP12 hp), e1]
    convert this using 4; push_cast; ring
  by_cases hxn : x = p
  · subst hxn
    have := memAP p (p : ℤ) 2 (by simp [LP])
    have e2 : sqClass ((p - 0) * (p - -p) : ℚ) = sqClass ((2 : ℤ) : ℚ) := by
      rw [show ((p - 0) * (p - -p) : ℚ) = (2 : ℚ) * p ^ 2 by ring]
      push_cast; exact sqClass_mul_sq (by norm_num) hp0.ne'
    rw [descP_apply, deltaPt_some, deltaPt_some, delta_self,
      delta_of_ne (show (p : ℚ) ≠ 0 from (hP12 hp).symm), e2]
    convert this using 4; simp
  rw [descP_some hp h hx0 hxn]
  obtain ⟨d2, hD2, s, hs, hxn'⟩ := sqfree_part_N (2 * p) (by have := hp.pos; omega) (sub_ne_zero.mpr hxn)
    (even_val_xn_n p hy hxn hp.ne_zero)
  obtain ⟨d1, hD1, t, ht, hx⟩ := sqfree_part_N (2 * p) (by have := hp.pos; omega) hx0
    (even_val_x_n p hy hx0 hp.ne_zero)
  replace hD1 := mem_DP p hp hD1
  replace hD2 := mem_DP p hp hD2
  have hd1 := DP_ne_zero p hp hD1
  have hd2 := DP_ne_zero p hp hD2
  rw [hxn', hx, sqClass_mul_sq hd1 ht, sqClass_mul_sq hd2 hs]
  subst hx
  obtain ⟨Q, hR⟩ : ∃ Q : ℚ, (d1 : ℚ) * t ^ 2 + p = d1 * d2 * Q ^ 2 := by
    refine ⟨y / (d1 * d2 * t * s), ?_⟩
    have hden : ((d1 : ℚ) * d2 * t * s) ^ 2 ≠ 0 := pow_ne_zero 2 (by simp [hd1, hd2, ht, hs])
    rw [div_pow, mul_div_assoc', eq_div_iff hden, hy]
    linear_combination (-(d1 : ℚ) ^ 2 * d2 * t ^ 2 * (d1 * t ^ 2 + p)) * hxn'
  clear hd1 hd2
  simp only [DP, Finset.mem_insert, Finset.mem_singleton] at hD1 hD2
  rcases hD1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hD2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    push_cast at hxn' hy hR
  · exact memAP p _ _ (by simp [LP])
  · exact (sign_contra_n (n := (p : ℚ)) hp0 hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]))).elim
  · exact (no_conic_mod_rat 16 2 (by norm_num) (by norm_num) (1) (-(2)) ((p : ℤ)) (by rcases h16 with h | h <;> push_cast [h] <;> decide) t s (by push_cast; linear_combination hxn')).elim
  · exact (sign_contra_n (n := (p : ℚ)) hp0 hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]))).elim
  · exact (no_conic_mod_rat 16 2 (by norm_num) (by norm_num) (1) (-((p : ℤ))) ((p : ℤ)) (by rcases h16 with h | h <;> push_cast [h] <;> decide) t s (by push_cast; linear_combination hxn')).elim
  · exact (sign_contra_n (n := (p : ℚ)) hp0 hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]))).elim
  · exact (no_conic_mod_rat 16 2 (by norm_num) (by norm_num) (2 * (p : ℤ)) (-(1)) ((p : ℤ)) (by rcases h16 with h | h <;> push_cast [h] <;> decide) (1 * Q) t (by push_cast; linear_combination -hR)).elim
  · exact (sign_contra_n (n := (p : ℚ)) hp0 hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]))).elim
  · exact (sign_contra_n (n := (p : ℚ)) hp0 hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]))).elim
  · exact (no_conic_mod_rat 16 2 (by norm_num) (by norm_num) (1) (-(-(1))) ((p : ℤ)) (by rcases h16 with h | h <;> push_cast [h] <;> decide) (1 * Q) t (by push_cast; linear_combination -hR)).elim
  · exact (sign_contra_n (n := (p : ℚ)) hp0 hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]))).elim
  · exact (no_conic_mod_rat 16 2 (by norm_num) (by norm_num) (-(1)) (-(-(2))) ((p : ℤ)) (by rcases h16 with h | h <;> push_cast [h] <;> decide) t s (by push_cast; linear_combination hxn')).elim
  · exact (sign_contra_n (n := (p : ℚ)) hp0 hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]))).elim
  · exact memAP p _ _ (by simp [LP])
  · exact (sign_contra_n (n := (p : ℚ)) hp0 hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]))).elim
  · exact (no_conic_mod_rat 16 2 (by norm_num) (by norm_num) (-(1)) (-(-(2 * (p : ℤ)))) ((p : ℤ)) (by rcases h16 with h | h <;> push_cast [h] <;> decide) t s (by push_cast; linear_combination hxn')).elim
  · exact (no_conic_mod_rat 16 2 (by norm_num) (by norm_num) (2) (-(1)) ((p : ℤ)) (by rcases h16 with h | h <;> push_cast [h] <;> decide) t s (by push_cast; linear_combination hxn')).elim
  · exact (sign_contra_n (n := (p : ℚ)) hp0 hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]))).elim
  · exact (no_conic_mod_rat 16 2 (by norm_num) (by norm_num) (1) (-(2)) ((p : ℤ)) (by rcases h16 with h | h <;> push_cast [h] <;> decide) (2 * Q) t (by push_cast; linear_combination -hR)).elim
  · exact (sign_contra_n (n := (p : ℚ)) hp0 hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]))).elim
  · exact (no_conic_mod_rat 16 2 (by norm_num) (by norm_num) (2) (-((p : ℤ))) ((p : ℤ)) (by rcases h16 with h | h <;> push_cast [h] <;> decide) t s (by push_cast; linear_combination hxn')).elim
  · exact (sign_contra_n (n := (p : ℚ)) hp0 hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]))).elim
  · exact (no_pair_mod_rat 8 2 (by norm_num) (by norm_num) (2) (-(2 * (p : ℤ))) (p : ℤ) ((p : ℤ)) (-(2)) (by push_cast [h8']; decide) t s (2 * Q) (by push_cast; linear_combination hxn') (by push_cast; linear_combination -hR)).elim
  · exact (sign_contra_n (n := (p : ℚ)) hp0 hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]))).elim
  · exact (sign_contra_n (n := (p : ℚ)) hp0 hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]))).elim
  · exact (no_conic_mod_rat 16 2 (by norm_num) (by norm_num) (-(2)) (-(-(1))) ((p : ℤ)) (by rcases h16 with h | h <;> push_cast [h] <;> decide) t s (by push_cast; linear_combination hxn')).elim
  · exact (sign_contra_n (n := (p : ℚ)) hp0 hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]))).elim
  · exact (no_pair_mod_rat 8 2 (by norm_num) (by norm_num) (-(2)) (-(-(2))) (p : ℤ) (1) (-(-(2))) (by push_cast [h8']; decide) t s (2 * Q) (by push_cast; linear_combination hxn') (by push_cast; linear_combination -hR)).elim
  · exact (sign_contra_n (n := (p : ℚ)) hp0 hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]))).elim
  · exact (no_conic_mod_rat 16 2 (by norm_num) (by norm_num) (2 * (p : ℤ)) (-(-(2))) ((p : ℤ)) (by rcases h16 with h | h <;> push_cast [h] <;> decide) (1 * Q) t (by push_cast; linear_combination -hR)).elim
  · exact (sign_contra_n (n := (p : ℚ)) hp0 hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]))).elim
  · exact (no_conic_mod_rat 16 2 (by norm_num) (by norm_num) (-(2)) (-(-(2 * (p : ℤ)))) ((p : ℤ)) (by rcases h16 with h | h <;> push_cast [h] <;> decide) t s (by push_cast; linear_combination hxn')).elim
  · exact (no_conic_mod_rat 16 2 (by norm_num) (by norm_num) ((p : ℤ)) (-(1)) (2 * (p : ℤ)) (by rcases h16 with h | h <;> push_cast [h] <;> decide) (1 * Q) s (by push_cast; linear_combination -hR + hxn')).elim
  · exact (sign_contra_n (n := (p : ℚ)) hp0 hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]))).elim
  · exact memAP p _ _ (by simp [LP])
  · exact (sign_contra_n (n := (p : ℚ)) hp0 hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]))).elim
  · exact (no_conic_mod_rat 16 2 (by norm_num) (by norm_num) (1) (-((p : ℤ))) ((p : ℤ)) (by rcases h16 with h | h <;> push_cast [h] <;> decide) ((p : ℚ) * Q) t (by push_cast; linear_combination -hR)).elim
  · exact (sign_contra_n (n := (p : ℚ)) hp0 hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]))).elim
  · exact (no_conic_mod_rat 16 2 (by norm_num) (by norm_num) (2) (-((p : ℤ))) ((p : ℤ)) (by rcases h16 with h | h <;> push_cast [h] <;> decide) ((p : ℚ) * Q) t (by push_cast; linear_combination -hR)).elim
  · exact (sign_contra_n (n := (p : ℚ)) hp0 hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]))).elim
  · exact (sign_contra_n (n := (p : ℚ)) hp0 hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]))).elim
  · exact (no_conic_mod_rat 16 2 (by norm_num) (by norm_num) (-((p : ℤ))) (-(-(1))) ((p : ℤ)) (by rcases h16 with h | h <;> push_cast [h] <;> decide) t s (by push_cast; linear_combination hxn')).elim
  · exact (sign_contra_n (n := (p : ℚ)) hp0 hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]))).elim
  · exact (no_conic_mod_rat 16 2 (by norm_num) (by norm_num) (-((p : ℤ))) (-(-(2))) ((p : ℤ)) (by rcases h16 with h | h <;> push_cast [h] <;> decide) t s (by push_cast; linear_combination hxn')).elim
  · exact (sign_contra_n (n := (p : ℚ)) hp0 hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]))).elim
  · exact (no_conic_mod_rat 16 2 (by norm_num) (by norm_num) (1) (-(-((p : ℤ)))) (2 * (p : ℤ)) (by rcases h16 with h | h <;> push_cast [h] <;> decide) ((p : ℚ) * Q) s (by push_cast; linear_combination -hR + hxn')).elim
  · exact (sign_contra_n (n := (p : ℚ)) hp0 hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]))).elim
  · exact memAP p _ _ (by simp [LP])
  · exact (no_conic_mod_rat 16 2 (by norm_num) (by norm_num) (2 * (p : ℤ)) (-(1)) ((p : ℤ)) (by rcases h16 with h | h <;> push_cast [h] <;> decide) t s (by push_cast; linear_combination hxn')).elim
  · exact (sign_contra_n (n := (p : ℚ)) hp0 hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]))).elim
  · exact (no_conic_mod_rat 16 2 (by norm_num) (by norm_num) (2 * (p : ℤ)) (-(2)) ((p : ℤ)) (by rcases h16 with h | h <;> push_cast [h] <;> decide) t s (by push_cast; linear_combination hxn')).elim
  · exact (sign_contra_n (n := (p : ℚ)) hp0 hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]))).elim
  · exact (no_pair_mod_rat 8 2 (by norm_num) (by norm_num) (2 * (p : ℤ)) (-((p : ℤ))) (p : ℤ) (2) (-(2 * (p : ℤ))) (by push_cast [h8']; decide) t s ((p : ℚ) * Q) (by push_cast; linear_combination hxn') (by push_cast; linear_combination -hR)).elim
  · exact (sign_contra_n (n := (p : ℚ)) hp0 hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]))).elim
  · exact (no_conic_mod_rat 16 2 (by norm_num) (by norm_num) (1) (-(2 * (p : ℤ))) (2 * (p : ℤ)) (by rcases h16 with h | h <;> push_cast [h] <;> decide) (2 * (p : ℚ) * Q) s (by push_cast; linear_combination -hR + hxn')).elim
  · exact (sign_contra_n (n := (p : ℚ)) hp0 hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]))).elim
  · exact (sign_contra_n (n := (p : ℚ)) hp0 hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]))).elim
  · exact (no_pair_mod_rat 8 2 (by norm_num) (by norm_num) (-(2 * (p : ℤ))) (-(-(1))) (p : ℤ) (2 * (p : ℤ)) (-(-(2 * (p : ℤ)))) (by push_cast [h8']; decide) t s (1 * Q) (by push_cast; linear_combination hxn') (by push_cast; linear_combination -hR)).elim
  · exact (sign_contra_n (n := (p : ℚ)) hp0 hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]))).elim
  · exact (no_conic_mod_rat 16 2 (by norm_num) (by norm_num) ((p : ℤ)) (-(-(2))) (2 * (p : ℤ)) (by rcases h16 with h | h <;> push_cast [h] <;> decide) (2 * Q) s (by push_cast; linear_combination -hR + hxn')).elim
  · exact (sign_contra_n (n := (p : ℚ)) hp0 hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]))).elim
  · exact (no_conic_mod_rat 16 2 (by norm_num) (by norm_num) (2) (-(-(2 * (p : ℤ)))) ((p : ℤ)) (by rcases h16 with h | h <;> push_cast [h] <;> decide) ((p : ℚ) * Q) t (by push_cast; linear_combination -hR)).elim
  · exact (sign_contra_n (n := (p : ℚ)) hp0 hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs, mul_pos hp0 (sq_pos_of_ne_zero ht), mul_pos hp0 (sq_pos_of_ne_zero hs)]))).elim
  · exact (no_conic_mod_rat 16 2 (by norm_num) (by norm_num) (1) (-(-(2 * (p : ℤ)))) ((p : ℤ)) (by rcases h16 with h | h <;> push_cast [h] <;> decide) (2 * (p : ℚ) * Q) t (by push_cast; linear_combination -hR)).elim

/-- **Genocchi, rank form: for every prime `p ≡ 3 (mod 8)`, the Mordell–Weil rank of
`y² = x³ - p²x` is `0`.** -/
theorem ECN_rank_zero_of_prime_three_mod_eight (hp : p.Prime) (h8 : p % 8 = 3) :
    Module.finrank ℤ (ECN p).toAffine.Point = 0 := by
  have hup := rank_le_of_range_subset (ECN_isRoots p) (hP12 hp) (hP13 hp) (hP23 hp) (AP p)
    (descP_mem hp h8)
  have h4 := card_AP p
  set r := Module.finrank ℤ (ECN p).toAffine.Point
  have : 2 ^ (r + 2) ≤ 4 := hup.trans h4
  rcases r with _ | r
  · rfl
  · have := Nat.pow_le_pow_right (show 1 ≤ 2 by norm_num) (show 3 ≤ r + 1 + 2 by omega)
    norm_num at this; omega

/-- In Track A's notation. -/
theorem mwRank_ECN_of_prime_three_mod_eight (hp : p.Prime) (h8 : p % 8 = 3) :
    mwRank (ECN p) = 0 := ECN_rank_zero_of_prime_three_mod_eight hp h8

end Prime3mod8

end BsdB
