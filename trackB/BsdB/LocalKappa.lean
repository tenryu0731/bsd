import BsdB.SelTest
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Additive local invariants of integers at odd `p` and at `2`

For an odd prime `p` and `m ≠ 0`, `kap p m = (v_p(m) mod 2, [unit part non-residue]) ∈ 𝔽₂²`;
for `p = 2`, `kap2 m = (v_2(m) mod 2, [u ≡ 3 (4)], [u ≢ ±1 (8)]) ∈ 𝔽₂³`.
Both are additive (`kap_mul`, `kap2_mul`), and detect squares (`sqTestP_iff_kap`, `sqTest2_iff_kap2`).
Values on `-1`, `2`, primes, and quadratic reciprocity in additive form (`lg_recip`).
-/

namespace BsdB.LocalKappa

open SelTest

/-- `±1 ↦ 𝔽₂`. -/
def b2 (s : ℤ) : ZMod 2 := if s = 1 then 0 else 1

lemma b2_one : b2 1 = 0 := by simp [b2]
lemma b2_neg_one : b2 (-1) = 1 := by simp [b2]

lemma b2_mul {s t : ℤ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) : b2 (s * t) = b2 s + b2 t := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp [b2]; decide

lemma b2_eq_zero_iff (s : ℤ) : b2 s = 0 ↔ s = 1 := by
  unfold b2; split_ifs with h <;> simp [h]

/-! ### Uniqueness of the `p`-splitting -/

lemma pow_mul_unique {p : ℤ} (hp0 : p ≠ 0) {a b : ℕ} {w w' : ℤ} (hw : ¬ p ∣ w) (hw' : ¬ p ∣ w')
    (h : p ^ a * w = p ^ b * w') : a = b ∧ w = w' := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · exfalso
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
    rw [show a + c + 1 = a + (c + 1) by ring, pow_add, mul_assoc] at h
    have := mul_left_cancel₀ (pow_ne_zero a hp0) h
    exact hw ⟨p ^ c * w', by rw [this, pow_succ]; ring⟩
  · exact ⟨rfl, mul_left_cancel₀ (pow_ne_zero a hp0) h⟩
  · exfalso
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
    rw [show b + c + 1 = b + (c + 1) by ring, pow_add, mul_assoc] at h
    have := mul_left_cancel₀ (pow_ne_zero b hp0) h
    exact hw' ⟨p ^ c * w, by rw [← this, pow_succ]; ring⟩

lemma split_unique {p : ℕ} (hp : p.Prime) {m w : ℤ} {v : ℕ} (hm : m = (p : ℤ) ^ v * w)
    (hw : ¬ (p : ℤ) ∣ w) : split p m = (v, w) := by
  have hw0 : w ≠ 0 := by rintro rfl; exact hw (dvd_zero _)
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hm0 : m ≠ 0 := by rw [hm]; exact mul_ne_zero (pow_ne_zero _ hp0) hw0
  have hs := split_spec p m
  have hn := split_not_dvd hp.two_le hm0
  obtain ⟨h1, h2⟩ := pow_mul_unique hp0 hn hw (hs.symm.trans hm)
  exact Prod.ext h1 h2

lemma not_dvd_mul {p : ℕ} (hp : p.Prime) {w w' : ℤ} (hw : ¬ (p : ℤ) ∣ w) (hw' : ¬ (p : ℤ) ∣ w') :
    ¬ (p : ℤ) ∣ w * w' := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  intro h
  rcases hpz.dvd_or_dvd h with h | h
  · exact hw h
  · exact hw' h

lemma split_mul {p : ℕ} (hp : p.Prime) {m m' : ℤ} (hm : m ≠ 0) (hm' : m' ≠ 0) :
    split p (m * m') = ((split p m).1 + (split p m').1, (split p m).2 * (split p m').2) := by
  apply split_unique hp
  · conv_lhs => rw [split_spec p m, split_spec p m']
    ring
  · exact not_dvd_mul hp (split_not_dvd hp.two_le hm) (split_not_dvd hp.two_le hm')

/-! ### Odd primes -/

section Odd

variable {p : ℕ} [hp : Fact p.Prime]

/-- `0` if `w` is a square mod `p`, else `1` (via the Legendre symbol). -/
def lg (p : ℕ) [Fact p.Prime] (w : ℤ) : ZMod 2 := b2 (legendreSym p w)

lemma lg_mul {w w' : ℤ} (hw : ¬ (p : ℤ) ∣ w) (hw' : ¬ (p : ℤ) ∣ w') :
    lg p (w * w') = lg p w + lg p w' := by
  have h1 : (w : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h2 : (w' : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold lg
  rw [legendreSym.mul]
  exact b2_mul (legendreSym.eq_one_or_neg_one p h1) (legendreSym.eq_one_or_neg_one p h2)

lemma lg_eq_zero_iff {w : ℤ} (hw : ¬ (p : ℤ) ∣ w) : lg p w = 0 ↔ IsSquare (w : ZMod p) := by
  have h1 : (w : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [lg, b2_eq_zero_iff, legendreSym.eq_one_iff p h1]

lemma lg_one : lg p 1 = 0 := by rw [lg, legendreSym.at_one, b2_one]

/-- The invariant at an odd prime `p`. -/
def kap (p : ℕ) [Fact p.Prime] (m : ℤ) : ZMod 2 × ZMod 2 :=
  ((((split p m).1 : ℕ) : ZMod 2), lg p (split p m).2)

lemma kap_mul {m m' : ℤ} (hm : m ≠ 0) (hm' : m' ≠ 0) : kap p (m * m') = kap p m + kap p m' := by
  unfold kap
  rw [split_mul hp.out hm hm', lg_mul (split_not_dvd hp.out.two_le hm)
    (split_not_dvd hp.out.two_le hm')]
  simp

lemma kap_unit {w : ℤ} (hw : ¬ (p : ℤ) ∣ w) : kap p w = (0, lg p w) := by
  unfold kap
  rw [split_unique hp.out (by simp : w = (p : ℤ) ^ 0 * w) hw]
  simp

lemma kap_self : kap p (p : ℤ) = (1, 0) := by
  unfold kap
  have h1 : ¬ (p : ℤ) ∣ 1 := by
    rw [Int.natCast_dvd_ofNat]; exact hp.out.not_dvd_one
  rw [split_unique hp.out (by simp : (p : ℤ) = (p : ℤ) ^ 1 * 1) h1, lg_one]
  simp

lemma kap_one : kap p 1 = 0 := by
  have h1 : ¬ (p : ℤ) ∣ 1 := by
    rw [Int.natCast_dvd_ofNat]; exact hp.out.not_dvd_one
  rw [kap_unit h1, lg_one]; rfl

lemma kap_pow {m : ℤ} (hm : m ≠ 0) (k : ℕ) : kap p (m ^ k) = k • kap p m := by
  induction k with
  | zero => simp [kap_one]
  | succ k ih => rw [pow_succ, kap_mul (pow_ne_zero _ hm) hm, ih, succ_nsmul]

lemma kap_prod {ι : Type*} (s : Finset ι) (g : ι → ℤ) (hg : ∀ i ∈ s, g i ≠ 0) :
    kap p (∏ i ∈ s, g i) = ∑ i ∈ s, kap p (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [kap_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      kap_mul (hg a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun i hi => hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

theorem sqTestP_iff_kap (hp2 : p ≠ 2) {m : ℤ} (hm : m ≠ 0) : sqTestP p m = true ↔ kap p m = 0 := by
  have hw := split_not_dvd hp.out.two_le hm
  have h1 : (((split p m).2 : ℤ) : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold sqTestP kap
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq, Prod.mk_eq_zero, lg_eq_zero_iff hw,
    ZMod.euler_criterion p h1, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

lemma add_eq_zero_iff_eq' (x y : ZMod 2 × ZMod 2) : x + y = 0 ↔ x = y := by
  revert x y; decide

/-- Equality of `ℚ_p`-square classes of the product test, in terms of `kap`. -/
theorem sqTestP_mul_iff (hp2 : p ≠ 2) {a t : ℤ} (ha : a ≠ 0) (ht : t ≠ 0) :
    sqTestP p (a * t) = true ↔ kap p a = kap p t := by
  rw [sqTestP_iff_kap hp2 (mul_ne_zero ha ht), kap_mul ha ht, add_eq_zero_iff_eq']

/-- Additive quadratic reciprocity for distinct odd primes. -/
theorem lg_recip {q : ℕ} [hq : Fact q.Prime] (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) :
    lg q (p : ℤ) + lg p (q : ℤ) = (if p % 4 = 3 then 1 else 0) * (if q % 4 = 3 then 1 else 0) := by
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by
    rcases hp.out.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by
    rcases hq.out.eq_two_or_odd with h | h
    · exact absurd h hq2
    · omega
  have hpq' : ((q : ℤ) : ZMod p) ≠ 0 := by
    have := (ZMod.natCast_eq_zero_iff q p).not.2 (fun h => hpq
      ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).1 h))
    exact_mod_cast this
  have hL := legendreSym.eq_one_or_neg_one p hpq'
  unfold lg
  rcases hp4 with h4 | h4
  · rw [legendreSym.quadratic_reciprocity_one_mod_four h4 hq2]
    have : ¬ p % 4 = 3 := by omega
    simp only [this, ite_false, zero_mul]
    rcases hL with h | h <;> rw [h] <;> simp [b2] <;> decide
  · rcases hq4 with h4' | h4'
    · rw [← legendreSym.quadratic_reciprocity_one_mod_four h4' hp2]
      have : ¬ q % 4 = 3 := by omega
      simp only [this, ite_false, mul_zero]
      rcases hL with h | h <;> rw [h] <;> simp [b2] <;> decide
    · rw [legendreSym.quadratic_reciprocity_three_mod_four h4 h4']
      simp only [h4, h4', ite_true, mul_one]
      rcases hL with h | h <;> rw [h] <;> simp [b2] <;> decide

lemma lg_neg_one (hp2 : p ≠ 2) : lg p (-1) = if p % 4 = 3 then 1 else 0 := by
  have h1 : ¬ (p : ℤ) ∣ -1 := by
    rw [Int.dvd_neg, Int.natCast_dvd_ofNat]; exact hp.out.not_dvd_one
  have h := lg_eq_zero_iff h1
  push_cast at h
  rw [ZMod.exists_sq_eq_neg_one_iff] at h
  split_ifs with h3
  · have : lg p (-1) ≠ 0 := fun h0 => h.1 h0 h3
    revert this; generalize lg p (-1) = z; revert z; decide
  · exact h.2 h3

lemma lg_two (hp2 : p ≠ 2) : lg p 2 = if p % 8 = 1 ∨ p % 8 = 7 then 0 else 1 := by
  have h1 : ¬ (p : ℤ) ∣ 2 := by
    rw [Int.natCast_dvd_ofNat]
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h)
  have h := lg_eq_zero_iff h1
  push_cast at h
  rw [ZMod.exists_sq_eq_two_iff hp2] at h
  split_ifs with h3
  · exact h.2 h3
  · have : lg p 2 ≠ 0 := fun h0 => h3 (h.1 h0)
    revert this; generalize lg p 2 = z; revert z; decide

end Odd

/-! ### The prime `2` -/

def g4 (r : ℤ) : ZMod 2 := if r = 1 ∨ r = 5 then 0 else 1
def g8 (r : ℤ) : ZMod 2 := if r = 1 ∨ r = 7 then 0 else 1

/-- `[u ≡ 3 (mod 4)]` for odd `u`. -/
def c4 (u : ℤ) : ZMod 2 := g4 (u % 8)
/-- `[u ≢ ±1 (mod 8)]` for odd `u`. -/
def c8 (u : ℤ) : ZMod 2 := g8 (u % 8)

lemma mod8_odd {u : ℤ} (hu : ¬ (2 : ℤ) ∣ u) : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by
  omega

lemma c4_mul {u u' : ℤ} (hu : ¬ (2 : ℤ) ∣ u) (hu' : ¬ (2 : ℤ) ∣ u') :
    c4 (u * u') = c4 u + c4 u' := by
  unfold c4
  rw [Int.mul_emod]
  rcases mod8_odd hu with h | h | h | h <;> rcases mod8_odd hu' with h' | h' | h' | h' <;>
    rw [h, h'] <;> decide

lemma c8_mul {u u' : ℤ} (hu : ¬ (2 : ℤ) ∣ u) (hu' : ¬ (2 : ℤ) ∣ u') :
    c8 (u * u') = c8 u + c8 u' := by
  unfold c8
  rw [Int.mul_emod]
  rcases mod8_odd hu with h | h | h | h <;> rcases mod8_odd hu' with h' | h' | h' | h' <;>
    rw [h, h'] <;> decide

/-- The invariant at `2`. -/
def kap2 (m : ℤ) : ZMod 2 × ZMod 2 × ZMod 2 :=
  ((((split 2 m).1 : ℕ) : ZMod 2), c4 (split 2 m).2, c8 (split 2 m).2)

lemma kap2_mul {m m' : ℤ} (hm : m ≠ 0) (hm' : m' ≠ 0) : kap2 (m * m') = kap2 m + kap2 m' := by
  unfold kap2
  have h1 := split_not_dvd (le_refl 2) hm
  have h2 := split_not_dvd (le_refl 2) hm'
  rw [split_mul Nat.prime_two hm hm']
  push_cast at h1 h2 ⊢
  rw [c4_mul h1 h2, c8_mul h1 h2]
  simp

lemma kap2_unit {w : ℤ} (hw : ¬ (2 : ℤ) ∣ w) : kap2 w = (0, c4 w, c8 w) := by
  unfold kap2
  rw [split_unique Nat.prime_two (by simp : w = ((2 : ℕ) : ℤ) ^ 0 * w) (by exact_mod_cast hw)]
  simp

lemma kap2_two : kap2 2 = (1, 0, 0) := by
  unfold kap2
  rw [split_unique Nat.prime_two (by simp : (2 : ℤ) = ((2 : ℕ) : ℤ) ^ 1 * 1) (by decide)]
  decide

lemma kap2_one : kap2 1 = 0 := by rw [kap2_unit (by decide)]; decide

lemma kap2_pow {m : ℤ} (hm : m ≠ 0) (k : ℕ) : kap2 (m ^ k) = k • kap2 m := by
  induction k with
  | zero => simp [kap2_one]
  | succ k ih => rw [pow_succ, kap2_mul (pow_ne_zero _ hm) hm, ih, succ_nsmul]

lemma kap2_prod {ι : Type*} (s : Finset ι) (g : ι → ℤ) (hg : ∀ i ∈ s, g i ≠ 0) :
    kap2 (∏ i ∈ s, g i) = ∑ i ∈ s, kap2 (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [kap2_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      kap2_mul (hg a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun i hi => hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

theorem sqTest2_iff_kap2 {m : ℤ} (hm : m ≠ 0) : sqTest2 m = true ↔ kap2 m = 0 := by
  have hw := split_not_dvd (le_refl 2) hm
  push_cast at hw
  unfold sqTest2 kap2
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq, Prod.mk_eq_zero, Prod.mk_eq_zero,
    ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  apply and_congr Iff.rfl
  unfold c4 c8
  rcases mod8_odd hw with h | h | h | h <;> rw [h] <;> decide

lemma add_eq_zero_iff_eq2 (x y : ZMod 2 × ZMod 2 × ZMod 2) : x + y = 0 ↔ x = y := by
  revert x y; decide

theorem sqTest2_mul_iff {a t : ℤ} (ha : a ≠ 0) (ht : t ≠ 0) :
    sqTest2 (a * t) = true ↔ kap2 a = kap2 t := by
  rw [sqTest2_iff_kap2 (mul_ne_zero ha ht), kap2_mul ha ht, add_eq_zero_iff_eq2]

/-- `c4` and `c8` of an odd prime, in the form used for `lg p (-1)`, `lg p 2`. -/
lemma c4_natCast {p : ℕ} (hp : ¬ 2 ∣ p) : c4 (p : ℤ) = if p % 4 = 3 then 1 else 0 := by
  unfold c4 g4
  have : (p : ℤ) % 8 = ((p % 8 : ℕ) : ℤ) := by push_cast; rfl
  rw [this]
  have h8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases h8 with h | h | h | h <;> rw [h] <;> simp <;> omega

lemma c8_natCast {p : ℕ} (hp : ¬ 2 ∣ p) : c8 (p : ℤ) = if p % 8 = 1 ∨ p % 8 = 7 then 0 else 1 := by
  unfold c8 g8
  have : (p : ℤ) % 8 = ((p % 8 : ℕ) : ℤ) := by push_cast; rfl
  rw [this]
  have h8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases h8 with h | h | h | h <;> rw [h] <;> simp

end BsdB.LocalKappa
