import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import BsdB.SumSqUnique

/-!
# Track B: Tunnell's counts for primes `p ≡ 3 (mod 8)`

`A(n) = #{(x,y,z) ∈ ℤ³ : x² + 2y² + 8z² = n}` and `B(n) = #{(x,y,z) ∈ ℤ³ : x² + 2y² + 32z² = n}`.
Tunnell's theorem (via Waldspurger) says that for odd square-free `n`, `L(E_n, 1) = 0` iff
`A(n) = 2 B(n)`. Here we prove the elementary half for the family: if `p ≡ 3 (mod 8)` is prime
then `A(p) - 2B(p) ≡ 4 (mod 8)`, in particular `A(p) ≠ 2B(p)`.

Ingredients:
* `p = a² + 2b²` has a solution (Thue's pigeonhole lemma with `√-2 mod p`) and it is unique up
  to signs (Euler's argument);
* solutions with `z ≠ 0` have all coordinates non-zero, so they come in orbits of size 8 under
  sign changes.
-/

namespace BsdB

/-! ### `p = a² + 2b²`: existence and uniqueness -/

theorem exists_sq_add_two_sq {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3) :
    ∃ a b : ℤ, (p : ℤ) = a ^ 2 + 2 * b ^ 2 := by
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at h8
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_two_iff hp2).mpr (Or.inr h8)
  set m := Nat.sqrt p
  have hm1 : p < (m + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt p
  have hm2 : m ^ 2 < p := by
    have hle : m ^ 2 ≤ p := by rw [sq]; exact Nat.sqrt_le p
    rcases hle.lt_or_eq with h | h
    · exact h
    · exfalso
      have hd : m ∣ p := ⟨m, by rw [← h, sq]⟩
      rcases (Nat.dvd_prime hp).mp hd with h1 | h1
      · rw [h1] at h; exact hp.one_lt.ne (by simpa using h)
      · rw [h1] at h
        have : p * p = p * 1 := by rw [← sq, h, mul_one]
        exact hp.one_lt.ne' (Nat.eq_of_mul_eq_mul_left hp.pos this)
  let f : Fin (m + 1) × Fin (m + 1) → ZMod p := fun uv ↦ (uv.1.val : ZMod p) - r * uv.2.val
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (m + 1) × Fin (m + 1)) := by
    simp [ZMod.card, ← sq, hm1]
  obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  set x : ℤ := (i.1.val : ℤ) - j.1.val
  set y : ℤ := (i.2.val : ℤ) - j.2.val
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push_neg at h
    apply hij
    ext
    · have := h.1; simp only [x, sub_eq_zero] at this; exact_mod_cast this
    · have := h.2; simp only [y, sub_eq_zero] at this; exact_mod_cast this
  have hx : x ^ 2 ≤ m ^ 2 := by
    have h1 := i.1.isLt; have h2 := j.1.isLt
    have : (i.1.val : ℤ) ≤ m := by omega
    have : (j.1.val : ℤ) ≤ m := by omega
    nlinarith [sq_nonneg ((i.1.val : ℤ) - j.1.val)]
  have hy : y ^ 2 ≤ m ^ 2 := by
    have h1 := i.2.isLt; have h2 := j.2.isLt
    have : (i.2.val : ℤ) ≤ m := by omega
    have : (j.2.val : ℤ) ≤ m := by omega
    nlinarith [sq_nonneg ((i.2.val : ℤ) - j.2.val)]
  have hmod : (((x ^ 2 + 2 * y ^ 2 : ℤ)) : ZMod p) = 0 := by
    have e : (x : ZMod p) = r * y := by
      simp only [x, y, f] at hf ⊢; push_cast
      linear_combination hf
    push_cast
    rw [e]
    linear_combination (y : ZMod p) ^ 2 * hr.symm
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hmod
  obtain ⟨k, hk⟩ := hmod
  have hm2' : (m : ℤ) ^ 2 < p := by exact_mod_cast hm2
  have hpos : 0 < x ^ 2 + 2 * y ^ 2 := by
    rcases hxy with h | h
    · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg y]
    · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg x]
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hk1 : 0 < k := by
    by_contra h; push_neg at h; nlinarith
  have hk2 : k < 3 := by
    by_contra h; push_neg at h; nlinarith
  interval_cases k
  · exact ⟨x, y, by linarith⟩
  · -- `x² + 2y² = 2p`: `x` is even
    have hxe : Even x := by
      have : Even (x ^ 2) := ⟨p - y ^ 2, by linarith⟩
      exact (Int.even_pow' two_ne_zero).mp this
    obtain ⟨w, hw⟩ := hxe
    have : x ^ 2 = 4 * w ^ 2 := by rw [hw]; ring
    exact ⟨y, w, by linarith⟩

theorem sq_add_two_sq_unique {p : ℕ} (hp : p.Prime) {a b c d : ℤ}
    (h1 : (p : ℤ) = a ^ 2 + 2 * b ^ 2) (h2 : (p : ℤ) = c ^ 2 + 2 * d ^ 2) :
    c ^ 2 = a ^ 2 ∧ d ^ 2 = b ^ 2 := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  -- the key case: `p ∣ a d' - b c` with `d' = ± d`
  have key : ∀ d' : ℤ, (p : ℤ) = c ^ 2 + 2 * d' ^ 2 → (p : ℤ) ∣ a * d' - b * c →
      c ^ 2 = a ^ 2 ∧ d' ^ 2 = b ^ 2 := by
    intro d' h2' hd
    have hsum : (a * c + 2 * b * d') ^ 2 + 2 * (a * d' - b * c) ^ 2 = (p : ℤ) ^ 2 := by
      rw [sq (p : ℤ)]; nth_rewrite 1 [h1]; rw [h2']; ring
    have hz : a * d' - b * c = 0 := by
      by_contra hne
      obtain ⟨t, ht⟩ := hd
      have ht0 : t ≠ 0 := by rintro rfl; simp at ht; exact hne ht
      have : 1 ≤ t ^ 2 := by have := sq_pos_of_ne_zero ht0; omega
      rw [ht] at hsum
      nlinarith [sq_nonneg (a * c + 2 * b * d')]
    have hc : c * p = a * (a * c + 2 * b * d') := by
      rw [h1]; linear_combination (-2 * b) * hz
    have hd' : d' * p = b * (a * c + 2 * b * d') := by
      rw [h1]; linear_combination a * hz
    have hs : (a * c + 2 * b * d') ^ 2 = (p : ℤ) ^ 2 := by
      rw [hz] at hsum; linarith
    have hp2 : (p : ℤ) ^ 2 ≠ 0 := by positivity
    constructor
    · apply mul_right_cancel₀ hp2
      linear_combination (c * (p : ℤ) + a * (a * c + 2 * b * d')) * hc + a ^ 2 * hs
    · apply mul_right_cancel₀ hp2
      linear_combination (d' * (p : ℤ) + b * (a * c + 2 * b * d')) * hd' + b ^ 2 * hs
  have hprod : (a * d - b * c) * (a * d + b * c) = (p : ℤ) * (d ^ 2 - b ^ 2) := by
    linear_combination (-d ^ 2) * h1 + b ^ 2 * h2
  rcases hpz.dvd_or_dvd ⟨_, hprod⟩ with h | h
  · exact key d h2 h
  · have hd2 : (p : ℤ) = c ^ 2 + 2 * (-d) ^ 2 := by rw [h2]; ring
    have hdv : (p : ℤ) ∣ a * -d - b * c := by
      rw [show a * -d - b * c = -(a * d + b * c) by ring]; exact (dvd_neg).mpr h
    have := key (-d) hd2 hdv
    exact ⟨this.1, by simpa using this.2⟩

/-! ### Counting -/

lemma card_eq_two_mul_filter {α : Type*} [DecidableEq α] (S : Finset α) (e : α → α)
    (he : ∀ a, e (e a) = a) (hS : ∀ a ∈ S, e a ∈ S) (P : α → Prop) [DecidablePred P]
    (hP : ∀ a ∈ S, (P a ↔ ¬ P (e a))) : S.card = 2 * (S.filter P).card := by
  rw [← Finset.card_filter_add_card_filter_not P, two_mul]
  congr 1
  apply Finset.card_bij' (fun a _ ↦ e a) (fun a _ ↦ e a)
  · intro a ha
    simp only [Finset.mem_filter] at ha ⊢
    exact ⟨hS a ha.1, (hP (e a) (hS a ha.1)).mpr (by rw [he]; exact ha.2)⟩
  · intro a ha
    simp only [Finset.mem_filter] at ha ⊢
    exact ⟨hS a ha.1, (hP a ha.1).mp ha.2⟩
  · intro a _; exact he a
  · intro a _; exact he a

/-- The finite box `[-n, n]³`. -/
def box (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n

/-- Solutions of `x² + 2y² + c z² = n` (all of them lie in the box). -/
def solSet (c n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (box n).filter fun v ↦ v.1 ^ 2 + 2 * v.2.1 ^ 2 + c * v.2.2 ^ 2 = n

lemma abs_le_of_sq_le {x : ℤ} {n : ℕ} (h : x ^ 2 ≤ n) : -(n : ℤ) ≤ x ∧ x ≤ n := by
  constructor <;> nlinarith [sq_nonneg (x + 1), sq_nonneg (x - 1)]

lemma solSet_eq (c n : ℕ) (hc : 1 ≤ c) :
    {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + c * v.2.2 ^ 2 = n} = ↑(solSet c n) := by
  ext ⟨x, y, z⟩
  simp only [Set.mem_ofPred_eq, solSet, box, Finset.coe_filter, Finset.mem_product,
    Finset.mem_Icc]
  have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
  constructor
  · intro h
    have hz : z ^ 2 ≤ (c : ℤ) * z ^ 2 := le_mul_of_one_le_left (sq_nonneg z) hc'
    refine ⟨⟨abs_le_of_sq_le ?_, abs_le_of_sq_le ?_, abs_le_of_sq_le ?_⟩, h⟩ <;>
      nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  · exact fun h ↦ h.2

/-- Tunnell's `A(n) = #{x² + 2y² + 8z² = n}`. -/
noncomputable def tunnellA (n : ℕ) : ℕ :=
  Set.ncard {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = n}

/-- Tunnell's `B(n) = #{x² + 2y² + 32z² = n}`. -/
noncomputable def tunnellB (n : ℕ) : ℕ :=
  Set.ncard {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 32 * v.2.2 ^ 2 = n}

lemma mod8_facts : (∀ x : ZMod 8, x ^ 2 ≠ 3) ∧ (∀ y : ZMod 8, 2 * y ^ 2 ≠ 3) ∧
    (∀ x y : ZMod 8, x ^ 2 + 2 * y ^ 2 = 3 → x ^ 2 = 1 ∧ y ^ 2 = 1) := by decide

/-- For `c ≡ 0 (mod 8)` and `n ≡ 3 (mod 8)`, every solution has `x ≠ 0` and `y ≠ 0`. -/
lemma ne_zero_of_sol {c n : ℕ} (hc : 8 ∣ c) (hn : n % 8 = 3) {x y z : ℤ}
    (h : x ^ 2 + 2 * y ^ 2 + c * z ^ 2 = n) : x ≠ 0 ∧ y ≠ 0 := by
  have h' := congrArg (Int.cast : ℤ → ZMod 8) h
  push_cast at h'
  have hc0 : (c : ZMod 8) = 0 := by rw [ZMod.natCast_eq_zero_iff]; exact hc
  have hn3 : (n : ZMod 8) = 3 := by rw [← ZMod.natCast_mod, hn]; rfl
  rw [hc0, hn3, zero_mul, add_zero] at h'
  constructor
  · rintro rfl; apply mod8_facts.2.1 (y : ZMod 8); simpa using h'
  · rintro rfl; apply mod8_facts.1 (x : ZMod 8); simpa using h'

/-- The part with `z ≠ 0` has cardinality divisible by `8`. -/
lemma eight_dvd_card_ne {c n : ℕ} (hc1 : 1 ≤ c) (hc : 8 ∣ c) (hn : n % 8 = 3) :
    8 ∣ ((solSet c n).filter fun v ↦ v.2.2 ≠ 0).card := by
  set S := (solSet c n).filter fun v ↦ v.2.2 ≠ 0
  have memS : ∀ v : ℤ × ℤ × ℤ, v ∈ S ↔ (v.1 ^ 2 + 2 * v.2.1 ^ 2 + c * v.2.2 ^ 2 = n ∧ v.2.2 ≠ 0) := by
    intro v
    have := Set.ext_iff.mp (solSet_eq c n hc1) v
    simp only [Set.mem_ofPred_eq, Finset.mem_coe] at this
    simp only [S, Finset.mem_filter, ← this]
  let ex : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun v ↦ (-v.1, v.2.1, v.2.2)
  let ey : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun v ↦ (v.1, -v.2.1, v.2.2)
  let ez : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun v ↦ (v.1, v.2.1, -v.2.2)
  have h1 := card_eq_two_mul_filter S ex (by intro v; simp [ex])
    (by intro v hv; rw [memS] at hv ⊢; simp only [ex]; constructor <;> [linear_combination hv.1; exact hv.2])
    (fun v ↦ 0 < v.1) (by
      intro v hv; rw [memS] at hv
      have := (ne_zero_of_sol hc hn hv.1).1
      simp only [ex]; constructor <;> intro h <;> omega)
  set S1 := S.filter fun v ↦ 0 < v.1
  have h2 := card_eq_two_mul_filter S1 ey (by intro v; simp [ey])
    (by intro v hv; simp only [S1, Finset.mem_filter, memS] at hv ⊢; simp only [ey]
        exact ⟨⟨by linear_combination hv.1.1, hv.1.2⟩, hv.2⟩)
    (fun v ↦ 0 < v.2.1) (by
      intro v hv; simp only [S1, Finset.mem_filter, memS] at hv
      have := (ne_zero_of_sol hc hn hv.1.1).2
      simp only [ey]; constructor <;> intro h <;> omega)
  set S2 := S1.filter fun v ↦ 0 < v.2.1
  have h3 := card_eq_two_mul_filter S2 ez (by intro v; simp [ez])
    (by intro v hv; simp only [S2, S1, Finset.mem_filter, memS] at hv ⊢; simp only [ez]
        exact ⟨⟨⟨by linear_combination hv.1.1.1, by simpa using hv.1.1.2⟩, hv.1.2⟩, hv.2⟩)
    (fun v ↦ 0 < v.2.2) (by
      intro v hv; simp only [S2, S1, Finset.mem_filter, memS] at hv
      have := hv.1.1.2
      simp only [ez]; constructor <;> intro h <;> omega)
  exact ⟨_, by rw [h1, h2, h3]; ring⟩

/-- The part with `z = 0` has exactly `4` elements when `p ≡ 3 (mod 8)` is prime. -/
lemma card_eq_zero_part {c p : ℕ} (hc1 : 1 ≤ c) (hp : p.Prime) (h8 : p % 8 = 3) :
    ((solSet c p).filter fun v ↦ v.2.2 = 0).card = 4 := by
  obtain ⟨a, b, hab⟩ := exists_sq_add_two_sq hp h8
  have hne := ne_zero_of_sol (c := 8) (by norm_num) h8 (x := a) (y := b) (z := 0)
    (by rw [hab]; ring)
  have hset : ((solSet c p).filter fun v ↦ v.2.2 = 0) =
      {(a, b, 0), (-a, b, 0), (a, -b, 0), (-a, -b, 0)} := by
    ext ⟨x, y, z⟩
    have := Set.ext_iff.mp (solSet_eq c p hc1) (x, y, z)
    simp only [Set.mem_ofPred_eq, Finset.mem_coe] at this
    simp only [Finset.mem_filter, ← this, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl⟩
      have hu := sq_add_two_sq_unique hp hab (c := x) (d := y) (by rw [← h]; ring)
      have hx : x = a ∨ x = -a := sq_eq_sq_iff_eq_or_eq_neg.mp hu.1
      have hy : y = b ∨ y = -b := sq_eq_sq_iff_eq_or_eq_neg.mp hu.2
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
        refine ⟨?_, rfl⟩ <;> rw [hab] <;> ring
  rw [hset]
  have ha : a ≠ -a := fun h ↦ hne.1 (by linarith)
  have hb : b ≠ -b := fun h ↦ hne.2 (by linarith)
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
  · simp [ha]
  · simp [hb]
  · simp [ha, hb]

lemma card_solSet_mod8 {c p : ℕ} (hc1 : 1 ≤ c) (hc : 8 ∣ c) (hp : p.Prime) (h8 : p % 8 = 3) :
    ∃ k, (solSet c p).card = 4 + 8 * k := by
  obtain ⟨k, hk⟩ := eight_dvd_card_ne (c := c) hc1 hc h8
  refine ⟨k, ?_⟩
  rw [← Finset.card_filter_add_card_filter_not (fun v : ℤ × ℤ × ℤ ↦ v.2.2 = 0),
    card_eq_zero_part hc1 hp h8, hk]

/-- **For every prime `p ≡ 3 (mod 8)`, `A(p) - 2B(p) ≡ 4 (mod 8)`; in particular
`A(p) ≠ 2 B(p)`.** -/
theorem tunnellA_ne_two_mul_tunnellB {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3) :
    tunnellA p ≠ 2 * tunnellB p := by
  have hA : tunnellA p = (solSet 8 p).card := by
    have := solSet_eq 8 p (by norm_num); push_cast at this
    rw [tunnellA, this, Set.ncard_coe_finset]
  have hB : tunnellB p = (solSet 32 p).card := by
    have := solSet_eq 32 p (by norm_num); push_cast at this
    rw [tunnellB, this, Set.ncard_coe_finset]
  obtain ⟨k, hk⟩ := card_solSet_mod8 (c := 8) (by norm_num) (by norm_num) hp h8
  obtain ⟨l, hl⟩ := card_solSet_mod8 (c := 32) (by norm_num) (by norm_num) hp h8
  rw [hA, hB, hk, hl]
  omega

end BsdB
