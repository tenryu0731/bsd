import BsdB.SqClassCompute
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Decidable tests for square classes of integers in `ℚ_p`

`split p m = (e, w)` with `m = p^e w`, `p ∤ w` (computable, by fuel).
* `sqTestP_iff`: for odd `p`, `[m] = 1` in `ℚ_p` iff `e` is even and `w^((p-1)/2) = 1` in `ZMod p`.
* `sqTest2_iff`: `[m] = 1` in `ℚ_2` iff `e` is even and `w ≡ 1 (mod 8)`.
-/

open BSDTrackA

namespace BsdB.SelTest

/-- `p`-part splitting with fuel. -/
def splitP (p : ℕ) : ℕ → ℤ → ℕ × ℤ
  | 0, m => (0, m)
  | fuel + 1, m =>
    if p ≠ 1 ∧ m ≠ 0 ∧ (p : ℤ) ∣ m then
      ((splitP p fuel (m / p)).1 + 1, (splitP p fuel (m / p)).2)
    else (0, m)

/-- `split p m = (e, w)` with `m = p^e * w`. -/
def split (p : ℕ) (m : ℤ) : ℕ × ℤ := splitP p m.natAbs m

lemma splitP_spec (p : ℕ) : ∀ (fuel : ℕ) (m : ℤ),
    m = (p : ℤ) ^ (splitP p fuel m).1 * (splitP p fuel m).2
  | 0, m => by simp [splitP]
  | fuel + 1, m => by
    unfold splitP
    split_ifs with h
    · obtain ⟨-, hm0, k, hk⟩ := h
      have ih := splitP_spec p fuel (m / p)
      have hp0 : (p : ℤ) ≠ 0 := by rintro h0; rw [h0, zero_mul] at hk; exact hm0 hk
      have hmk : m / p = k := by rw [hk]; exact Int.mul_ediv_cancel_left k hp0
      simp only
      rw [pow_succ, mul_comm ((p : ℤ) ^ _) (p : ℤ), mul_assoc, ← ih, hmk, hk]
    · simp

lemma splitP_not_dvd {p : ℕ} (hp : 2 ≤ p) : ∀ (fuel : ℕ) (m : ℤ), m ≠ 0 → m.natAbs ≤ fuel →
    ¬ (p : ℤ) ∣ (splitP p fuel m).2
  | 0, m, hm, hf => by
    exfalso; apply hm; omega
  | fuel + 1, m, hm, hf => by
    unfold splitP
    have hp1 : p ≠ 1 := by omega
    split_ifs with h
    · obtain ⟨-, -, k, hk⟩ := h
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
      have hmk : m / p = k := by rw [hk]; exact Int.mul_ediv_cancel_left k hp0
      have hk0 : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; exact hm hk
      apply splitP_not_dvd hp fuel (m / p) (by rw [hmk]; exact hk0)
      rw [hmk]
      have : m.natAbs = p * k.natAbs := by rw [hk, Int.natAbs_mul]; simp
      have hkpos : 0 < k.natAbs := Int.natAbs_pos.2 hk0
      nlinarith
    · intro hd
      exact h ⟨hp1, hm, hd⟩

lemma split_spec (p : ℕ) (m : ℤ) : m = (p : ℤ) ^ (split p m).1 * (split p m).2 :=
  splitP_spec p _ m

lemma split_not_dvd {p : ℕ} (hp : 2 ≤ p) {m : ℤ} (hm : m ≠ 0) : ¬ (p : ℤ) ∣ (split p m).2 :=
  splitP_not_dvd hp _ m hm le_rfl

/-- Square test in `ℚ_p`, `p` odd. -/
def sqTestP (p : ℕ) (m : ℤ) : Bool :=
  (split p m).1 % 2 == 0 && (((split p m).2 : ZMod p) ^ (p / 2) == 1)

/-- Square test in `ℚ_2`. -/
def sqTest2 (m : ℤ) : Bool :=
  (split 2 m).1 % 2 == 0 && ((split 2 m).2 % 8 == 1)

lemma val_split {p : ℕ} [hp : Fact p.Prime] {m : ℤ} (hm : m ≠ 0) :
    (((m : ℚ) : ℚ_[p])).valuation = (split p m).1 := by
  have hs := split_spec p m
  have hw := split_not_dvd hp.out.two_le hm
  have hw0 : (split p m).2 ≠ 0 := by rintro h0; exact hw (h0 ▸ dvd_zero _)
  conv_lhs => rw [hs]
  push_cast
  rw [Padic.valuation_mul (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)) (by exact_mod_cast hw0),
    Padic.valuation_pow, Padic.valuation_p, Padic.valuation_intCast,
    padicValInt.eq_zero_of_not_dvd hw]
  simp

lemma sqClass_split {p : ℕ} [hp : Fact p.Prime] {m : ℤ} (hm : m ≠ 0)
    (he : Even (split p m).1) :
    sqClass (((m : ℚ) : ℚ_[p])) = sqClass ((((split p m).2 : ℤ) : ℚ) : ℚ_[p]) := by
  have hs := split_spec p m
  have hw := split_not_dvd hp.out.two_le hm
  have hw0 : (split p m).2 ≠ 0 := by rintro h0; exact hw (h0 ▸ dvd_zero _)
  obtain ⟨k, hk⟩ := he
  conv_lhs => rw [hs]
  push_cast
  rw [hk, ← two_mul]
  exact SqClassCompute.sqClass_pow_two_mul (by exact_mod_cast hp.out.ne_zero) (by exact_mod_cast hw0) k

theorem sqTestP_iff {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {m : ℤ} (hm : m ≠ 0) :
    sqClass (((m : ℚ) : ℚ_[p])) = 1 ↔ sqTestP p m = true := by
  have hw := split_not_dvd hp.out.two_le hm
  have hm0 : (((m : ℚ) : ℚ_[p])) ≠ 0 := by exact_mod_cast hm
  unfold sqTestP
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
  by_cases he : Even (split p m).1
  · rw [sqClass_split hm he, SqClassCompute.sqClass_padic_unit_eq_one_iff hp2 hw]
    have hw0 : (((split p m).2 : ZMod p)) ≠ 0 := by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [ZMod.euler_criterion p hw0]
    have : (split p m).1 % 2 = 0 := Nat.even_iff.1 he
    simp [this]
  · have hodd : Odd (((m : ℚ) : ℚ_[p])).valuation := by
      rw [val_split hm]
      obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.1 he
      exact ⟨k, by rw [hk]; push_cast; ring⟩
    have : ¬ (split p m).1 % 2 = 0 := fun h => he (Nat.even_iff.2 h)
    simp only [this, false_and, iff_false]
    exact SqClassCompute.not_sqClass_eq_one_of_odd_val hm0 hodd

theorem sqTest2_iff {m : ℤ} (hm : m ≠ 0) :
    sqClass (((m : ℚ) : ℚ_[2])) = 1 ↔ sqTest2 m = true := by
  have hw := split_not_dvd (le_refl 2) hm
  have hm0 : (((m : ℚ) : ℚ_[2])) ≠ 0 := by exact_mod_cast hm
  unfold sqTest2
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
  by_cases he : Even (split 2 m).1
  · rw [sqClass_split hm he]
    have hodd : Odd (split 2 m).2 := Int.not_even_iff_odd.1 (fun he' => hw (by
      have := even_iff_two_dvd.1 he'; exact_mod_cast this))
    rw [SqClassCompute.sqClass_two_adic_eq_one_iff hodd]
    have : (split 2 m).1 % 2 = 0 := Nat.even_iff.1 he
    simp [this]
  · have hodd : Odd (((m : ℚ) : ℚ_[2])).valuation := by
      rw [val_split hm]
      obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.1 he
      exact ⟨k, by rw [hk]; push_cast; ring⟩
    have : ¬ (split 2 m).1 % 2 = 0 := fun h => he (Nat.even_iff.2 h)
    simp only [this, false_and, iff_false]
    exact SqClassCompute.not_sqClass_eq_one_of_odd_val hm0 hodd

/-- Equality of square classes of two integers in a field reduces to the class of the product. -/
lemma sqClass_int_eq_iff {F : Type*} [Field F] [CharZero F] {u w : ℤ} (hu : u ≠ 0) (hw : w ≠ 0) :
    sqClass (((u : ℚ) : F)) = sqClass (((w : ℚ) : F)) ↔ sqClass ((((u * w : ℤ) : ℚ) : F)) = 1 := by
  have hu' : (((u : ℚ) : F)) ≠ 0 := by exact_mod_cast hu
  have hw' : (((w : ℚ) : F)) ≠ 0 := by exact_mod_cast hw
  rw [GoodPrime.sqClass_eq_iff_eq_mul', ← sqClass_mul hu' hw']
  push_cast; rfl

/-! ### The Selmer test for `E_n` -/

/-- Integer representatives of the 2-torsion images at odd `p ∣ n`. -/
def tlist (n : ℕ) : List (ℤ × ℤ) :=
  [(1, 1), (-(n : ℤ) ^ 2, -(n : ℤ)), ((n : ℤ), 2 * (n : ℤ) ^ 2), (-(n : ℤ), -2 * (n : ℤ))]

/-- Integer representatives of the eight classes at `2`. -/
def s2list (n : ℕ) : List (ℤ × ℤ) :=
  [(1, 1), (1, 5), ((n : ℤ), 10), ((n : ℤ), 2), (-(n : ℤ), -10 * (n : ℤ)), (-(n : ℤ), -2 * (n : ℤ)),
    (-1, -5 * (n : ℤ)), (-1, -(n : ℤ))]

def torsTest (p n : ℕ) (a b : ℤ) : Bool :=
  (tlist n).any fun t => sqTestP p (a * t.1) && sqTestP p (b * t.2)

def twoTest (n : ℕ) (a b : ℤ) : Bool :=
  (s2list n).any fun t => sqTest2 (a * t.1) && sqTest2 (b * t.2)

/-- The complete (decidable) Selmer test for `(a, b)` on `E_n`. -/
def selTest (n : ℕ) (a b : ℤ) : Bool :=
  (decide (0 < a) == decide (0 < b)) && (n.primeFactorsList.all fun p => torsTest p n a b) &&
    twoTest n a b

lemma sqClass_one_int {F : Type*} [Field F] [CharZero F] :
    sqClass ((((1 : ℤ) : ℚ)) : F) = 1 := by
  push_cast; exact GoodPrime.sqClass_one' (F := F)

lemma mem_torsImage_iff {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {n : ℕ} (hn : n ≠ 0)
    {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Additive.ofMul (sqClass ((a : ℚ) : ℚ_[p])), Additive.ofMul (sqClass ((b : ℚ) : ℚ_[p]))) ∈
        LocalImage.torsImage ((0 : ℚ) : ℚ_[p]) ((n : ℚ) : ℚ_[p]) ((-n : ℚ) : ℚ_[p]) ↔
      torsTest p n a b = true := by
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn
  unfold torsTest
  rw [List.any_eq_true]
  have key : ∀ t : ℤ × ℤ, t.1 ≠ 0 → t.2 ≠ 0 →
      ((Additive.ofMul (sqClass ((a : ℚ) : ℚ_[p])), Additive.ofMul (sqClass ((b : ℚ) : ℚ_[p]))) =
        (Additive.ofMul (sqClass ((t.1 : ℚ) : ℚ_[p])), Additive.ofMul (sqClass ((t.2 : ℚ) : ℚ_[p]))) ↔
        (sqTestP p (a * t.1) && sqTestP p (b * t.2)) = true) := by
    intro t h1 h2
    rw [Prod.mk.injEq, Additive.ofMul.injective.eq_iff, Additive.ofMul.injective.eq_iff,
      Bool.and_eq_true, sqClass_int_eq_iff ha h1, sqClass_int_eq_iff hb h2,
      sqTestP_iff hp2 (mul_ne_zero ha h1), sqTestP_iff hp2 (mul_ne_zero hb h2)]
  constructor
  · intro hm
    simp only [LocalImage.torsImage, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with hm | hm | hm | hm
    · refine ⟨(1, 1), by simp [tlist], (key _ one_ne_zero one_ne_zero).1 ?_⟩
      rw [hm, sqClass_one_int]
    · refine ⟨(-(n : ℤ) ^ 2, -(n : ℤ)), by simp [tlist], (key _ (by simpa using hn') (by simpa using hn')).1 ?_⟩
      rw [hm]; push_cast; ring_nf
    · refine ⟨((n : ℤ), 2 * (n : ℤ) ^ 2), by simp [tlist], (key _ hn' (by positivity)).1 ?_⟩
      rw [hm]; push_cast; ring_nf
    · refine ⟨(-(n : ℤ), -2 * (n : ℤ)), by simp [tlist], (key _ (by simpa using hn') (by simpa using hn')).1 ?_⟩
      rw [hm]; push_cast; ring_nf
  · rintro ⟨t, ht, hT⟩
    simp only [tlist, List.mem_cons, List.mem_nil_iff, or_false] at ht
    simp only [LocalImage.torsImage, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases ht with rfl | rfl | rfl | rfl
    · left; rw [(key _ one_ne_zero one_ne_zero).2 hT, sqClass_one_int]
    · right; left; rw [(key _ (by simpa using hn') (by simpa using hn')).2 hT]; push_cast; ring_nf
    · right; right; left; rw [(key _ hn' (by positivity)).2 hT]; push_cast; ring_nf
    · right; right; right; rw [(key _ (by simpa using hn') (by simpa using hn')).2 hT]; push_cast; ring_nf

lemma mem_S2_iff {n : ℕ} (hn : n ≠ 0) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (sqClass ((a : ℚ) : ℚ_[2]), sqClass ((b : ℚ) : ℚ_[2])) ∈ CNTwo.S2 ((n : ℚ) : ℚ_[2]) ↔
      twoTest n a b = true := by
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn
  unfold twoTest
  rw [List.any_eq_true]
  have key : ∀ t : ℤ × ℤ, t.1 ≠ 0 → t.2 ≠ 0 →
      ((sqClass ((a : ℚ) : ℚ_[2]), sqClass ((b : ℚ) : ℚ_[2])) =
        (sqClass ((t.1 : ℚ) : ℚ_[2]), sqClass ((t.2 : ℚ) : ℚ_[2])) ↔
        (sqTest2 (a * t.1) && sqTest2 (b * t.2)) = true) := by
    intro t h1 h2
    rw [Prod.mk.injEq, Bool.and_eq_true, sqClass_int_eq_iff ha h1, sqClass_int_eq_iff hb h2,
      sqTest2_iff (mul_ne_zero ha h1), sqTest2_iff (mul_ne_zero hb h2)]
  have n1 : -(n : ℤ) ≠ 0 := by simpa using hn'
  have n10 : -10 * (n : ℤ) ≠ 0 := mul_ne_zero (by norm_num) hn'
  have n2 : -2 * (n : ℤ) ≠ 0 := mul_ne_zero (by norm_num) hn'
  have n5 : -5 * (n : ℤ) ≠ 0 := mul_ne_zero (by norm_num) hn'
  constructor
  · intro hm
    simp only [CNTwo.S2, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with hm | hm | hm | hm | hm | hm | hm | hm
    · exact ⟨(1, 1), by simp [s2list], (key _ one_ne_zero one_ne_zero).1 (by rw [hm, sqClass_one_int])⟩
    · exact ⟨(1, 5), by simp [s2list], (key _ one_ne_zero (by norm_num)).1 (by
        rw [hm, sqClass_one_int]; push_cast; rfl)⟩
    · exact ⟨((n : ℤ), 10), by simp [s2list], (key _ hn' (by norm_num)).1 (by rw [hm]; push_cast; rfl)⟩
    · exact ⟨((n : ℤ), 2), by simp [s2list], (key _ hn' (by norm_num)).1 (by rw [hm]; push_cast; rfl)⟩
    · exact ⟨(-(n : ℤ), -10 * (n : ℤ)), by simp [s2list], (key _ n1 n10).1 (by rw [hm]; push_cast; rfl)⟩
    · exact ⟨(-(n : ℤ), -2 * (n : ℤ)), by simp [s2list], (key _ n1 n2).1 (by rw [hm]; push_cast; rfl)⟩
    · exact ⟨(-1, -5 * (n : ℤ)), by simp [s2list], (key _ (by norm_num) n5).1 (by rw [hm]; push_cast; rfl)⟩
    · exact ⟨(-1, -(n : ℤ)), by simp [s2list], (key _ (by norm_num) n1).1 (by rw [hm]; push_cast; rfl)⟩
  · rintro ⟨t, ht, hT⟩
    simp only [s2list, List.mem_cons, List.mem_nil_iff, or_false] at ht
    simp only [CNTwo.S2, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · left; rw [(key _ one_ne_zero one_ne_zero).2 hT, sqClass_one_int]
    · right; left; rw [(key _ one_ne_zero (by norm_num)).2 hT, sqClass_one_int]; push_cast; rfl
    · right; right; left; rw [(key _ hn' (by norm_num)).2 hT]; push_cast; rfl
    · right; right; right; left; rw [(key _ hn' (by norm_num)).2 hT]; push_cast; rfl
    · right; right; right; right; left; rw [(key _ n1 n10).2 hT]; push_cast; rfl
    · right; right; right; right; right; left; rw [(key _ n1 n2).2 hT]; push_cast; rfl
    · right; right; right; right; right; right; left; rw [(key _ (by norm_num) n5).2 hT]; push_cast; rfl
    · right; right; right; right; right; right; right; rw [(key _ (by norm_num) n1).2 hT]; push_cast; rfl

lemma real_iff {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    sqClass (((a : ℚ) : ℝ)) = sqClass (((b : ℚ) : ℝ)) ↔ (decide (0 < a) == decide (0 < b)) = true := by
  have hne : (1 : SqClass ℝ) ≠ sqClass (-1 : ℝ) := by
    intro h
    have := (sqClass_eq_one_iff (by norm_num : (-1 : ℝ) ≠ 0)).1 h.symm
    obtain ⟨r, hr⟩ := this
    nlinarith [sq_nonneg r]
  have cls : ∀ c : ℤ, c ≠ 0 → sqClass (((c : ℚ) : ℝ)) = if 0 < c then 1 else sqClass (-1 : ℝ) := by
    intro c hc
    split_ifs with h
    · exact Selmer.sqClass_real_of_pos (by exact_mod_cast h)
    · exact Selmer.sqClass_real_of_neg (by
        have : c < 0 := lt_of_le_of_ne (not_lt.1 h) hc
        exact_mod_cast this)
  rw [cls a ha, cls b hb]
  by_cases h1 : 0 < a <;> by_cases h2 : 0 < b <;> simp [h1, h2, hne, hne.symm]

/-- **Decidable description of `Sel⁽²⁾(E_n)`** (`n` odd squarefree) on pairs supported on `2n`. -/
theorem mem_selmer2_iff_selTest {n : ℕ} (hn : Squarefree n) (hodd : Odd n) {a b : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hsa : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a → p ∣ 2 * n)
    (hsb : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ b → p ∣ 2 * n) :
    (Additive.ofMul (sqClass (a : ℚ)), Additive.ofMul (sqClass (b : ℚ))) ∈
        Selmer.selmer2 (ECN_isRoots n) (CNLocal.ECN_ne₁₂ hn) (CNLocal.ECN_ne₁₃ hn)
          (CNLocal.ECN_ne₂₃ hn) ↔
      selTest n a b = true := by
  have hn0 : n ≠ 0 := by rintro rfl; exact not_squarefree_zero hn
  rw [ECNSelmer.ECN_mem_selmer2_iff hn hodd hsa hsb, selTest, Bool.and_eq_true, Bool.and_eq_true,
    real_iff ha hb, mem_S2_iff hn0 ha hb, List.all_eq_true]
  have hP : (∀ (p : ℕ) (hp : p.Prime), p ∣ n → p ≠ 2 → haveI := Fact.mk hp;
        (Additive.ofMul (sqClass ((a : ℚ) : ℚ_[p])), Additive.ofMul (sqClass ((b : ℚ) : ℚ_[p]))) ∈
          LocalImage.torsImage ((0 : ℚ) : ℚ_[p]) ((n : ℚ) : ℚ_[p]) ((-n : ℚ) : ℚ_[p])) ↔
      ∀ p ∈ n.primeFactorsList, torsTest p n a b = true := by
    constructor
    · intro h p hp
      rw [Nat.mem_primeFactorsList hn0] at hp
      have hp2 : p ≠ 2 := by
        rintro rfl; obtain ⟨k, hk⟩ := hodd; omega
      have := Fact.mk hp.1
      exact (mem_torsImage_iff hp2 hn0 ha hb).1 (h p hp.1 hp.2 hp2)
    · intro h p hp hpn hp2
      have := Fact.mk hp
      exact (mem_torsImage_iff hp2 hn0 ha hb).2 (h p ((Nat.mem_primeFactorsList hn0).2 ⟨hp, hpn⟩))
  rw [hP]
  tauto

/-! ### Representatives and the cardinality bound -/

/-- Signed divisors of `2n`. -/
def Dset (n : ℕ) : Finset ℤ :=
  ((2 * n).divisors.image (fun m : ℕ => (m : ℤ))) ∪ ((2 * n).divisors.image (fun m : ℕ => -(m : ℤ)))

lemma mem_Dset {n : ℕ} (hn : n ≠ 0) {d : ℤ} (hd : d.natAbs ∣ 2 * n) : d ∈ Dset n := by
  have h2n : 2 * n ≠ 0 := by omega
  unfold Dset
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  rcases Int.natAbs_eq d with h | h
  · left; exact ⟨d.natAbs, Nat.mem_divisors.2 ⟨hd, h2n⟩, h.symm⟩
  · right; exact ⟨d.natAbs, Nat.mem_divisors.2 ⟨hd, h2n⟩, h.symm⟩

lemma supp_of_mem_Dset {n : ℕ} {d : ℤ} (hd : d ∈ Dset n) :
    d ≠ 0 ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ d → p ∣ 2 * n := by
  unfold Dset at hd
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hd
  rcases hd with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩ <;> obtain ⟨hm1, hm2⟩ := Nat.mem_divisors.1 hm
  · refine ⟨by exact_mod_cast (Nat.pos_of_dvd_of_pos hm1 (Nat.pos_of_ne_zero hm2)).ne', ?_⟩
    intro p _ hp; exact (Int.natCast_dvd_natCast.1 hp).trans hm1
  · refine ⟨by simpa using (Nat.pos_of_dvd_of_pos hm1 (Nat.pos_of_ne_zero hm2)).ne', ?_⟩
    intro p _ hp; rw [Int.dvd_neg] at hp; exact (Int.natCast_dvd_natCast.1 hp).trans hm1

/-- A rational with even valuation at every prime outside `S` has a squarefree integer
representative dividing `∏ S`. -/
lemma exists_rep (S : Finset ℕ) {q : ℚ} (hq : q ≠ 0)
    (hS : ∀ p : ℕ, (hp : p.Prime) → p ∉ S → have := Fact.mk hp; Even (padicValRat p q)) :
    ∃ d : ℤ, d.natAbs ∣ ∏ p ∈ S.filter Nat.Prime, p ∧ sqClass q = sqClass (d : ℚ) := by
  obtain ⟨r, d, hrd, hd⟩ := IsFractionRing.exists_sq_mul_squarefree ℤ q
  simp only [algebraMap_int_eq, eq_intCast] at hrd
  have hr : r ≠ 0 := by rintro rfl; simp at hrd; exact hq hrd.symm
  have hd0 : (d : ℚ) ≠ 0 := by rintro h0; rw [h0, mul_zero] at hrd; exact hq hrd.symm
  refine ⟨d, ?_, ?_⟩
  · have hsq : Squarefree d.natAbs := Int.squarefree_natAbs.2 hd
    have hsub : d.natAbs.primeFactors ⊆ S.filter Nat.Prime := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      rw [Finset.mem_filter]
      refine ⟨?_, hpp⟩
      by_contra hpS
      have := Fact.mk hpp
      have hev := hS p hpp hpS
      rw [← hrd, padicValRat.mul (pow_ne_zero 2 hr) hd0, padicValRat.pow,
        padicValRat.of_int, padicValInt] at hev
      have h1 : multiplicity p d.natAbs = 1 := by
        rw [← Nat.factorization_def _ hpp]
        exact Nat.factorization_eq_one_of_squarefree hsq hpp hpd
      rw [h1] at hev
      obtain ⟨k, hk⟩ := hev
      push_cast at hk
      omega
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  · rw [← hrd, mul_comm, sqClass_mul_sq hd0 hr]

lemma prod_primeFactors_two_mul {n : ℕ} (hn : Squarefree n) (hodd : Odd n) :
    ∏ p ∈ (2 * n).primeFactors.filter Nat.Prime, p = 2 * n := by
  have hsq : Squarefree (2 * n) := by
    rw [Nat.squarefree_mul_iff]
    refine ⟨?_, Nat.squarefree_two, hn⟩
    rw [Nat.coprime_two_left]; exact hodd
  rw [Finset.filter_true_of_mem (fun p hp => Nat.prime_of_mem_primeFactors hp),
    Nat.prod_primeFactors_of_squarefree hsq]

lemma badNat_dvd {n : ℕ} {p : ℕ} (hp : p.Prime) (hpn : ¬ p ∣ 2 * n) :
    ¬ p ∣ badNat 0 n (-n) ∧ ¬ p ∣ badNat n 0 (-n) := by
  have hpn' : ¬ p ∣ n := fun h => hpn (h.mul_left 2)
  have e1 : badNat (0 : ℚ) n (-n) = n * n := by
    simp [badNat]
  have e2 : badNat (n : ℚ) 0 (-n) = n * (2 * n) := by
    simp only [badNat, sub_zero, sub_neg_eq_add]
    have h2 : (n : ℚ) + n = ((2 * n : ℕ) : ℚ) := by push_cast; ring
    rw [h2, Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast]
    have h3 : (-(n : ℚ)).den = 1 := by rw [Rat.neg_den]; exact Rat.den_natCast n
    simp only [Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast, h3, Rat.den_zero,
      mul_one, one_mul]
  rw [e1, e2]
  constructor
  · intro h; rcases (Nat.Prime.dvd_mul hp).1 h with h | h <;> exact hpn' h
  · intro h; rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · exact hpn' h
    · exact hpn h

/-- Every element of `Sel⁽²⁾(E_n)` is the class of a pair in `Dset n × Dset n`. -/
theorem selmer2_subset_image {n : ℕ} (hn : Squarefree n) (hodd : Odd n)
    (d : Additive (SqClass ℚ) × Additive (SqClass ℚ))
    (hd : d ∈ Selmer.selmer2 (ECN_isRoots n) (CNLocal.ECN_ne₁₂ hn) (CNLocal.ECN_ne₁₃ hn)
      (CNLocal.ECN_ne₂₃ hn)) :
    ∃ a ∈ Dset n, ∃ b ∈ Dset n, d = (Additive.ofMul (sqClass (a : ℚ)), Additive.ofMul (sqClass (b : ℚ))) := by
  have hn0 : n ≠ 0 := by rintro rfl; exact not_squarefree_zero hn
  have hloc := ((Selmer.mem_selmer2 _ _ _ _).1 hd).1
  obtain ⟨u, hu⟩ := SqClass.mk_surjective (Additive.toMul d.1)
  obtain ⟨w, hw⟩ := SqClass.mk_surjective (Additive.toMul d.2)
  have hu0 : (u : ℚ) ≠ 0 := u.ne_zero
  have hw0 : (w : ℚ) ≠ 0 := w.ne_zero
  have hus : sqClass (u : ℚ) = Additive.toMul d.1 := by
    rw [sqClass_of_ne hu0, ← hu]; congr 1; ext; simp
  have hws : sqClass (w : ℚ) = Additive.toMul d.2 := by
    rw [sqClass_of_ne hw0, ← hw]; congr 1; ext; simp
  obtain ⟨a, ha, hua⟩ := exists_rep (2 * n).primeFactors hu0 (fun p hp hpS => by
    have := Fact.mk hp
    have hpn : ¬ p ∣ 2 * n := fun h => hpS (Nat.mem_primeFactors.2 ⟨hp, h, by omega⟩)
    obtain ⟨P, hP⟩ := hloc p hp
    have h1 : deltaPt ((ECN n).map (Rat.castHom ℚ_[p])) ((Rat.castHom ℚ_[p]) 0)
        ((Rat.castHom ℚ_[p]) n) ((Rat.castHom ℚ_[p]) (-n)) P =
        Selmer.sqMap (Rat.castHom ℚ_[p]) (Additive.toMul d.1) :=
      congrArg (fun z => Additive.toMul z.1) hP
    rw [← hus] at h1
    exact Selmer.even_of_deltaPt_eq (ECN_isRoots n) (CNLocal.ECN_ne₁₂ hn) (CNLocal.ECN_ne₁₃ hn)
      (badNat_dvd hp hpn).1 hu0 P h1)
  obtain ⟨b, hb, hwb⟩ := exists_rep (2 * n).primeFactors hw0 (fun p hp hpS => by
    have := Fact.mk hp
    have hpn : ¬ p ∣ 2 * n := fun h => hpS (Nat.mem_primeFactors.2 ⟨hp, h, by omega⟩)
    obtain ⟨P, hP⟩ := hloc p hp
    have h1 : deltaPt ((ECN n).map (Rat.castHom ℚ_[p])) ((Rat.castHom ℚ_[p]) n)
        ((Rat.castHom ℚ_[p]) 0) ((Rat.castHom ℚ_[p]) (-n)) P =
        Selmer.sqMap (Rat.castHom ℚ_[p]) (Additive.toMul d.2) :=
      congrArg (fun z => Additive.toMul z.2) hP
    rw [← hws] at h1
    exact Selmer.even_of_deltaPt_eq (ECN_isRoots n).swap₁₂ (Ne.symm (CNLocal.ECN_ne₁₂ hn))
      (CNLocal.ECN_ne₂₃ hn) (badNat_dvd hp hpn).2 hw0 P h1)
  rw [prod_primeFactors_two_mul hn hodd] at ha hb
  refine ⟨a, mem_Dset hn0 ha, b, mem_Dset hn0 hb, ?_⟩
  apply Prod.ext
  · show d.1 = Additive.ofMul (sqClass (a : ℚ)); rw [← hua, hus]; rfl
  · show d.2 = Additive.ofMul (sqClass (b : ℚ)); rw [← hwb, hws]; rfl

/-- **`#Sel⁽²⁾(E_n)` is bounded by a decidable count.** -/
theorem card_selmer2_le {n : ℕ} (hn : Squarefree n) (hodd : Odd n) :
    Nat.card (Selmer.selmer2 (ECN_isRoots n) (CNLocal.ECN_ne₁₂ hn) (CNLocal.ECN_ne₁₃ hn)
      (CNLocal.ECN_ne₂₃ hn)) ≤ ((Dset n ×ˢ Dset n).filter (fun ab => selTest n ab.1 ab.2)).card := by
  set T := (Dset n ×ˢ Dset n).filter (fun ab => selTest n ab.1 ab.2)
  set f : ℤ × ℤ → Additive (SqClass ℚ) × Additive (SqClass ℚ) :=
    fun ab => (Additive.ofMul (sqClass (ab.1 : ℚ)), Additive.ofMul (sqClass (ab.2 : ℚ)))
  have hsub : ((Selmer.selmer2 (ECN_isRoots n) (CNLocal.ECN_ne₁₂ hn) (CNLocal.ECN_ne₁₃ hn)
      (CNLocal.ECN_ne₂₃ hn) : Set _)) ⊆ (f '' (T : Set (ℤ × ℤ))) := by
    intro d hd
    obtain ⟨a, ha, b, hb, rfl⟩ := selmer2_subset_image hn hodd d hd
    refine ⟨(a, b), ?_, rfl⟩
    have ⟨ha0, hsa⟩ := supp_of_mem_Dset ha
    have ⟨hb0, hsb⟩ := supp_of_mem_Dset hb
    simp only [T, Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq]
    exact ⟨⟨ha, hb⟩, (mem_selmer2_iff_selTest hn hodd ha0 hb0 hsa hsb).1 hd⟩
  have hfin : (f '' (T : Set (ℤ × ℤ))).Finite := (T.finite_toSet).image f
  calc Nat.card _ ≤ Nat.card (f '' (T : Set (ℤ × ℤ))) := Nat.card_mono hfin hsub
    _ ≤ Nat.card (T : Set (ℤ × ℤ)) := Nat.card_image_le T.finite_toSet
    _ = T.card := Nat.card_coe_set_eq _ |>.trans (Set.ncard_coe_finset T)

/-! ### Separating square classes of integers by local tests -/

/-- `sepTest L a b = true` certifies `[a] ≠ [b]` in `ℚˣ/(ℚˣ)²`: the classes differ at `∞`, at `2`,
or at some odd prime of `L`. -/
def sepTest (L : List ℕ) (a b : ℤ) : Bool :=
  !(decide (0 < a) == decide (0 < b)) || !sqTest2 (a * b) || L.any (fun p => !sqTestP p (a * b))

lemma sqClass_cast_eq {K : Type*} [Field K] [CharZero K] {a b : ℚ} (e : sqClass a = sqClass b) :
    sqClass ((a : K)) = sqClass ((b : K)) := by
  have := congrArg (Selmer.sqMap (Rat.castHom K)) e
  simpa [Selmer.sqMap_sqClass] using this

theorem sqClass_ne_of_sepTest {L : List ℕ} (hL : ∀ p ∈ L, p.Prime ∧ p ≠ 2) {a b : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : sepTest L a b = true) :
    sqClass (a : ℚ) ≠ sqClass (b : ℚ) := by
  intro e
  unfold sepTest at h
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true] at h
  rcases h with (h | h) | ⟨p, hp, hpt⟩
  · have := (real_iff ha hb).1 (sqClass_cast_eq (K := ℝ) e)
    rw [h] at this; exact Bool.false_ne_true this
  · have := (sqTest2_iff (mul_ne_zero ha hb)).1 ((sqClass_int_eq_iff ha hb).1
      (sqClass_cast_eq (K := ℚ_[2]) e))
    rw [h] at this; exact Bool.false_ne_true this
  · have := Fact.mk (hL p hp).1
    have := (sqTestP_iff (hL p hp).2 (mul_ne_zero ha hb)).1 ((sqClass_int_eq_iff ha hb).1
      (sqClass_cast_eq (K := ℚ_[p]) e))
    rw [hpt] at this; exact Bool.false_ne_true this

end BsdB.SelTest
