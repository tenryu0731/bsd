import BsdB.CNTwoEven
import BsdB.SelTest

/-!
# The 2-Selmer group of `E_n : y² = x³ - n²x` for even squarefree `n`, explicitly

Same as `ECNSelmer`/`SelTest`, with the local image at `2` replaced by `CNTwoEven.S2E n`
(`v₂(n) = 1`). Every Selmer class is represented by integers `a, b` with `|a|, |b| ∣ n`.
-/

open WeierstrassCurve WeierstrassCurve.Affine BSDTrackA

namespace BsdB.SelTestEven

open Selmer SelTest ECNSelmer

variable {n : ℕ}

/-- **The 2-Selmer group of `E_n`** (`n` even, squarefree), on classes supported on `2n`. -/
theorem ECN_mem_selmer2_iff (hn : Squarefree n) (hev : Even n) {a b : ℤ}
    (hsa : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a → p ∣ 2 * n)
    (hsb : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ b → p ∣ 2 * n) :
    (Additive.ofMul (sqClass (a : ℚ)), Additive.ofMul (sqClass (b : ℚ))) ∈
        selmer2 (ECN_isRoots n) (CNLocal.ECN_ne₁₂ hn) (CNLocal.ECN_ne₁₃ hn) (CNLocal.ECN_ne₂₃ hn) ↔
      sqClass ((a : ℚ) : ℝ) = sqClass ((b : ℚ) : ℝ) ∧
      (∀ (p : ℕ) (hp : p.Prime), p ∣ n → p ≠ 2 → haveI := Fact.mk hp;
        (Additive.ofMul (sqClass ((a : ℚ) : ℚ_[p])), Additive.ofMul (sqClass ((b : ℚ) : ℚ_[p]))) ∈
          LocalImage.torsImage ((0 : ℚ) : ℚ_[p]) ((n : ℚ) : ℚ_[p]) ((-n : ℚ) : ℚ_[p])) ∧
      (sqClass ((a : ℚ) : ℚ_[2]), sqClass ((b : ℚ) : ℚ_[2])) ∈ CNTwoEven.S2E ((n : ℚ) : ℚ_[2]) := by
  have hn0 : n ≠ 0 := by rintro rfl; exact not_squarefree_zero hn
  have hnq : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  rw [mem_selmer2]
  constructor
  · rintro ⟨hp, hR⟩
    refine ⟨?_, ?_, ?_⟩
    · have := (mem_localCond_real_mid_iff _ _ _ _ (by linarith) hnq _).1 hR
      rw [show Additive.toMul (Additive.ofMul (sqClass (a : ℚ))) = sqClass (a : ℚ) from rfl,
        show Additive.toMul (Additive.ofMul (sqClass (b : ℚ))) = sqClass (b : ℚ) from rfl,
        sqMap_sqClass, sqMap_sqClass] at this
      simpa using this
    · intro p hpp hpn hp2
      have := Fact.mk hpp
      have := (CNLocal.ECN_mem_localCond_iff (p := p) hp2 hn hpn _).1 (hp p hpp)
      rwa [locMap_pair] at this
    · have := (CNTwoEven.ECN_mem_localCond_two_iff hn hev _).1 (hp 2 Nat.prime_two)
      simpa [sqMap_sqClass] using this
  · rintro ⟨hR, hodd', h2⟩
    refine ⟨fun p hpp => ?_, ?_⟩
    · have := Fact.mk hpp
      by_cases hp2 : p = 2
      · subst hp2
        exact (CNTwoEven.ECN_mem_localCond_two_iff hn hev _).2 (by simpa [sqMap_sqClass] using h2)
      by_cases hpn : p ∣ n
      · exact (CNLocal.ECN_mem_localCond_iff hp2 hn hpn _).2
          (by rw [locMap_pair]; exact hodd' p hpp hpn hp2)
      · have hp2n : ¬ p ∣ 2 * n := by
          intro hd
          rcases (Nat.Prime.dvd_mul hpp).1 hd with h' | h'
          · exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).1 h')
          · exact hpn h'
        have hpn' : ¬ (p : ℤ) ∣ (n : ℤ) := by exact_mod_cast hpn
        have hp2n' : ¬ (p : ℤ) ∣ (2 * n : ℤ) := by exact_mod_cast hp2n
        have ha' : ¬ (p : ℤ) ∣ a := fun hd => hp2n (hsa p hpp hd)
        have hb' : ¬ (p : ℤ) ∣ b := fun hd => hp2n (hsb p hpp hd)
        refine GoodPrime.mem_localCond_of_units hp2 _ _ _ _ (by simp)
          (by simpa using Padic.norm_int_le_one (p := p) n)
          (by simpa using Padic.norm_int_le_one (p := p) (-n)) ?_ ?_ ?_
          (a := (a : ℚ)) (b := (b : ℚ)) (norm_intCast_eq_one ha') (norm_intCast_eq_one hb')
        · have := norm_intCast_eq_one (p := p) (k := -(n : ℤ)) (by rwa [Int.dvd_neg])
          simpa using this
        · have := norm_intCast_eq_one (p := p) (k := (n : ℤ)) hpn'
          simpa using this
        · have := norm_intCast_eq_one (p := p) (k := 2 * (n : ℤ)) hp2n'
          have e : ((n : ℚ) - -(n : ℚ)) = ((2 * (n : ℤ) : ℤ) : ℚ) := by push_cast; ring
          rw [e]; exact this
    · refine (mem_localCond_real_mid_iff _ _ _ _ (by linarith) hnq _).2 ?_
      rw [show Additive.toMul (Additive.ofMul (sqClass (a : ℚ))) = sqClass (a : ℚ) from rfl,
        show Additive.toMul (Additive.ofMul (sqClass (b : ℚ))) = sqClass (b : ℚ) from rfl,
        sqMap_sqClass, sqMap_sqClass]
      simpa using hR

/-! ### The decidable test -/

/-- Integer representatives of the eight classes at `2` (`n` even). -/
def s2Elist (n : ℕ) : List (ℤ × ℤ) :=
  let c : ℤ := n
  [(1, 1), (-1, -c), (c, 2), (5, 5 - c), (-c, -2 * c), (-5, -c * (5 - c)), (5 * c, 2 * (5 - c)),
    (-5 * c, -2 * c * (5 - c))]

def twoTestE (n : ℕ) (a b : ℤ) : Bool :=
  (s2Elist n).any fun t => sqTest2 (a * t.1) && sqTest2 (b * t.2)

/-- The complete Selmer test for `(a, b)` on `E_n`, `n` even. -/
def selTestE (n : ℕ) (a b : ℤ) : Bool :=
  (decide (0 < a) == decide (0 < b)) && (n.primeFactorsList.all fun p => p == 2 || torsTest p n a b) &&
    twoTestE n a b

lemma five_sub_ne (hev : Even n) : (5 : ℤ) - n ≠ 0 := by
  obtain ⟨k, hk⟩ := hev; omega

lemma mem_S2E_iff (hn : n ≠ 0) (hev : Even n) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (sqClass ((a : ℚ) : ℚ_[2]), sqClass ((b : ℚ) : ℚ_[2])) ∈ CNTwoEven.S2E ((n : ℚ) : ℚ_[2]) ↔
      twoTestE n a b = true := by
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn
  have h5 := five_sub_ne hev
  unfold twoTestE s2Elist
  rw [List.any_eq_true]
  have key : ∀ t : ℤ × ℤ, t.1 ≠ 0 → t.2 ≠ 0 →
      ((sqClass ((a : ℚ) : ℚ_[2]), sqClass ((b : ℚ) : ℚ_[2])) =
        (sqClass ((t.1 : ℚ) : ℚ_[2]), sqClass ((t.2 : ℚ) : ℚ_[2])) ↔
        (sqTest2 (a * t.1) && sqTest2 (b * t.2)) = true) := by
    intro t h1 h2
    rw [Prod.mk.injEq, Bool.and_eq_true, sqClass_int_eq_iff ha h1, sqClass_int_eq_iff hb h2,
      sqTest2_iff (mul_ne_zero ha h1), sqTest2_iff (mul_ne_zero hb h2)]
  have n1 : -(n : ℤ) ≠ 0 := by simpa using hn'
  have n2 : -2 * (n : ℤ) ≠ 0 := mul_ne_zero (by norm_num) hn'
  have n3 : -(n : ℤ) * (5 - n) ≠ 0 := mul_ne_zero n1 h5
  have n4 : 5 * (n : ℤ) ≠ 0 := mul_ne_zero (by norm_num) hn'
  have n5 : 2 * ((5 : ℤ) - n) ≠ 0 := mul_ne_zero (by norm_num) h5
  have n6 : -5 * (n : ℤ) ≠ 0 := mul_ne_zero (by norm_num) hn'
  have n7 : -2 * (n : ℤ) * (5 - n) ≠ 0 := mul_ne_zero n2 h5
  constructor
  · intro hm
    simp only [CNTwoEven.S2E, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with hm | hm | hm | hm | hm | hm | hm | hm
    · exact ⟨_, by simp, (key (1, 1) one_ne_zero one_ne_zero).1 (by rw [hm, sqClass_one_int])⟩
    · exact ⟨_, by simp, (key (-1, -(n : ℤ)) (by norm_num) n1).1 (by rw [hm]; push_cast; rfl)⟩
    · exact ⟨_, by simp, (key ((n : ℤ), 2) hn' (by norm_num)).1 (by rw [hm]; push_cast; rfl)⟩
    · exact ⟨_, by simp, (key (5, 5 - (n : ℤ)) (by norm_num) h5).1 (by rw [hm]; push_cast; rfl)⟩
    · exact ⟨_, by simp, (key (-(n : ℤ), -2 * (n : ℤ)) n1 n2).1 (by rw [hm]; push_cast; rfl)⟩
    · exact ⟨_, by simp, (key (-5, -(n : ℤ) * (5 - n)) (by norm_num) n3).1
        (by rw [hm]; push_cast; rfl)⟩
    · exact ⟨_, by simp, (key (5 * (n : ℤ), 2 * (5 - n)) n4 n5).1 (by rw [hm]; push_cast; rfl)⟩
    · exact ⟨_, by simp, (key (-5 * (n : ℤ), -2 * (n : ℤ) * (5 - n)) n6 n7).1
        (by rw [hm]; push_cast; rfl)⟩
  · rintro ⟨t, ht, hT⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    simp only [CNTwoEven.S2E, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · left; rw [(key _ one_ne_zero one_ne_zero).2 hT, sqClass_one_int]
    · right; left; rw [(key _ (by norm_num) n1).2 hT]; push_cast; rfl
    · right; right; left; rw [(key _ hn' (by norm_num)).2 hT]; push_cast; rfl
    · right; right; right; left; rw [(key _ (by norm_num) h5).2 hT]; push_cast; rfl
    · right; right; right; right; left; rw [(key _ n1 n2).2 hT]; push_cast; rfl
    · right; right; right; right; right; left; rw [(key _ (by norm_num) n3).2 hT]; push_cast; rfl
    · right; right; right; right; right; right; left; rw [(key _ n4 n5).2 hT]; push_cast; rfl
    · right; right; right; right; right; right; right; rw [(key _ n6 n7).2 hT]; push_cast; rfl

/-- **Decidable description of `Sel⁽²⁾(E_n)`** (`n` even squarefree) on pairs supported on `2n`. -/
theorem mem_selmer2_iff_selTestE (hn : Squarefree n) (hev : Even n) {a b : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hsa : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a → p ∣ 2 * n)
    (hsb : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ b → p ∣ 2 * n) :
    (Additive.ofMul (sqClass (a : ℚ)), Additive.ofMul (sqClass (b : ℚ))) ∈
        Selmer.selmer2 (ECN_isRoots n) (CNLocal.ECN_ne₁₂ hn) (CNLocal.ECN_ne₁₃ hn)
          (CNLocal.ECN_ne₂₃ hn) ↔
      selTestE n a b = true := by
  have hn0 : n ≠ 0 := by rintro rfl; exact not_squarefree_zero hn
  rw [ECN_mem_selmer2_iff hn hev hsa hsb, selTestE, Bool.and_eq_true, Bool.and_eq_true,
    real_iff ha hb, mem_S2E_iff hn0 hev ha hb, List.all_eq_true]
  have hP : (∀ (p : ℕ) (hp : p.Prime), p ∣ n → p ≠ 2 → haveI := Fact.mk hp;
        (Additive.ofMul (sqClass ((a : ℚ) : ℚ_[p])), Additive.ofMul (sqClass ((b : ℚ) : ℚ_[p]))) ∈
          LocalImage.torsImage ((0 : ℚ) : ℚ_[p]) ((n : ℚ) : ℚ_[p]) ((-n : ℚ) : ℚ_[p])) ↔
      ∀ p ∈ n.primeFactorsList, (p == 2 || torsTest p n a b) = true := by
    constructor
    · intro h p hp
      rw [Nat.mem_primeFactorsList hn0] at hp
      by_cases hp2 : p = 2
      · simp [hp2]
      have := Fact.mk hp.1
      simp only [Bool.or_eq_true, beq_iff_eq, hp2, false_or]
      exact (mem_torsImage_iff hp2 hn0 ha hb).1 (h p hp.1 hp.2 hp2)
    · intro h p hp hpn hp2
      have := Fact.mk hp
      have h' := h p ((Nat.mem_primeFactorsList hn0).2 ⟨hp, hpn⟩)
      simp only [Bool.or_eq_true, beq_iff_eq, hp2, false_or] at h'
      exact (mem_torsImage_iff hp2 hn0 ha hb).2 h'
  rw [hP]
  tauto

/-! ### Representatives -/

lemma prod_primeFactors_two_mul (hn : Squarefree n) (hev : Even n) :
    ∏ p ∈ (2 * n).primeFactors.filter Nat.Prime, p = n := by
  have hn0 : n ≠ 0 := by rintro rfl; exact not_squarefree_zero hn
  have h2 : (2 * n).primeFactors = n.primeFactors := by
    rw [Nat.primeFactors_mul two_ne_zero hn0, Nat.Prime.primeFactors Nat.prime_two]
    ext p
    simp only [Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro (rfl | h)
      · exact Nat.mem_primeFactors.2 ⟨Nat.prime_two, even_iff_two_dvd.1 hev, hn0⟩
      · exact h
    · exact Or.inr
  rw [h2, Finset.filter_true_of_mem (fun p hp => Nat.prime_of_mem_primeFactors hp),
    Nat.prod_primeFactors_of_squarefree hn]

/-- Every element of `Sel⁽²⁾(E_n)` (`n` even) is the class of a pair of divisors of `±n`. -/
theorem selmer2_subset (hn : Squarefree n) (hev : Even n)
    (d : Additive (SqClass ℚ) × Additive (SqClass ℚ))
    (hd : d ∈ Selmer.selmer2 (ECN_isRoots n) (CNLocal.ECN_ne₁₂ hn) (CNLocal.ECN_ne₁₃ hn)
      (CNLocal.ECN_ne₂₃ hn)) :
    ∃ a b : ℤ, a.natAbs ∣ n ∧ b.natAbs ∣ n ∧
      d = (Additive.ofMul (sqClass (a : ℚ)), Additive.ofMul (sqClass (b : ℚ))) := by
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
  rw [prod_primeFactors_two_mul hn hev] at ha hb
  refine ⟨a, b, ha, hb, ?_⟩
  apply Prod.ext
  · show d.1 = Additive.ofMul (sqClass (a : ℚ)); rw [← hua, hus]; rfl
  · show d.2 = Additive.ofMul (sqClass (b : ℚ)); rw [← hwb, hws]; rfl

end BsdB.SelTestEven
