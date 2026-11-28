import BsdB.RankPrime1
import BsdB.SqfreeInj

/-!
# Track B: `#Sel⁽²⁾(E_p) = 16` for every prime `p ≡ 1 (mod 8)`

All 16 candidate classes `(ε p^i, ε 2^k p^j)` of `RankPrime1` lie in `Sel⁽²⁾(E_p)`: at `p` the
units `-1, 2` are squares, so the local image `W[2]`-image is `{1, [p]}²`; at `2` and `∞` the
conditions are those of `RankPrime1`. The 16 classes are distinct (`SqfreeInj`). Hence, by the
exact 2-descent formula (`Selmer.two_pow_rank_add_two_mul_index`, valid for every rank),

  `2^(rank E_p(ℚ) + 2) · [Sel⁽²⁾ : δ(E_p(ℚ))] = 16`,

i.e. `rank E_p(ℚ) + dim_{𝔽₂} Ш(E_p/ℚ)[2] = 2`, and `rank E_p(ℚ) = 2 ↔ Ш(E_p/ℚ)[2] = 0`.
-/

open WeierstrassCurve BSDTrackA

namespace BsdB.RankPrime1

open SelTest

variable {p : ℕ}

lemma not_dvd_neg_one (hp : p.Prime) : ¬ (p : ℤ) ∣ -1 := fun h => by
  have := Int.eq_one_of_dvd_one (by positivity) (Int.dvd_neg.1 h)
  have := hp.two_le; omega

lemma not_dvd_two (hp : p.Prime) (h8 : p % 8 = 1) : ¬ (p : ℤ) ∣ 2 := fun h => by
  have h' : p ∣ 2 := by exact_mod_cast h
  have := Nat.le_of_dvd (by norm_num) h'
  have := hp.two_le; omega

lemma sqClass_neg_one_p [hp : Fact p.Prime] (h8 : p % 8 = 1) : sqClass (-1 : ℚ_[p]) = 1 := by
  have h := (SqClassCompute.sqClass_padic_unit_eq_one_iff (p := p) (by omega)
    (not_dvd_neg_one hp.out)).2 (by push_cast; exact ZMod.exists_sq_eq_neg_one_iff.2 (by omega))
  simpa using h

lemma sqClass_two_p' [hp : Fact p.Prime] (h8 : p % 8 = 1) : sqClass (2 : ℚ_[p]) = 1 := by
  have h := (SqClassCompute.sqClass_padic_unit_eq_one_iff (p := p) (w := 2) (by omega)
    (not_dvd_two hp.out h8)).2 (by push_cast; exact (ZMod.exists_sq_eq_two_iff (by omega)).2 (Or.inl h8))
  simpa using h

lemma sqClass_L4_p [Fact p.Prime] (h8 : p % 8 = 1) {u : ℤ} (hu : u ∈ L4) :
    sqClass ((u : ℚ_[p])) = 1 := by
  simp only [L4, List.mem_cons, List.mem_nil_iff, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · simpa using GoodPrime.sqClass_one' (F := ℚ_[p])
  · simpa using sqClass_two_p' h8
  · simpa using sqClass_neg_one_p h8
  · have := sqClass_mul (F := ℚ_[p]) (a := -1) (b := 2) (by norm_num) (by norm_num)
    rw [sqClass_neg_one_p h8, sqClass_two_p' h8, mul_one] at this
    simpa [show (-1 : ℚ_[p]) * 2 = -2 by ring] using this

lemma clsP [hp : Fact p.Prime] (h8 : p % 8 = 1) {u : ℤ} (hu : u ∈ L4) {j : ℕ} (hj : j ≤ 1) :
    sqClass ((((u * (p : ℤ) ^ j : ℤ) : ℚ)) : ℚ_[p]) = sqClass ((p : ℚ_[p])) ^ j := by
  have hu0 : (u : ℚ_[p]) ≠ 0 := by exact_mod_cast L4_ne_zero hu
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  push_cast
  interval_cases j
  · simp only [pow_zero, mul_one]; exact sqClass_L4_p h8 hu
  · rw [pow_one, pow_one, sqClass_mul hu0 hp0, sqClass_L4_p h8 hu, one_mul]

lemma torsImage_eq [Fact p.Prime] (h8 : p % 8 = 1) :
    LocalImage.torsImage ((0 : ℚ) : ℚ_[p]) ((p : ℚ) : ℚ_[p]) ((-p : ℚ) : ℚ_[p]) =
      {(Additive.ofMul 1, Additive.ofMul 1),
        (Additive.ofMul 1, Additive.ofMul (sqClass (p : ℚ_[p]))),
        (Additive.ofMul (sqClass (p : ℚ_[p])), Additive.ofMul 1),
        (Additive.ofMul (sqClass (p : ℚ_[p])), Additive.ofMul (sqClass (p : ℚ_[p])))} := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hm1 := sqClass_neg_one_p (p := p) h8
  have h2 := sqClass_two_p' (p := p) h8
  have e1 : sqClass (((0 : ℚ_[p]) - p) * (0 - -p)) = 1 := by
    rw [show ((0 : ℚ_[p]) - p) * (0 - -p) = -1 * (p : ℚ_[p]) ^ 2 by ring,
      sqClass_mul_sq (by norm_num) hp0, hm1]
  have e2 : sqClass ((0 : ℚ_[p]) - p) = sqClass (p : ℚ_[p]) := by
    rw [show (0 : ℚ_[p]) - p = -1 * p by ring, sqClass_mul (by norm_num) hp0, hm1, one_mul]
  have e3 : sqClass ((p : ℚ_[p]) * (p - -p)) = 1 := by
    rw [show (p : ℚ_[p]) * (p - -p) = 2 * (p : ℚ_[p]) ^ 2 by ring,
      sqClass_mul_sq (by norm_num) hp0, h2]
  have e4 : sqClass (-(p : ℚ_[p]) - p) = sqClass (p : ℚ_[p]) := by
    rw [show -(p : ℚ_[p]) - p = -1 * (2 * p) by ring, sqClass_mul (by norm_num) (by simpa using hp0),
      sqClass_mul (by norm_num) hp0, hm1, h2, one_mul, one_mul]
  have e5 : sqClass (-(p : ℚ_[p])) = sqClass (p : ℚ_[p]) := by rw [← e2, zero_sub]
  simp only [LocalImage.torsImage, Rat.cast_zero, Rat.cast_natCast, Rat.cast_neg, e1, e2, e3, e4,
    e5, sub_zero]

lemma dvd_two_p (_hp : p.Prime) {u : ℤ} (hu : u ∈ L4) {j : ℕ} (hj : j ≤ 1) :
    ∀ q : ℕ, q.Prime → (q : ℤ) ∣ u * (p : ℤ) ^ j → q ∣ 2 * p := by
  intro q _ hq
  have hu2 : u ∣ 2 := by
    simp only [L4, List.mem_cons, List.mem_nil_iff, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> norm_num
  have hpj : (p : ℤ) ^ j ∣ p := by interval_cases j <;> simp
  have : (q : ℤ) ∣ ((2 * p : ℕ) : ℤ) := hq.trans (by push_cast; exact mul_dvd_mul hu2 hpj)
  exact_mod_cast this

lemma P4_mem (i : Fin 4) : (P4 i).1 ∈ L4 ∧ (P4 i).2 ∈ L4 := by fin_cases i <;> decide

lemma P4_sign (i : Fin 4) : (decide (0 < (P4 i).1) == decide (0 < (P4 i).2)) = true := by
  fin_cases i <;> decide

lemma P4_two (i : Fin 4) : twoTest 1 (P4 i).1 (P4 i).2 = true := by fin_cases i <;> decide

lemma P4_injective : Function.Injective P4 := by decide

/-- Every candidate class lies in the Selmer group. -/
theorem A_subset (hp : p.Prime) (h8 : p % 8 = 1) :
    ((A p : Set (Additive (SqClass ℚ) × Additive (SqClass ℚ)))) ⊆
      Selmer.selmer2 (ECN_isRoots p) (CNLocal.ECN_ne₁₂ hp.squarefree)
        (CNLocal.ECN_ne₁₃ hp.squarefree) (CNLocal.ECN_ne₂₃ hp.squarefree) := by
  classical
  have := Fact.mk hp
  have hodd : Odd p := Nat.odd_iff.2 (by omega)
  intro d hd
  simp only [A, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hd
  obtain ⟨⟨i, ⟨ja, hja⟩, ⟨jb, hjb⟩⟩, rfl⟩ := hd
  simp only
  have hja' : ja ≤ 1 := by omega
  have hjb' : jb ≤ 1 := by omega
  obtain ⟨hu, hv⟩ := P4_mem i
  rw [SetLike.mem_coe, ECNSelmer.ECN_mem_selmer2_iff hp.squarefree hodd (dvd_two_p hp hu hja')
    (dvd_two_p hp hv hjb')]
  refine ⟨?_, ?_, ?_⟩
  · rw [real_iff (mul_ne_zero (L4_ne_zero hu) (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)))
      (mul_ne_zero (L4_ne_zero hv) (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)))]
    simp only [pos_iff hp]
    exact P4_sign i
  · intro q hq hqp _
    obtain rfl : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).1 hqp
    rw [torsImage_eq h8, clsP h8 hu hja', clsP h8 hv hjb']
    interval_cases ja <;> interval_cases jb <;> simp
  · have hpc : ((p : ℚ) : ℚ_[2]) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hpc1 : sqClass ((p : ℚ) : ℚ_[2]) = 1 := by
      have := sqClass_two_p h8; push_cast at this; exact this
    rw [cls2 hp h8 (L4_ne_zero hu) hja', cls2 hp h8 (L4_ne_zero hv) hjb', S2_eq hpc hpc1]
    have := (mem_S2_iff one_ne_zero (L4_ne_zero hu) (L4_ne_zero hv)).2 (P4_two i)
    simpa using this

lemma rep_inj (hp : p.Prime) (h8 : p % 8 = 1) {u u' : ℤ} (hu : u ∈ L4) (hu' : u' ∈ L4)
    {j j' : ℕ} (hj : j ≤ 1) (hj' : j' ≤ 1) (h : u * (p : ℤ) ^ j = u' * (p : ℤ) ^ j') :
    u = u' ∧ j = j' := by
  have hp3 : (3 : ℤ) ≤ p := by have := hp.two_le; omega
  simp only [L4, List.mem_cons, List.mem_nil_iff, or_false] at hu hu'
  interval_cases j <;> interval_cases j' <;>
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hu' with rfl | rfl | rfl | rfl <;>
    simp only [pow_zero, pow_one, mul_one, one_mul] at h ⊢ <;> (first | omega | simp)

lemma rep_sqfree (hp : p.Prime) (h8 : p % 8 = 1) {u : ℤ} (hu : u ∈ L4) {j : ℕ} (hj : j ≤ 1) :
    Squarefree (u * (p : ℤ) ^ j) := by
  rw [← Int.squarefree_natAbs, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  have h2p : Squarefree (2 * p) :=
    Nat.squarefree_mul_iff.2 ⟨Nat.coprime_two_left.2 (Nat.odd_iff.2 (by omega)),
      Nat.prime_two.squarefree, hp.squarefree⟩
  simp only [L4, List.mem_cons, List.mem_nil_iff, or_false] at hu
  interval_cases j <;> rcases hu with rfl | rfl | rfl | rfl <;>
    simp [Nat.prime_two.squarefree, hp.squarefree, h2p]

lemma card_A_eq (hp : p.Prime) (h8 : p % 8 = 1) : (A p).card = 16 := by
  classical
  unfold A
  rw [Finset.card_image_of_injective _ ?_]
  · simp
  rintro ⟨i, ⟨ja, hja⟩, ⟨jb, hjb⟩⟩ ⟨i', ⟨ja', hja'⟩, ⟨jb', hjb'⟩⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hu, hv⟩ := P4_mem i
  obtain ⟨hu', hv'⟩ := P4_mem i'
  have e1 := SqfreeInj.eq_of_sqClass_eq (rep_sqfree hp h8 hu (by omega))
    (rep_sqfree hp h8 hu' (by omega)) (Additive.ofMul.injective h.1)
  have e2 := SqfreeInj.eq_of_sqClass_eq (rep_sqfree hp h8 hv (by omega))
    (rep_sqfree hp h8 hv' (by omega)) (Additive.ofMul.injective h.2)
  obtain ⟨r1, r2⟩ := rep_inj hp h8 hu hu' (by omega) (by omega) e1
  obtain ⟨r3, r4⟩ := rep_inj hp h8 hv hv' (by omega) (by omega) e2
  have hi : i = i' := P4_injective (Prod.ext r1 r3)
  subst hi r2 r4
  rfl

/-- **`#Sel⁽²⁾(E_p) = 16` for every prime `p ≡ 1 (mod 8)`.** -/
theorem card_selmer2_eq (hp : p.Prime) (h8 : p % 8 = 1) :
    Nat.card (Selmer.selmer2 (ECN_isRoots p) (CNLocal.ECN_ne₁₂ hp.squarefree)
      (CNLocal.ECN_ne₁₃ hp.squarefree) (CNLocal.ECN_ne₂₃ hp.squarefree)) = 16 := by
  refine le_antisymm (card_selmer2_le hp h8) ?_
  have hfin := Selmer.selmer2_finite (ECN_isRoots p) (CNLocal.ECN_ne₁₂ hp.squarefree)
      (CNLocal.ECN_ne₁₃ hp.squarefree) (CNLocal.ECN_ne₂₃ hp.squarefree)
  calc 16 = (A p).card := (card_A_eq hp h8).symm
    _ = Nat.card (A p : Set (Additive (SqClass ℚ) × Additive (SqClass ℚ))) :=
        (Nat.card_coe_set_eq _ |>.trans (Set.ncard_coe_finset _)).symm
    _ ≤ _ := Nat.card_mono hfin (A_subset hp h8)

/-- **`2^(rank+2) · #Ш[2] = 16`**, with `#Ш[2]` the index of `δ(E_p(ℚ))` in `Sel⁽²⁾`. -/
theorem rank_sha_formula (hp : p.Prime) (h8 : p % 8 = 1) :
    2 ^ (Module.finrank ℤ (ECN p).toAffine.Point + 2) *
      ((descentHom (ECN p) 0 (p : ℚ) (-(p : ℚ)) (ECN_isRoots p) two_ne_zero
        (CNLocal.ECN_ne₁₂ hp.squarefree) (CNLocal.ECN_ne₁₃ hp.squarefree)
        (CNLocal.ECN_ne₂₃ hp.squarefree)).range.addSubgroupOf
        (Selmer.selmer2 (ECN_isRoots p) (CNLocal.ECN_ne₁₂ hp.squarefree)
          (CNLocal.ECN_ne₁₃ hp.squarefree) (CNLocal.ECN_ne₂₃ hp.squarefree))).index = 16 := by
  rw [Selmer.two_pow_rank_add_two_mul_index, card_selmer2_eq hp h8]

/-- **For primes `p ≡ 1 (mod 8)`: `rank E_p(ℚ) = 2 ↔ Ш(E_p/ℚ)[2] = 0`.** -/
theorem rank_eq_two_iff (hp : p.Prime) (h8 : p % 8 = 1) :
    Module.finrank ℤ (ECN p).toAffine.Point = 2 ↔
      ((descentHom (ECN p) 0 (p : ℚ) (-(p : ℚ)) (ECN_isRoots p) two_ne_zero
        (CNLocal.ECN_ne₁₂ hp.squarefree) (CNLocal.ECN_ne₁₃ hp.squarefree)
        (CNLocal.ECN_ne₂₃ hp.squarefree)).range.addSubgroupOf
        (Selmer.selmer2 (ECN_isRoots p) (CNLocal.ECN_ne₁₂ hp.squarefree)
          (CNLocal.ECN_ne₁₃ hp.squarefree) (CNLocal.ECN_ne₂₃ hp.squarefree))).index = 1 := by
  have h := rank_sha_formula hp h8
  constructor
  · intro hr; rw [hr] at h; omega
  · intro hi
    rw [hi, mul_one] at h
    have : Module.finrank ℤ (ECN p).toAffine.Point + 2 = 4 :=
      Nat.pow_right_injective (le_refl 2) (by simp only [h])
    omega

end BsdB.RankPrime1
