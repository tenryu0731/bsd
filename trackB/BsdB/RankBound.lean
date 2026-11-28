import BsdB.SelTest
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Squarefree

/-!
# Track B: `rank E_n(ℚ) ≤ 2 ω(n)` for every odd squarefree `n`

For `E_n : y² = x³ - n²x` with `n` odd and squarefree, every class of `Sel⁽²⁾(E_n)` is
`([a], [b])` with `a, b` signed divisors of `2n` (`SelTest.selmer2_subset_image`), where
* `a` and `b` have the same sign (condition at `∞`), and
* `a` is odd (condition at `2`: the first coordinates of the local image at `2` are units).

This leaves at most `2 · 2^ω(n) · 2^(ω(n)+1)` classes, so `2^(rank+2) ≤ 2^(2ω(n)+2)` by
`Selmer.two_pow_rank_add_two_le` (valid for every rank): `rank E_n(ℚ) ≤ 2 ω(n)`, with
`ω(n) = #n.primeFactors`. The bound is attained for `n = 41` (`Rank41`).
-/

open WeierstrassCurve BSDTrackA

namespace BsdB.RankBound

open SelTest

lemma splitP_two_odd {w : ℤ} (hw : ¬ (2 : ℤ) ∣ w) : ∀ fuel, (splitP 2 fuel w).1 = 0
  | 0 => rfl
  | f + 1 => by simp [splitP, hw]

lemma split_two_mul {w : ℤ} (hw : ¬ (2 : ℤ) ∣ w) : (split 2 (2 * w)).1 = 1 := by
  have hw0 : w ≠ 0 := by rintro rfl; exact hw (dvd_zero _)
  have h0 : (2 * w).natAbs ≠ 0 := by simp [hw0]
  obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero h0
  unfold split
  rw [hf]
  simp [splitP, hw0, splitP_two_odd hw]

lemma sqTest2_two_mul {w : ℤ} (hw : ¬ (2 : ℤ) ∣ w) : sqTest2 (2 * w) = false := by
  unfold sqTest2; rw [split_two_mul hw]; simp

lemma not_two_dvd_iff {x : ℤ} : ¬ (2 : ℤ) ∣ x ↔ Odd x := by
  rw [← even_iff_two_dvd, Int.not_even_iff_odd]

variable {n : ℕ}

lemma twoTest_even (hodd : Odd n) {a₀ b : ℤ} (ha : ¬ (2 : ℤ) ∣ a₀) :
    twoTest n (2 * a₀) b = false := by
  have hn : Odd (n : ℤ) := by exact_mod_cast hodd
  unfold twoTest
  rw [List.any_eq_false]
  intro t ht h
  have ht1 : Odd t.1 := by
    simp only [s2list, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hn]
  have hodd' : ¬ (2 : ℤ) ∣ a₀ * t.1 := not_two_dvd_iff.2 ((not_two_dvd_iff.1 ha).mul ht1)
  rw [Bool.and_eq_true, show 2 * a₀ * t.1 = 2 * (a₀ * t.1) by ring, sqTest2_two_mul hodd'] at h
  exact Bool.false_ne_true h.1

lemma natAbs_dvd_of_mem_Dset {d : ℤ} (hd : d ∈ Dset n) : ∃ m ∈ (2 * n).divisors,
    d = m ∨ d = -(m : ℤ) := by
  unfold Dset at hd
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hd
  rcases hd with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
  · exact ⟨m, hm, Or.inl rfl⟩
  · exact ⟨m, hm, Or.inr rfl⟩

/-- The conditions at `∞` and `2`. -/
theorem selmer2_subset (hn : Squarefree n) (hodd : Odd n)
    (d : Additive (SqClass ℚ) × Additive (SqClass ℚ))
    (hd : d ∈ Selmer.selmer2 (ECN_isRoots n) (CNLocal.ECN_ne₁₂ hn) (CNLocal.ECN_ne₁₃ hn)
      (CNLocal.ECN_ne₂₃ hn)) :
    ∃ a ∈ Dset n, ∃ b ∈ Dset n, ¬ (2 : ℤ) ∣ a ∧ (decide (0 < a) == decide (0 < b)) = true ∧
      d = (Additive.ofMul (sqClass (a : ℚ)), Additive.ofMul (sqClass (b : ℚ))) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := selmer2_subset_image hn hodd d hd
  have hsa := supp_of_mem_Dset ha
  have hsb := supp_of_mem_Dset hb
  rw [mem_selmer2_iff_selTest hn hodd hsa.1 hsb.1 hsa.2 hsb.2] at hd
  unfold selTest at hd
  simp only [Bool.and_eq_true] at hd
  obtain ⟨⟨hR, -⟩, h2⟩ := hd
  refine ⟨a, ha, b, hb, ?_, hR, rfl⟩
  rintro ⟨a₀, rfl⟩
  have ha₀ : ¬ (2 : ℤ) ∣ a₀ := by
    rintro ⟨c, rfl⟩
    obtain ⟨m, hm, hmd⟩ := natAbs_dvd_of_mem_Dset ha
    have h4 : (4 : ℤ) ∣ (m : ℤ) := by
      rcases hmd with h | h
      · exact ⟨c, by rw [← h]; ring⟩
      · exact ⟨-c, by linear_combination h⟩
    have h4' : 4 ∣ m := by exact_mod_cast h4
    have := (Nat.mem_divisors.1 hm).1
    have h42 : 4 ∣ 2 * n := h4'.trans this
    obtain ⟨k, hk⟩ := hodd
    omega
  rw [twoTest_even hodd ha₀] at h2
  exact Bool.false_ne_true h2

open Classical in
/-- The candidate pairs: `(±d₁, ±d₂)` with `d₁ ∣ n`, `d₂ ∣ 2n` and a common sign. -/
noncomputable def B (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.univ : Finset Bool) ×ˢ (n.divisors ×ˢ (2 * n).divisors)).image fun t =>
    if t.1 then ((t.2.1 : ℤ), (t.2.2 : ℤ)) else (-(t.2.1 : ℤ), -(t.2.2 : ℤ))

lemma card_divisors_sqfree (hn : Squarefree n) : n.divisors.card = 2 ^ n.primeFactors.card := by
  have hn0 : n ≠ 0 := by rintro rfl; exact not_squarefree_zero hn
  rw [Nat.card_divisors hn0, Finset.prod_congr rfl (g := fun _ => 2), Finset.prod_const]
  intro p hp
  rw [Nat.factorization_eq_one_of_squarefree hn (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)]

lemma card_B (hn : Squarefree n) (hodd : Odd n) :
    (B n).card ≤ 2 ^ (2 * n.primeFactors.card + 2) := by
  classical
  unfold B
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_bool,
    Nat.Coprime.card_divisors_mul (Nat.coprime_two_left.2 hodd), Nat.prime_two.divisors,
    card_divisors_sqfree hn]
  simp only [Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  rw [show 2 * n.primeFactors.card + 2 = 1 + n.primeFactors.card + (1 + n.primeFactors.card) by ring,
    pow_add, pow_add]
  ring_nf
  exact le_refl _

lemma mem_B (hodd : Odd n) {a b : ℤ} (ha : a ∈ Dset n) (hb : b ∈ Dset n) (h2 : ¬ (2 : ℤ) ∣ a)
    (hs : (decide (0 < a) == decide (0 < b)) = true) : (a, b) ∈ B n := by
  classical
  obtain ⟨m, hm, hma⟩ := natAbs_dvd_of_mem_Dset ha
  obtain ⟨m', hm', hmb⟩ := natAbs_dvd_of_mem_Dset hb
  have hm2 := Nat.mem_divisors.1 hm
  have hm2' := Nat.mem_divisors.1 hm'
  have hmpos : 0 < m := Nat.pos_of_mem_divisors hm
  have hmpos' : 0 < m' := Nat.pos_of_mem_divisors hm'
  have hmodd : ¬ 2 ∣ m := by
    intro h; apply h2
    rcases hma with rfl | rfl
    · exact_mod_cast h
    · exact (Int.dvd_neg).2 (by exact_mod_cast h)
  have hmn : m ∈ n.divisors := by
    refine Nat.mem_divisors.2 ⟨?_, by rintro rfl; exact absurd hodd (by decide)⟩
    have hc : m.Coprime 2 := Nat.coprime_two_right.2 (Nat.odd_iff.2 (by omega))
    exact hc.dvd_of_dvd_mul_left hm2.1
  unfold B
  rw [Finset.mem_image]
  have hmz : (0 : ℤ) < m := by exact_mod_cast hmpos
  have hmz' : (0 : ℤ) < m' := by exact_mod_cast hmpos'
  rcases hma with rfl | rfl <;> rcases hmb with rfl | rfl
  · exact ⟨(true, m, m'), by simp [hmn, hm'], rfl⟩
  · exfalso; simp at hs; have := hs.1 hmpos; omega
  · exfalso; simp at hs; have := hs.2 hmpos'; omega
  · exact ⟨(false, m, m'), by simp [hmn, hm'], rfl⟩

/-- `#Sel⁽²⁾(E_n) ≤ 2^(2ω(n)+2)`. -/
theorem card_selmer2_le (hn : Squarefree n) (hodd : Odd n) :
    Nat.card (Selmer.selmer2 (ECN_isRoots n) (CNLocal.ECN_ne₁₂ hn) (CNLocal.ECN_ne₁₃ hn)
      (CNLocal.ECN_ne₂₃ hn)) ≤ 2 ^ (2 * n.primeFactors.card + 2) := by
  set f : ℤ × ℤ → Additive (SqClass ℚ) × Additive (SqClass ℚ) :=
    fun ab => (Additive.ofMul (sqClass (ab.1 : ℚ)), Additive.ofMul (sqClass (ab.2 : ℚ)))
  have hsub : ((Selmer.selmer2 (ECN_isRoots n) (CNLocal.ECN_ne₁₂ hn) (CNLocal.ECN_ne₁₃ hn)
      (CNLocal.ECN_ne₂₃ hn) : Set _)) ⊆ (f '' (B n : Set (ℤ × ℤ))) := by
    intro d hd
    obtain ⟨a, ha, b, hb, h2, hs, rfl⟩ := selmer2_subset hn hodd d hd
    exact ⟨(a, b), mem_B hodd ha hb h2 hs, rfl⟩
  have hfin : (f '' (B n : Set (ℤ × ℤ))).Finite := (B n).finite_toSet.image f
  calc Nat.card _ ≤ Nat.card (f '' (B n : Set (ℤ × ℤ))) := Nat.card_mono hfin hsub
    _ ≤ Nat.card (B n : Set (ℤ × ℤ)) := Nat.card_image_le (B n).finite_toSet
    _ = (B n).card := Nat.card_coe_set_eq _ |>.trans (Set.ncard_coe_finset _)
    _ ≤ _ := card_B hn hodd

/-- **`rank E_n(ℚ) ≤ 2 ω(n)` for every odd squarefree `n`.** -/
theorem ECN_rank_le (hn : Squarefree n) (hodd : Odd n) :
    Module.finrank ℤ (ECN n).toAffine.Point ≤ 2 * n.primeFactors.card := by
  have h := (Selmer.two_pow_rank_add_two_le (ECN_isRoots n) (CNLocal.ECN_ne₁₂ hn)
    (CNLocal.ECN_ne₁₃ hn) (CNLocal.ECN_ne₂₃ hn)).trans (card_selmer2_le hn hodd)
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h
  omega

end BsdB.RankBound
