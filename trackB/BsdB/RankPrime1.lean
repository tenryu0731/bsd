import BsdB.SelTest

/-!
# Track B: for every prime `p ≡ 1 (mod 8)`, `y² = x³ - p²x` has rank `≤ 2`

Uses the exact description of `Sel⁽²⁾(E_n)` (`ECNSelmer.ECN_mem_selmer2_iff`): since `p` is a
square in `ℚ_2` (`p ≡ 1 mod 8`), the conditions at `∞` and `2` already cut `Sel⁽²⁾(E_p)` down to
the 16 classes `(ε p^i, ε 2^k p^j)`, `ε = ±1`, `i, j, k ∈ {0, 1}`. Hence `#Sel⁽²⁾ ≤ 16` and, by
`Selmer.two_pow_rank_add_two_le` (valid for every rank), `rank E_p(ℚ) ≤ 2`.

Together with `RankPrime` (`p ≡ 3`: rank `0`) and `RankPrime57` (`p ≡ 5, 7`: rank `≤ 1`), this
covers every odd prime. The bound `2` is attained (`Rank41`: `rank E₄₁ = 2`).
-/

open WeierstrassCurve BSDTrackA

namespace BsdB.RankPrime1

open SelTest

variable {p : ℕ}

def L4 : List ℤ := [1, 2, -1, -2]

lemma dset_decomp (hp : p.Prime) {a : ℤ} (ha : a ∈ Dset p) :
    ∃ a' ∈ L4, ∃ j : ℕ, j ≤ 1 ∧ a = a' * (p : ℤ) ^ j := by
  have key : ∀ m ∈ (2 * p).divisors, ∃ a' ∈ [(1 : ℤ), 2], ∃ j : ℕ, j ≤ 1 ∧
      (m : ℤ) = a' * (p : ℤ) ^ j := by
    intro m hm
    rw [Nat.mem_divisors] at hm
    obtain ⟨m1, m2, h1, h2, rfl⟩ := Nat.dvd_mul.1 hm.1
    rcases (Nat.dvd_prime Nat.prime_two).1 h1 with rfl | rfl <;>
      rcases (Nat.dvd_prime hp).1 h2 with rfl | rfl
    · exact ⟨1, by simp, 0, by norm_num, by simp⟩
    · exact ⟨1, by simp, 1, le_refl _, by simp⟩
    · exact ⟨2, by simp, 0, by norm_num, by simp⟩
    · exact ⟨2, by simp, 1, le_refl _, by push_cast; ring⟩
  unfold Dset at ha
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at ha
  rcases ha with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
  · obtain ⟨a', ha', j, hj, e⟩ := key m hm
    refine ⟨a', ?_, j, hj, e⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha'
    simp only [L4]; rcases ha' with rfl | rfl <;> simp
  · obtain ⟨a', ha', j, hj, e⟩ := key m hm
    refine ⟨-a', ?_, j, hj, by rw [e]; ring⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha'
    simp only [L4]; rcases ha' with rfl | rfl <;> simp

lemma L4_ne_zero {a' : ℤ} (h : a' ∈ L4) : a' ≠ 0 := by
  simp only [L4, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> norm_num

lemma sqClass_two_p (h8 : p % 8 = 1) : sqClass (((p : ℤ) : ℚ) : ℚ_[2]) = 1 :=
  (SqClassCompute.sqClass_two_adic_eq_one_iff (w := (p : ℤ)) (Int.odd_iff.2 (by omega))).2
    (by omega)

lemma cls2 (hp : p.Prime) (h8 : p % 8 = 1) {a' : ℤ} (ha' : a' ≠ 0) {j : ℕ} (hj : j ≤ 1) :
    sqClass ((((a' * (p : ℤ) ^ j : ℤ) : ℚ)) : ℚ_[2]) = sqClass (((a' : ℚ)) : ℚ_[2]) := by
  interval_cases j
  · simp
  · have hpz : (((p : ℤ) : ℚ) : ℚ_[2]) ≠ 0 := by exact_mod_cast hp.ne_zero
    have ha2 : ((a' : ℚ) : ℚ_[2]) ≠ 0 := by exact_mod_cast ha'
    have e := sqClass_mul ha2 hpz
    rw [sqClass_two_p h8, mul_one] at e
    rw [pow_one, ← e]
    push_cast; rfl

lemma S2_eq {c : ℚ_[2]} (hc0 : c ≠ 0) (hc : sqClass c = 1) : CNTwo.S2 c = CNTwo.S2 1 := by
  have h : ∀ k : ℚ_[2], k ≠ 0 → sqClass (k * c) = sqClass k := fun k hk => by
    rw [sqClass_mul hk hc0, hc, mul_one]
  have e1 : sqClass (-c) = sqClass (-1 : ℚ_[2]) := by
    rw [show -c = -1 * c by ring]; exact h _ (by norm_num)
  simp only [CNTwo.S2, e1, h (-10) (by norm_num), h (-2) (by norm_num), h (-5) (by norm_num), hc,
    mul_one, GoodPrime.sqClass_one']

lemma pos_iff (hp : p.Prime) (a' : ℤ) (j : ℕ) : (0 < a' * (p : ℤ) ^ j) ↔ 0 < a' :=
  mul_pos_iff_of_pos_right (pow_pos (by exact_mod_cast hp.pos) j)

def P4 : Fin 4 → ℤ × ℤ := ![(1, 1), (1, 2), (-1, -1), (-1, -2)]

lemma check : ∀ a' ∈ L4, ∀ b' ∈ L4,
    ((decide (0 < a') == decide (0 < b')) && twoTest 1 a' b') = true → ∃ i : Fin 4, P4 i = (a', b') := by
  decide

open Classical in
/-- The 16 candidate classes `(ε p^i, ε 2^k p^j)`. -/
noncomputable def A (p : ℕ) : Finset (Additive (SqClass ℚ) × Additive (SqClass ℚ)) :=
  (Finset.univ : Finset (Fin 4 × Fin 2 × Fin 2)).image fun t =>
    (Additive.ofMul (sqClass ((((P4 t.1).1 * (p : ℤ) ^ (t.2.1 : ℕ) : ℤ)) : ℚ)),
      Additive.ofMul (sqClass ((((P4 t.1).2 * (p : ℤ) ^ (t.2.2 : ℕ) : ℤ)) : ℚ)))

lemma card_A : (A p).card ≤ 16 := by
  classical
  unfold A
  exact (Finset.card_image_le).trans (by simp)

theorem selmer2_subset (hp : p.Prime) (h8 : p % 8 = 1)
    (d : Additive (SqClass ℚ) × Additive (SqClass ℚ))
    (hd : d ∈ Selmer.selmer2 (ECN_isRoots p) (CNLocal.ECN_ne₁₂ hp.squarefree)
      (CNLocal.ECN_ne₁₃ hp.squarefree) (CNLocal.ECN_ne₂₃ hp.squarefree)) : d ∈ A p := by
  have hodd : Odd p := Nat.odd_iff.2 (by omega)
  obtain ⟨a, ha, b, hb, rfl⟩ := selmer2_subset_image hp.squarefree hodd d hd
  have hsa := supp_of_mem_Dset ha
  have hsb := supp_of_mem_Dset hb
  obtain ⟨hR, -, h2⟩ := (ECNSelmer.ECN_mem_selmer2_iff hp.squarefree hodd hsa.2 hsb.2).1 hd
  obtain ⟨a', ha', ja, hja, rfl⟩ := dset_decomp hp ha
  obtain ⟨b', hb', jb, hjb, rfl⟩ := dset_decomp hp hb
  rw [real_iff hsa.1 hsb.1] at hR
  simp only [pos_iff hp] at hR
  have hpc : ((p : ℚ) : ℚ_[2]) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpc1 : sqClass ((p : ℚ) : ℚ_[2]) = 1 := by
    have := sqClass_two_p h8; push_cast at this; exact this
  rw [cls2 hp h8 (L4_ne_zero ha') hja, cls2 hp h8 (L4_ne_zero hb') hjb, S2_eq hpc hpc1] at h2
  have h2' : (sqClass ((a' : ℚ) : ℚ_[2]), sqClass ((b' : ℚ) : ℚ_[2])) ∈
      CNTwo.S2 (((1 : ℕ) : ℚ) : ℚ_[2]) := by simpa using h2
  rw [mem_S2_iff one_ne_zero (L4_ne_zero ha') (L4_ne_zero hb')] at h2'
  obtain ⟨i, hi⟩ := check a' ha' b' hb' (by rw [hR, h2']; simp)
  classical
  unfold A
  rw [Finset.mem_image]
  refine ⟨(i, ⟨ja, by omega⟩, ⟨jb, by omega⟩), Finset.mem_univ _, ?_⟩
  simp only [hi]

/-- `#Sel⁽²⁾(E_p) ≤ 16` for primes `p ≡ 1 (mod 8)`. -/
theorem card_selmer2_le (hp : p.Prime) (h8 : p % 8 = 1) :
    Nat.card (Selmer.selmer2 (ECN_isRoots p) (CNLocal.ECN_ne₁₂ hp.squarefree)
      (CNLocal.ECN_ne₁₃ hp.squarefree) (CNLocal.ECN_ne₂₃ hp.squarefree)) ≤ 16 := by
  calc _ ≤ Nat.card (A p : Set (Additive (SqClass ℚ) × Additive (SqClass ℚ))) :=
        Nat.card_mono (A p).finite_toSet (fun d hd => selmer2_subset hp h8 d hd)
    _ = (A p).card := Nat.card_coe_set_eq _ |>.trans (Set.ncard_coe_finset _)
    _ ≤ 16 := card_A

/-- **For every prime `p ≡ 1 (mod 8)`, `rank E_p(ℚ) ≤ 2`.** -/
theorem ECN_rank_le_two_of_prime_one_mod_eight (hp : p.Prime) (h8 : p % 8 = 1) :
    Module.finrank ℤ (ECN p).toAffine.Point ≤ 2 := by
  have h := (Selmer.two_pow_rank_add_two_le (ECN_isRoots p) (CNLocal.ECN_ne₁₂ hp.squarefree)
    (CNLocal.ECN_ne₁₃ hp.squarefree) (CNLocal.ECN_ne₂₃ hp.squarefree)).trans (card_selmer2_le hp h8)
  by_contra hc
  replace hc := not_le.1 hc
  have : 2 ^ 5 ≤ 2 ^ (Module.finrank ℤ (ECN p).toAffine.Point + 2) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

end BsdB.RankPrime1
