import BsdB.MonskySelmer

/-!
# `#Sel⁽²⁾(E_n) = 2^(dim ker S(n))` and the parity of `dim Sel⁽²⁾(E_n)` (`n` odd squarefree)

* `Φ` is injective (squarefree representatives, read off by `kap`), and every Selmer class is
  `Φ X` for some `X` (`RankBound.selmer2_subset` + factorisation of divisors of `2n`).
* Hence `Nat.card Sel⁽²⁾(E_n) = 2 ^ d` with `d = dim ker S(n)` (`card_selmer2_eq`), and
  `Even d ↔ n ≡ 1, 3 (mod 8)` (`even_dim_iff`) by `MonskyMatrix.even_finrank_rad_iff`.
-/

open BSDTrackA Matrix Module

namespace BsdB.MonskyCount

open SelTest LocalKappa MonskyMatrix MonskySelmer

variable {n : ℕ} (hn : Squarefree n) (hodd : Odd n)

include hn hodd in
lemma sqfree_two_mul : Squarefree (2 * n) :=
  Nat.squarefree_mul_iff.2 ⟨Nat.coprime_two_left.2 hodd, Nat.prime_two.squarefree, hn⟩

include hn hodd

lemma sqfree_int_two_mul : Squarefree ((2 * n : ℕ) : ℤ) :=
  Int.squarefree_natAbs.1 (by rw [Int.natAbs_natCast]; exact sqfree_two_mul hn hodd)

lemma prod_dvd_n (g : n.primeFactors → ZMod 2) :
    ∏ q : n.primeFactors, ((q : ℕ) : ℤ) ^ (g q).val ∣ (n : ℤ) := by
  rw [n_eq_prod hn]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun q _ => ?_
  have : (g q).val ≤ 1 := Nat.lt_succ_iff.1 (ZMod.val_lt (g q))
  calc ((q : ℕ) : ℤ) ^ (g q).val ∣ ((q : ℕ) : ℤ) ^ 1 := pow_dvd_pow _ this
    _ = _ := pow_one _

lemma sqfree_aX (X : Idx n.primeFactors → ZMod 2) : Squarefree (aX X) := by
  refine (sqfree_int_two_mul hn hodd).squarefree_of_dvd ?_
  unfold aX
  rw [(isUnit_neg_one.pow _).mul_left_dvd]
  push_cast
  exact (prod_dvd_n hn hodd _).mul_left 2

lemma sqfree_bX (X : Idx n.primeFactors → ZMod 2) : Squarefree (bX X) := by
  refine (sqfree_int_two_mul hn hodd).squarefree_of_dvd ?_
  unfold bX
  rw [(isUnit_neg_one.pow _).mul_left_dvd]
  push_cast
  refine mul_dvd_mul ?_ (prod_dvd_n hn hodd _)
  have : (tX X).val ≤ 1 := Nat.lt_succ_iff.1 (ZMod.val_lt (tX X))
  calc (2 : ℤ) ^ (tX X).val ∣ 2 ^ 1 := pow_dvd_pow _ this
    _ = 2 := pow_one _

omit hn in
/-- `X` is determined by `aX X` and `bX X`. -/
lemma eq_of_aX_bX {X X' : Idx n.primeFactors → ZMod 2} (ha : aX X = aX X') (hb : bX X = bX X') :
    X = X' := by
  have hv : ∀ q, vX X q = vX X' q := fun q => by
    have := congrArg (fun m => (kap (q : ℕ) m).1) ha
    simpa [kp_aX hodd q] using this
  have hu : ∀ q, uX X q = uX X' q := fun q => by
    have := congrArg (fun m => (kap (q : ℕ) m).1) hb
    simpa [kp_bX hodd q] using this
  have ht : tX X = tX X' := by
    have := congrArg (fun m => (kap2 m).1) hb
    simpa [k2_bX hodd] using this
  have hxs : xs X = xs X' := by
    have := congrArg (fun m => (kap2 m).2.1) ha
    simp only [k2_aX hodd, hv] at this
    exact add_right_cancel this
  have hw : wX X = wX X' := by
    unfold xs at hxs
    simp only [hu] at hxs
    exact add_right_cancel hxs
  funext i
  rcases i with (q | q) | k
  · exact hu q
  · exact hv q
  · fin_cases k
    · exact ht
    · exact hw

theorem Φ_injective : Function.Injective (Φ (n := n)) := by
  intro X X' h
  unfold Φ at h
  rw [Prod.mk.injEq, Additive.ofMul.injective.eq_iff, Additive.ofMul.injective.eq_iff] at h
  exact eq_of_aX_bX hodd (SqfreeInj.eq_of_sqClass_eq (sqfree_aX hn hodd X) (sqfree_aX hn hodd X') h.1)
    (SqfreeInj.eq_of_sqClass_eq (sqfree_bX hn hodd X) (sqfree_bX hn hodd X') h.2)

/-! ### Surjectivity -/

omit hn hodd in
lemma val_ite (c : Prop) [Decidable c] : ((if c then (1 : ZMod 2) else 0)).val = if c then 1 else 0 := by
  split_ifs <;> rfl

omit hodd in
/-- Factorisation of a divisor of `n`. -/
lemma rep_odd {m : ℕ} (hm : m ∣ n) :
    (m : ℤ) = ∏ q : n.primeFactors, ((q : ℕ) : ℤ) ^ ((if (q : ℕ) ∣ m then (1 : ZMod 2) else 0)).val := by
  have hn0 : n ≠ 0 := by rintro rfl; exact not_squarefree_zero hn
  have hm0 : m ≠ 0 := by rintro rfl; exact hn0 (Nat.eq_zero_of_zero_dvd hm)
  have hmsq : Squarefree m := hn.squarefree_of_dvd hm
  have hfilt : n.primeFactors.filter (· ∣ m) = m.primeFactors := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp, -, -⟩, hpm⟩; exact ⟨hp, hpm, hm0⟩
    · rintro ⟨hp, hpm, -⟩; exact ⟨⟨hp, hpm.trans hm, hn0⟩, hpm⟩
  have : (m : ℕ) = ∏ q : n.primeFactors, (q : ℕ) ^ ((if (q : ℕ) ∣ m then (1 : ZMod 2) else 0)).val := by
    simp only [val_ite]
    rw [Finset.prod_coe_sort n.primeFactors (fun q => q ^ (if q ∣ m then 1 else 0))]
    simp only [pow_ite, pow_one, pow_zero]
    rw [← Finset.prod_filter, hfilt, Nat.prod_primeFactors_of_squarefree hmsq]
  conv_lhs => rw [this]
  push_cast; rfl

/-- Factorisation of a divisor of `2n`. -/
lemma rep_even {m : ℕ} (hm : m ∣ 2 * n) :
    (m : ℤ) = 2 ^ ((if 2 ∣ m then (1 : ZMod 2) else 0)).val *
      ∏ q : n.primeFactors, ((q : ℕ) : ℤ) ^ ((if (q : ℕ) ∣ m then (1 : ZMod 2) else 0)).val := by
  by_cases h2 : 2 ∣ m
  · obtain ⟨m', rfl⟩ := h2
    have hm' : m' ∣ n := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).1 hm
    have hodd' : ¬ 2 ∣ m' := by
      intro h
      have h4 : 2 * 2 ∣ 2 * n := (mul_dvd_mul_left 2 h).trans hm
      have := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).1 h4
      obtain ⟨k, hk⟩ := hodd; omega
    have hq : ∀ q : n.primeFactors, ((q : ℕ) ∣ 2 * m' ↔ (q : ℕ) ∣ m') := fun q =>
      ⟨fun h => ((Nat.Coprime.dvd_mul_left (Nat.coprime_two_right.2
        (Nat.odd_iff.2 (by have := not_two_dvd hodd q; omega)))).1 h), fun h => h.mul_left 2⟩
    simp only [hq, dvd_mul_right, ite_true, ZMod.val_one, pow_one]
    rw [← rep_odd hn hm']; push_cast; rfl
  · have hm' : m ∣ n := (Nat.Coprime.dvd_mul_left (Nat.coprime_two_right.2
      (Nat.odd_iff.2 (by omega)))).1 hm
    simp only [h2, ite_false, ZMod.val_zero, pow_zero, one_mul]
    exact rep_odd hn hm'

omit hn hodd in
lemma sign_rep {a : ℤ} (ha : a ≠ 0) :
    a = (-1) ^ ((if a < 0 then (1 : ZMod 2) else 0)).val * (a.natAbs : ℤ) := by
  rw [val_ite]
  split_ifs with h
  · rw [pow_one, Int.ofNat_natAbs_of_nonpos h.le]; ring
  · rw [pow_zero, one_mul, Int.natAbs_of_nonneg (not_lt.1 h)]

/-- The vector attached to `(a, b)`. -/
def mkX (n : ℕ) (a b : ℤ) : Idx n.primeFactors → ZMod 2
  | .inl (.inl q) => if (q : ℕ) ∣ b.natAbs then 1 else 0
  | .inl (.inr q) => if (q : ℕ) ∣ a.natAbs then 1 else 0
  | .inr k => if k = 0 then (if 2 ∣ b.natAbs then 1 else 0) else
      (if a < 0 then 1 else 0) + ∑ q : n.primeFactors, eP q * (if (q : ℕ) ∣ b.natAbs then 1 else 0)

omit hn hodd in
lemma xs_mkX (a b : ℤ) : xs (mkX n a b) = if a < 0 then 1 else 0 := by
  unfold xs
  simp only [mkX, wX, uX]
  have h10 : ¬ (1 : Fin 2) = 0 := by decide
  simp only [h10, ite_false, add_assoc]
  generalize (∑ q : n.primeFactors, eP q * (if (q : ℕ) ∣ b.natAbs then (1 : ZMod 2) else 0)) = s
  rw [zmod2_add_self, add_zero]

lemma exists_X {a b : ℤ} (ha : a ∈ Dset n) (hb : b ∈ Dset n) (h2 : ¬ (2 : ℤ) ∣ a)
    (hs : (decide (0 < a) == decide (0 < b)) = true) : aX (mkX n a b) = a ∧ bX (mkX n a b) = b := by
  obtain ⟨m, hm, hma⟩ := RankBound.natAbs_dvd_of_mem_Dset ha
  obtain ⟨m', hm', hmb⟩ := RankBound.natAbs_dvd_of_mem_Dset hb
  have hmpos := Nat.pos_of_mem_divisors hm
  have hmpos' := Nat.pos_of_mem_divisors hm'
  have hma' : a.natAbs = m := by rcases hma with rfl | rfl <;> simp
  have hmb' : b.natAbs = m' := by rcases hmb with rfl | rfl <;> simp
  have ha0 : a ≠ 0 := by rcases hma with rfl | rfl <;> omega
  have hb0 : b ≠ 0 := by rcases hmb with rfl | rfl <;> omega
  have hdm := (Nat.mem_divisors.1 hm).1
  have hdm' := (Nat.mem_divisors.1 hm').1
  have hm2 : ¬ 2 ∣ m := by
    intro h; apply h2
    have h' : (2 : ℤ) ∣ (m : ℤ) := by exact_mod_cast h
    rcases hma with rfl | rfl
    · exact h'
    · exact (Int.dvd_neg).2 h'
  have hmn : m ∣ n := (Nat.Coprime.dvd_mul_left (Nat.coprime_two_right.2
    (Nat.odd_iff.2 (by omega)))).1 hdm
  have hsab : (a < 0 ↔ b < 0) := by
    simp only [beq_iff_eq, decide_eq_decide] at hs
    constructor
    · intro h; by_contra h'; exact (not_lt.2 h.le) (hs.2 (lt_of_le_of_ne (not_lt.1 h') (Ne.symm hb0)))
    · intro h; by_contra h'; exact (not_lt.2 h.le) (hs.1 (lt_of_le_of_ne (not_lt.1 h') (Ne.symm ha0)))
  constructor
  · unfold aX
    rw [xs_mkX]
    simp only [vX, mkX]
    rw [hma', ← rep_odd hn hmn, ← hma']
    exact (sign_rep ha0).symm
  · unfold bX
    rw [xs_mkX]
    simp only [uX, tX, mkX, ite_true]
    rw [hmb', ← rep_even hn hodd hdm', ← hmb']
    rw [show (if a < 0 then (1 : ZMod 2) else 0) = (if b < 0 then (1 : ZMod 2) else 0) by
      simp only [hsab]]
    exact (sign_rep hb0).symm

theorem surj {d : Additive (SqClass ℚ) × Additive (SqClass ℚ)} (hd : d ∈ SelN hn) :
    ∃ X : Idx n.primeFactors → ZMod 2, Φ X = d := by
  obtain ⟨a, ha, b, hb, h2, hs, rfl⟩ := RankBound.selmer2_subset hn hodd d hd
  obtain ⟨h1, h1'⟩ := exists_X hn hodd ha hb h2 hs
  exact ⟨mkX n a b, by unfold Φ; rw [h1, h1']⟩

/-! ### The count -/

/-- `ker S(n) ≃ Sel⁽²⁾(E_n)`. -/
noncomputable def radEquiv : AltRank.rad (bil (SM n)) ≃ SelN hn :=
  Equiv.ofBijective
    (fun X => ⟨Φ X.1, (mem_sel_iff hn hodd X.1).2
      ((mem_rad_iff (S_symm _ _ _ _ _) X.1).1 X.2)⟩)
    ⟨fun X Y h => Subtype.ext (Φ_injective hn hodd (congrArg Subtype.val h)),
      fun d => by
        obtain ⟨X, hX⟩ := surj hn hodd d.2
        refine ⟨⟨X, (mem_rad_iff (S_symm _ _ _ _ _) X).2 ((mem_sel_iff hn hodd X).1 (hX ▸ d.2))⟩, ?_⟩
        exact Subtype.ext hX⟩

/-- **`#Sel⁽²⁾(E_n) = 2^d`, `d = dim ker S(n)`.** -/
theorem card_selmer2_eq :
    Nat.card (SelN hn) = 2 ^ finrank (ZMod 2) (AltRank.rad (bil (SM n))) := by
  rw [← Nat.card_congr (radEquiv hn hodd), Module.natCard_eq_pow_finrank (K := ZMod 2),
    Nat.card_zmod]

lemma νφ_iff : φn n + νn n = 0 ↔ (n % 8 = 1 ∨ n % 8 = 3) := by
  have hn0 : (n : ℤ) ≠ 0 := by obtain ⟨k, hk⟩ := hodd; omega
  have h2 : ¬ (2 : ℤ) ∣ (n : ℤ) := by obtain ⟨k, hk⟩ := hodd; omega
  have := (k2_n hodd hn).symm.trans (kap2_unit h2)
  simp only [Prod.mk.injEq, true_and] at this
  rw [this.1, this.2]
  unfold c4 c8 g4 g8
  have h8 : (n : ℤ) % 8 = ((n % 8 : ℕ) : ℤ) := by push_cast; rfl
  rw [h8]
  have : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by obtain ⟨k, hk⟩ := hodd; omega
  rcases this with h | h | h | h <;> rw [h] <;> decide

/-- **Parity of `dim Sel⁽²⁾(E_n)`.** -/
theorem even_dim_iff :
    Even (finrank (ZMod 2) (AltRank.rad (bil (SM n)))) ↔ (n % 8 = 1 ∨ n % 8 = 3) := by
  unfold SM
  rw [even_finrank_rad_iff, νφ_iff hn hodd]

end BsdB.MonskyCount
