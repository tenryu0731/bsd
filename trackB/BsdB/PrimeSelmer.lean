import BsdB.RankPrime1Exact
import BsdB.OrderParity
import Mathlib.GroupTheory.PGroup

/-!
# Track B: 2-Selmer parity for `y² = x³ - p²x`, every odd prime `p`

`#Sel⁽²⁾(E_p) = 2^(s+2)` with `s = 0, 1, 1, 2` for `p ≡ 3, 5, 7, 1 (mod 8)`, and the parity of
`s` equals the parity of the order of vanishing of `L(E_p, s)` at `s = 1`
(`ECN_prime_selmer_parity`). With the exact descent formula this reads
`rank E_p(ℚ) + dim Ш(E_p)[2] ≡ ord_{s=1} L(E_p, s) (mod 2)`.

* upper bounds: the conditions at `∞` and `2` (reduced to `p mod 8` and decided);
* lower bounds: the 2-torsion, one explicit extra class for `p ≡ 5, 7`, and `#Sel` a power of 2;
* parity of `ord L`: the functional equation (`OrderParity`).
-/

open WeierstrassCurve BSDTrackA

namespace BsdB.PrimeSelmer

open SelTest RankPrime1

variable {p : ℕ}

/-! ### Upper bound from `∞` and `2` -/

lemma sqClass_two_p_eq (hp : p.Prime) (hp2 : p ≠ 2) :
    sqClass (((p : ℤ) : ℚ) : ℚ_[2]) = sqClass ((((p % 8 : ℕ) : ℤ) : ℚ) : ℚ_[2]) := by
  have hr0 : ((p % 8 : ℕ) : ℤ) ≠ 0 := by have := hp.eq_one_or_self_of_dvd 2; omega
  rw [sqClass_int_eq_iff (by exact_mod_cast hp.ne_zero) hr0]
  have hodd : p % 2 = 1 := by have := hp.eq_one_or_self_of_dvd 2; omega
  have hr : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  apply (SqClassCompute.sqClass_two_adic_eq_one_iff (Int.odd_iff.2 ?_)).2 ?_
  · rcases hr with h | h | h | h <;> rw [h] <;> push_cast <;> omega
  · rcases hr with h | h | h | h <;> rw [h] <;> push_cast <;> omega

lemma S2_congr {c c' : ℚ_[2]} (hc : c ≠ 0) (hc' : c' ≠ 0) (h : sqClass c = sqClass c') :
    CNTwo.S2 c = CNTwo.S2 c' := by
  have m : ∀ (k d : ℚ_[2]), k ≠ 0 → d ≠ 0 → sqClass (k * d) = sqClass k * sqClass d :=
    fun k d hk hd => sqClass_mul hk hd
  have e : ∀ d : ℚ_[2], -d = -1 * d := fun d => by ring
  simp only [CNTwo.S2, e c, e c', m (-1) c (by norm_num) hc, m (-1) c' (by norm_num) hc',
    m (-10) c (by norm_num) hc, m (-10) c' (by norm_num) hc', m (-2) c (by norm_num) hc,
    m (-2) c' (by norm_num) hc', m (-5) c (by norm_num) hc, m (-5) c' (by norm_num) hc', h]

lemma cls2r (hp : p.Prime) (hp2 : p ≠ 2) {u : ℤ} (hu : u ≠ 0) {j : ℕ} (hj : j ≤ 1) :
    sqClass ((((u * (p : ℤ) ^ j : ℤ) : ℚ)) : ℚ_[2]) =
      sqClass ((((u * ((p % 8 : ℕ) : ℤ) ^ j : ℤ) : ℚ)) : ℚ_[2]) := by
  interval_cases j
  · simp
  · have hu2 : ((u : ℚ) : ℚ_[2]) ≠ 0 := by exact_mod_cast hu
    have hp0 : (((p : ℤ) : ℚ) : ℚ_[2]) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hr0 : ((((p % 8 : ℕ) : ℤ) : ℚ) : ℚ_[2]) ≠ 0 := by
      have := hp.eq_one_or_self_of_dvd 2; exact_mod_cast (show p % 8 ≠ 0 by omega)
    have e1 := sqClass_mul hu2 hp0
    have e2 := sqClass_mul hu2 hr0
    rw [sqClass_two_p_eq hp hp2] at e1
    rw [pow_one, pow_one]
    push_cast at e1 e2 ⊢
    rw [e1, e2]

def u4 : Fin 4 → ℤ := ![1, 2, -1, -2]

lemma u4_mem (i : Fin 4) : u4 i ∈ L4 := by fin_cases i <;> decide

lemma exists_u4 {u : ℤ} (hu : u ∈ L4) : ∃ i, u4 i = u := by
  simp only [L4, List.mem_cons, List.mem_nil_iff, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

/-- Candidates allowed by `∞` and `2`, for `p ≡ r (mod 8)`. -/
def good (r : ℕ) : Finset (Fin 4 × Fin 2 × Fin 4 × Fin 2) :=
  Finset.univ.filter fun t => ((decide (0 < u4 t.1) == decide (0 < u4 t.2.2.1)) &&
    twoTest r (u4 t.1 * (r : ℤ) ^ (t.2.1 : ℕ)) (u4 t.2.2.1 * (r : ℤ) ^ (t.2.2.2 : ℕ))) = true

lemma card_good3 : (good 3).card = 4 := by decide
lemma card_good5 : (good 5).card = 8 := by decide
lemma card_good7 : (good 7).card = 8 := by decide

open Classical in
noncomputable def rep (p : ℕ) (t : Fin 4 × Fin 2 × Fin 4 × Fin 2) :
    Additive (SqClass ℚ) × Additive (SqClass ℚ) :=
  (Additive.ofMul (sqClass (((u4 t.1 * (p : ℤ) ^ (t.2.1 : ℕ) : ℤ)) : ℚ)),
    Additive.ofMul (sqClass (((u4 t.2.2.1 * (p : ℤ) ^ (t.2.2.2 : ℕ) : ℤ)) : ℚ)))

noncomputable abbrev Sel (hp : p.Prime) := Selmer.selmer2 (ECN_isRoots p) (CNLocal.ECN_ne₁₂ hp.squarefree)
  (CNLocal.ECN_ne₁₃ hp.squarefree) (CNLocal.ECN_ne₂₃ hp.squarefree)

theorem selmer2_subset_good (hp : p.Prime) (hp2 : p ≠ 2)
    (d : Additive (SqClass ℚ) × Additive (SqClass ℚ)) (hd : d ∈ Sel hp) :
    ∃ t ∈ good (p % 8), d = rep p t := by
  have hodd : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨a, ha, b, hb, rfl⟩ := selmer2_subset_image hp.squarefree hodd d hd
  have hsa := supp_of_mem_Dset ha
  have hsb := supp_of_mem_Dset hb
  obtain ⟨hR, -, h2⟩ := (ECNSelmer.ECN_mem_selmer2_iff hp.squarefree hodd hsa.2 hsb.2).1 hd
  obtain ⟨a', ha', ja, hja, rfl⟩ := dset_decomp hp ha
  obtain ⟨b', hb', jb, hjb, rfl⟩ := dset_decomp hp hb
  obtain ⟨i, rfl⟩ := exists_u4 ha'
  obtain ⟨i', rfl⟩ := exists_u4 hb'
  rw [real_iff hsa.1 hsb.1] at hR
  simp only [pos_iff hp] at hR
  have hp0 : ((p : ℚ) : ℚ_[2]) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hr8 : p % 8 ≠ 0 := by have := hp.eq_one_or_self_of_dvd 2; omega
  have hr0 : (((p % 8 : ℕ) : ℚ) : ℚ_[2]) ≠ 0 := by exact_mod_cast hr8
  have hpr : sqClass ((p : ℚ) : ℚ_[2]) = sqClass (((p % 8 : ℕ) : ℚ) : ℚ_[2]) := by
    have := sqClass_two_p_eq hp hp2; push_cast at this ⊢; exact this
  rw [cls2r hp hp2 (L4_ne_zero ha') hja, cls2r hp hp2 (L4_ne_zero hb') hjb,
    S2_congr hp0 hr0 hpr] at h2
  have hr8z : ((p % 8 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hr8
  have h2' := (mem_S2_iff hr8 (mul_ne_zero (L4_ne_zero ha') (pow_ne_zero ja hr8z))
    (mul_ne_zero (L4_ne_zero hb') (pow_ne_zero jb hr8z))).1 (by
      have h0 := h2; push_cast at h0 ⊢; exact h0)
  refine ⟨(i, ⟨ja, by omega⟩, i', ⟨jb, by omega⟩), ?_, rfl⟩
  simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true]
  exact ⟨hR, by simpa using h2'⟩

theorem card_selmer2_le_good (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card (Sel hp) ≤ (good (p % 8)).card := by
  classical
  have hsub : ((Sel hp : Set (Additive (SqClass ℚ) × Additive (SqClass ℚ)))) ⊆
      (((good (p % 8)).image (rep p) : Finset _) : Set (Additive (SqClass ℚ) × Additive (SqClass ℚ))) := by
    intro d hd
    obtain ⟨t, ht, rfl⟩ := selmer2_subset_good hp hp2 d hd
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ ht)
  calc Nat.card (Sel hp) ≤ Nat.card ((((good (p % 8)).image (rep p) : Finset _) :
        Set (Additive (SqClass ℚ) × Additive (SqClass ℚ)))) :=
        Nat.card_mono (Finset.finite_toSet _) hsub
    _ = ((good (p % 8)).image (rep p)).card :=
        Nat.card_coe_set_eq _ |>.trans (Set.ncard_coe_finset _)
    _ ≤ _ := Finset.card_image_le

/-! ### `#Sel` is a power of `2` -/

theorem card_selmer2_pow_two (hp : p.Prime) : ∃ m : ℕ, Nat.card (Sel hp) = 2 ^ m := by
  have hfin := (Selmer.selmer2_finite (ECN_isRoots p) (CNLocal.ECN_ne₁₂ hp.squarefree)
    (CNLocal.ECN_ne₁₃ hp.squarefree) (CNLocal.ECN_ne₂₃ hp.squarefree)).to_subtype
  have : Finite (Multiplicative (Sel hp)) := hfin
  have hP : IsPGroup 2 (Multiplicative (Sel hp)) := by
    intro g
    refine ⟨1, ?_⟩
    apply Multiplicative.toAdd.injective
    rw [pow_one, toAdd_pow, toAdd_one]
    ext
    · show Additive.toMul _ = Additive.toMul 0
      simp only [two_nsmul, AddSubgroup.coe_add, Prod.fst_add, toMul_add, SqClass.mul_self]; rfl
    · show Additive.toMul _ = Additive.toMul 0
      simp only [two_nsmul, AddSubgroup.coe_add, Prod.snd_add, toMul_add, SqClass.mul_self]; rfl
  have := Fact.mk Nat.prime_two
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.1 hP
  exact ⟨m, by rw [← hm]; rfl⟩

/-! ### Lower bounds -/

noncomputable abbrev descP (hp : p.Prime) :=
  descentHom (ECN p) 0 (p : ℚ) (-(p : ℚ)) (ECN_isRoots p) two_ne_zero
    (CNLocal.ECN_ne₁₂ hp.squarefree) (CNLocal.ECN_ne₁₃ hp.squarefree)
    (CNLocal.ECN_ne₂₃ hp.squarefree)

lemma nsP (hp : p.Prime) {x y : ℚ} (h : y ^ 2 = x * (x - p) * (x + p)) :
    (ECN p).toAffine.Nonsingular x y :=
  ((ECN p).toAffine.equation_iff_nonsingular_of_Δ_ne_zero
    ((ECN_isRoots p).Δ_ne_zero two_ne_zero (CNLocal.ECN_ne₁₂ hp.squarefree)
      (CNLocal.ECN_ne₁₃ hp.squarefree) (CNLocal.ECN_ne₂₃ hp.squarefree))).1
    ((ECN_equation_iff p x y).2 h)

/-- Shorthand for the pair of classes of two integers. -/
noncomputable def cl (ab : ℤ × ℤ) : Additive (SqClass ℚ) × Additive (SqClass ℚ) :=
  (Additive.ofMul (sqClass (ab.1 : ℚ)), Additive.ofMul (sqClass (ab.2 : ℚ)))

lemma mem_range_T1 (hp : p.Prime) : cl (-1, -(p : ℤ)) ∈ (descP hp).range := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨.some 0 0 (nsP hp (by ring)), ?_⟩
  show (Additive.ofMul (delta 0 (p : ℚ) (-(p : ℚ)) 0),
    Additive.ofMul (delta (p : ℚ) 0 (-(p : ℚ)) 0)) = _
  rw [delta_self, delta_of_ne (Ne.symm hp0), show ((0 : ℚ) - p) * (0 - -p) = -1 * (p : ℚ) ^ 2 by ring,
    sqClass_mul_sq (by norm_num) hp0]
  simp [cl]

lemma mem_range_T2 (hp : p.Prime) : cl ((p : ℤ), 2) ∈ (descP hp).range := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨.some p 0 (nsP hp (by ring)), ?_⟩
  show (Additive.ofMul (delta 0 (p : ℚ) (-(p : ℚ)) p),
    Additive.ofMul (delta (p : ℚ) 0 (-(p : ℚ)) p)) = _
  rw [delta_of_ne hp0, delta_self, show ((p : ℚ) - 0) * (p - -p) = 2 * (p : ℚ) ^ 2 by ring,
    sqClass_mul_sq (by norm_num) hp0]
  simp [cl]

lemma mem_range_T3 (hp : p.Prime) : cl (-(p : ℤ), -2 * p) ∈ (descP hp).range := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨.some (-p) 0 (nsP hp (by ring)), ?_⟩
  show (Additive.ofMul (delta 0 (p : ℚ) (-(p : ℚ)) (-p)),
    Additive.ofMul (delta (p : ℚ) 0 (-(p : ℚ)) (-p))) = _
  rw [delta_of_ne (by simpa using hp0), delta_of_ne (by intro h; apply hp0; linarith)]
  simp only [cl]; push_cast; ring_nf

lemma mem_range_O (hp : p.Prime) : cl (1, 1) ∈ (descP hp).range :=
  ⟨0, by rw [map_zero]; simp only [cl, Int.cast_one]
         rw [show sqClass (1 : ℚ) = 1 by simpa using sqClass_sq (1 : ℚ)]; rfl⟩

lemma range_le (hp : p.Prime) : (descP hp).range ≤ Sel hp :=
  Selmer.range_le_selmer2 _ _ _ _

lemma sqfree_int {m : ℤ} (h : Squarefree m.natAbs) : Squarefree m := Int.squarefree_natAbs.1 h

/-- The extra class: `(1, p)` for `p ≡ 5` and `(1, 2)` for `p ≡ 7 (mod 8)`. -/
theorem extra_mem (hp : p.Prime) (h8 : p % 8 = 5 ∨ p % 8 = 7) :
    cl (1, if p % 8 = 5 then (p : ℤ) else 2) ∈ Sel hp := by
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by omega
  have hodd : Odd p := hp.odd_of_ne_two hp2
  set b : ℤ := if p % 8 = 5 then (p : ℤ) else 2 with hbdef
  have hb0 : b ≠ 0 := by rw [hbdef]; split_ifs <;> simp [hp.ne_zero]
  have hsa : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ 1 → q ∣ 2 * p := fun q hq h =>
    absurd (Int.eq_one_of_dvd_one (by positivity) h) (by have := hq.two_le; omega)
  have hsb : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ b → q ∣ 2 * p := by
    intro q _ h
    have : b ∣ ((2 * p : ℕ) : ℤ) := by rw [hbdef]; split_ifs <;> push_cast <;> simp
    exact_mod_cast h.trans this
  show (Additive.ofMul (sqClass ((1 : ℤ) : ℚ)), Additive.ofMul (sqClass (b : ℚ))) ∈ Sel hp
  rw [ECNSelmer.ECN_mem_selmer2_iff hp.squarefree hodd hsa hsb]
  refine ⟨?_, ?_, ?_⟩
  · rw [real_iff one_ne_zero hb0, hbdef]; split_ifs <;> simp [hp.pos]
  · intro q hq hqp _
    obtain rfl : p = q := ((Nat.prime_dvd_prime_iff_eq hq hp).1 hqp).symm
    have hpq : ((p : ℚ) : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.ne_zero
    simp only [LocalImage.torsImage, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    rcases h8 with h5 | h7
    · -- `(1, [p]) = ([-p²], [-p])` since `-1` is a square mod `p`
      right; left
      have hm1 : sqClass (-1 : ℚ_[p]) = 1 := by
        have h := (SqClassCompute.sqClass_padic_unit_eq_one_iff (p := p) hp2
          (not_dvd_neg_one hp)).2 (by push_cast; exact ZMod.exists_sq_eq_neg_one_iff.2 (by omega))
        simpa using h
      rw [hbdef, if_pos h5]
      push_cast
      refine ⟨?_, ?_⟩
      · rw [show ((0 : ℚ_[p]) - p) * (0 - -p) = -1 * (p : ℚ_[p]) ^ 2 by ring,
          sqClass_mul_sq (by norm_num) (by simpa using hpq), hm1]
        exact sqClass_one_int (F := ℚ_[p]) |>.trans rfl
      · rw [show (0 : ℚ_[p]) - p = -1 * p by ring, sqClass_mul (by norm_num) (by simpa using hpq),
          hm1, one_mul]
    · -- `(1, [2]) = (1, 1)` since `2` is a square mod `p`
      left
      have h2 : sqClass (2 : ℚ_[p]) = 1 := by
        have h := (SqClassCompute.sqClass_padic_unit_eq_one_iff (p := p) (w := 2) hp2
          (fun h => by have h' : p ∣ 2 := by exact_mod_cast h
                       have := Nat.le_of_dvd (by norm_num) h'; omega)).2
          (by push_cast; exact (ZMod.exists_sq_eq_two_iff hp2).2 (Or.inr h7))
        simpa using h
      rw [hbdef, if_neg (by omega)]
      push_cast
      refine ⟨sqClass_one_int (F := ℚ_[p]) |>.trans rfl, ?_⟩
      rw [h2]
  · have hp0 : ((p : ℚ) : ℚ_[2]) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hr8 : p % 8 ≠ 0 := by omega
    have hr0 : (((p % 8 : ℕ) : ℚ) : ℚ_[2]) ≠ 0 := by exact_mod_cast hr8
    have hpr : sqClass ((p : ℚ) : ℚ_[2]) = sqClass (((p % 8 : ℕ) : ℚ) : ℚ_[2]) := by
      have := sqClass_two_p_eq hp hp2; push_cast at this ⊢; exact this
    rw [S2_congr hp0 hr0 hpr]
    rcases h8 with h5 | h7
    · have hb : sqClass ((b : ℚ) : ℚ_[2]) = sqClass ((((5 : ℤ) : ℚ)) : ℚ_[2]) := by
        rw [hbdef, if_pos h5]
        have := sqClass_two_p_eq hp hp2; rw [h5] at this; simpa using this
      rw [hb, h5]
      have := (mem_S2_iff (n := 5) (by norm_num) (a := 1) (b := 5) one_ne_zero (by norm_num)).2
        (by decide)
      simpa using this
    · rw [hbdef, if_neg (by omega), h7]
      have := (mem_S2_iff (n := 7) (by norm_num) (a := 1) (b := 2) one_ne_zero (by norm_num)).2
        (by decide)
      simpa using this

lemma cl_inj {a b c d : ℤ} (ha : Squarefree a) (hb : Squarefree b) (hc : Squarefree c)
    (hd : Squarefree d) (h : cl (a, b) = cl (c, d)) : a = c ∧ b = d := by
  simp only [cl, Prod.mk.injEq] at h
  exact ⟨SqfreeInj.eq_of_sqClass_eq ha hc (Additive.ofMul.injective h.1),
    SqfreeInj.eq_of_sqClass_eq hb hd (Additive.ofMul.injective h.2)⟩

/-- `#Sel⁽²⁾(E_p) ≥ 8` for `p ≡ 5, 7 (mod 8)`. -/
theorem eight_le_card (hp : p.Prime) (h8 : p % 8 = 5 ∨ p % 8 = 7) : 8 ≤ Nat.card (Sel hp) := by
  have hp3 : 3 ≤ p := by omega
  have hfin := (Selmer.selmer2_finite (ECN_isRoots p) (CNLocal.ECN_ne₁₂ hp.squarefree)
    (CNLocal.ECN_ne₁₃ hp.squarefree) (CNLocal.ECN_ne₂₃ hp.squarefree)).to_subtype
  set b : ℤ := if p % 8 = 5 then (p : ℤ) else 2 with hbdef
  have sp : Squarefree (p : ℤ) := sqfree_int (by simpa using hp.squarefree)
  have s2p : Squarefree (2 * (p : ℤ)) := sqfree_int (by
    rw [Int.natAbs_mul]; simpa using Nat.squarefree_mul_iff.2
      ⟨Nat.coprime_two_left.2 (hp.odd_of_ne_two (by omega)), Nat.prime_two.squarefree, hp.squarefree⟩)
  have s1 : Squarefree (1 : ℤ) := squarefree_one
  have sm1 : Squarefree (-1 : ℤ) := sqfree_int (by simp)
  have s2 : Squarefree (2 : ℤ) := sqfree_int (by simpa using Nat.prime_two.squarefree)
  have smp : Squarefree (-(p : ℤ)) := sqfree_int (by simpa using hp.squarefree)
  have sm2p : Squarefree (-2 * (p : ℤ)) := by
    have := s2p; rw [show -2 * (p : ℤ) = -(2 * p) by ring]; exact sqfree_int (by simpa using
      (Int.squarefree_natAbs.2 this))
  have sb : Squarefree b := by rw [hbdef]; split_ifs; exacts [sp, s2]
  have hb1 : b ≠ 1 := by rw [hbdef]; split_ifs <;> omega
  let vals : Fin 5 → ℤ × ℤ := ![(1, 1), (-1, -(p : ℤ)), ((p : ℤ), 2), (-(p : ℤ), -2 * p), (1, b)]
  have hsq : ∀ i, Squarefree (vals i).1 ∧ Squarefree (vals i).2 := by
    intro i; fin_cases i
    exacts [⟨s1, s1⟩, ⟨sm1, smp⟩, ⟨sp, s2⟩, ⟨smp, sm2p⟩, ⟨s1, sb⟩]
  have hvals : Function.Injective vals := by
    intro i j h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    fin_cases i <;> fin_cases j <;> simp [vals] at h1 h2 ⊢ <;>
      omega
  have hmem : ∀ i, cl (vals i) ∈ Sel hp := by
    intro i; fin_cases i
    · exact range_le hp (mem_range_O hp)
    · exact range_le hp (mem_range_T1 hp)
    · exact range_le hp (mem_range_T2 hp)
    · exact range_le hp (mem_range_T3 hp)
    · exact extra_mem hp h8
  let f : Fin 5 → Sel hp := fun i => ⟨cl (vals i), hmem i⟩
  have hf : Function.Injective f := by
    intro i j hij
    have h := congrArg Subtype.val hij
    obtain ⟨e1, e2⟩ := cl_inj (hsq i).1 (hsq i).2 (hsq j).1 (hsq j).2 h
    exact hvals (Prod.ext e1 e2)
  have h5 : 5 ≤ Nat.card (Sel hp) := by simpa using Nat.card_le_card_of_injective f hf
  obtain ⟨m, hm⟩ := card_selmer2_pow_two hp
  rw [hm] at h5 ⊢
  rcases m with _ | _ | _ | m
  · norm_num at h5
  · norm_num at h5
  · norm_num at h5
  · calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (m + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-! ### Exact sizes and parity -/

theorem card_selmer2_prime (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card (Sel hp) = if p % 8 = 1 then 16 else if p % 8 = 3 then 4 else 8 := by
  have hr : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
    have := hp.eq_one_or_self_of_dvd 2; omega
  have hup := card_selmer2_le_good hp hp2
  rcases hr with h | h | h | h
  · rw [if_pos h]; exact card_selmer2_eq hp h
  · rw [if_neg (by omega), if_pos h]
    rw [h, card_good3] at hup
    refine le_antisymm hup ?_
    have := Selmer.two_pow_rank_add_two_le (ECN_isRoots p) (CNLocal.ECN_ne₁₂ hp.squarefree)
      (CNLocal.ECN_ne₁₃ hp.squarefree) (CNLocal.ECN_ne₂₃ hp.squarefree)
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (Module.finrank ℤ (ECN p).toAffine.Point + 2) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ _ := this
  · rw [if_neg (by omega), if_neg (by omega)]
    rw [h, card_good5] at hup
    exact le_antisymm hup (eight_le_card hp (Or.inl h))
  · rw [if_neg (by omega), if_neg (by omega)]
    rw [h, card_good7] at hup
    exact le_antisymm hup (eight_le_card hp (Or.inr h))

/-- **2-Selmer parity for `E_p`, every odd prime `p`**: `#Sel⁽²⁾(E_p) = 2^(s+2)` and every
finite order of vanishing `k` of `L(E_p, s)` at `s = 1` satisfies `k ≡ s (mod 2)`. Combined with
`Selmer.two_pow_rank_add_two_mul_index`, `rank E_p(ℚ) + dim Ш(E_p)[2] ≡ ord_{s=1} L(E_p, s)`. -/
theorem ECN_prime_selmer_parity (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ s : ℕ, Nat.card (Sel hp) = 2 ^ (s + 2) ∧
      ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
        (∀ z : ℂ, 3 / 2 < z.re → (ECN p).LSeries z = L z) ∧
        ∀ k : ℕ, analyticOrderAt L 1 = k → (Even k ↔ Even s) := by
  have hodd : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨L, hL, hLS, hpar⟩ := OrderParity.ECN_order_even_or_odd hp.squarefree hodd
  have hc := card_selmer2_prime hp hp2
  have hr : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
    have := hp.eq_one_or_self_of_dvd 2; omega
  rcases hr with h | h | h | h
  · refine ⟨2, by rw [hc, if_pos h]; norm_num, L, hL, hLS, fun k hk => ?_⟩
    rw [hpar k hk]; simp [h]
  · refine ⟨0, by rw [hc, if_neg (by omega), if_pos h]; norm_num, L, hL, hLS, fun k hk => ?_⟩
    rw [hpar k hk]; simp [h]
  · refine ⟨1, by rw [hc, if_neg (by omega), if_neg (by omega)]; norm_num, L, hL, hLS, fun k hk => ?_⟩
    rw [hpar k hk]; simp [h]
  · refine ⟨1, by rw [hc, if_neg (by omega), if_neg (by omega)]; norm_num, L, hL, hLS, fun k hk => ?_⟩
    rw [hpar k hk]; simp [h]

end BsdB.PrimeSelmer
