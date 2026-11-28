import BsdB.CNTwo

/-!
# The 2-Selmer group of `E_n : y² = x³ - n²x` (odd squarefree `n`), explicitly

With the roots ordered `(0, n, -n)` (`ECN_isRoots`), a pair of classes `(a, b)` with
`a, b ∈ ℤ` supported on the primes of `2n` lies in `Sel⁽²⁾(E_n)` iff
* (`∞`) `a` and `b` have the same sign,
* (odd `p ∣ n`) its image in `ℚ_p` is a 2-torsion image (`LocalImage.torsImage`),
* (`2`) its image in `ℚ_2` lies in `CNTwo.S2 n`.
The conditions at the good primes are automatic (`GoodPrime.mem_localCond_of_units`).
-/

open WeierstrassCurve WeierstrassCurve.Affine BSDTrackA

namespace BsdB.ECNSelmer

open Selmer

/-! ### The real place when `e₁` is the middle root -/

lemma deltaPt_real_mid {W : WeierstrassCurve ℚ} {e₁ e₂ e₃ : ℚ} (h : IsRoots W e₁ e₂ e₃)
    (h31 : e₃ < e₁) (h12 : e₁ < e₂) (P : (W.map (Rat.castHom ℝ)).toAffine.Point) :
    deltaPt (W.map (Rat.castHom ℝ)) ((Rat.castHom ℝ) e₁) ((Rat.castHom ℝ) e₂)
        ((Rat.castHom ℝ) e₃) P =
      deltaPt (W.map (Rat.castHom ℝ)) ((Rat.castHom ℝ) e₂) ((Rat.castHom ℝ) e₁)
        ((Rat.castHom ℝ) e₃) P := by
  set r₁ := (Rat.castHom ℝ) e₁
  set r₂ := (Rat.castHom ℝ) e₂
  set r₃ := (Rat.castHom ℝ) e₃
  have a31 : r₃ < r₁ := by simp only [r₁, r₃, Rat.coe_castHom]; exact_mod_cast h31
  have a12 : r₁ < r₂ := by simp only [r₁, r₂, Rat.coe_castHom]; exact_mod_cast h12
  rcases P with _ | ⟨x, y, hxy⟩
  · rfl
  rw [deltaPt_some, deltaPt_some]
  by_cases hx₁ : x = r₁
  · rw [hx₁, delta_self, delta_of_ne a12.ne,
      sqClass_real_of_neg (a := (r₁ - r₂) * (r₁ - r₃)) (mul_neg_of_neg_of_pos (by linarith) (by linarith)),
      sqClass_real_of_neg (a := r₁ - r₂) (by linarith)]
  by_cases hx₂ : x = r₂
  · rw [hx₂, delta_self, delta_of_ne a12.ne',
      sqClass_real_of_pos (a := r₂ - r₁) (by linarith),
      sqClass_real_of_pos (a := (r₂ - r₁) * (r₂ - r₃)) (mul_pos (by linarith) (by linarith))]
  rw [delta_of_ne hx₁, delta_of_ne hx₂]
  have hR := (h.map (Rat.castHom ℝ))
  have heq₀ := (IsRoots.equation_iff hR (by norm_num : (2 : ℝ) ≠ 0) x y).1 hxy.1
  have hz := sq_nonneg (2 * y + (W.map (Rat.castHom ℝ)).a₁ * x + (W.map (Rat.castHom ℝ)).a₃)
  rw [heq₀] at hz
  rcases lt_or_gt_of_ne hx₂ with hlt2 | hgt2
  · rcases lt_or_gt_of_ne hx₁ with hlt1 | hgt1
    · rw [sqClass_real_of_neg (a := x - r₁) (by linarith),
        sqClass_real_of_neg (a := x - r₂) (by linarith)]
    · exfalso
      have : (x - r₁) * (x - r₂) * (x - r₃) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)
      linarith
  · rw [sqClass_real_of_pos (a := x - r₁) (by linarith),
      sqClass_real_of_pos (a := x - r₂) (by linarith)]

variable {W : WeierstrassCurve ℚ} {e₁ e₂ e₃ : ℚ}
  (h : IsRoots W e₁ e₂ e₃) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)

/-- **The local condition at `∞`** when `e₃ < e₁ < e₂`: the two real classes agree. -/
theorem mem_localCond_real_mid_iff (h31 : e₃ < e₁) (h12 : e₁ < e₂)
    (d : Additive (SqClass ℚ) × Additive (SqClass ℚ)) :
    d ∈ localCond h h₁₂ h₁₃ h₂₃ (Rat.castHom ℝ) ↔
      sqMap (Rat.castHom ℝ) (Additive.toMul d.1) = sqMap (Rat.castHom ℝ) (Additive.toMul d.2) := by
  constructor
  · rintro ⟨P, hP⟩
    have h1 : deltaPt (W.map (Rat.castHom ℝ)) ((Rat.castHom ℝ) e₁) ((Rat.castHom ℝ) e₂)
        ((Rat.castHom ℝ) e₃) P = sqMap (Rat.castHom ℝ) (Additive.toMul d.1) :=
      congrArg (fun z => Additive.toMul z.1) hP
    have h2 : deltaPt (W.map (Rat.castHom ℝ)) ((Rat.castHom ℝ) e₂) ((Rat.castHom ℝ) e₁)
        ((Rat.castHom ℝ) e₃) P = sqMap (Rat.castHom ℝ) (Additive.toMul d.2) :=
      congrArg (fun z => Additive.toMul z.2) hP
    rw [← h1, ← h2]
    exact deltaPt_real_mid h h31 h12 P
  · intro hd
    rcases sqClass_real_cases (sqMap (Rat.castHom ℝ) (Additive.toMul d.2)) with hb | hb
    · refine ⟨0, ?_⟩
      apply Prod.ext
      · show Additive.ofMul (1 : SqClass ℝ) =
          Additive.ofMul (sqMap (Rat.castHom ℝ) (Additive.toMul d.1))
        rw [hd, hb]
      · show Additive.ofMul (1 : SqClass ℝ) =
          Additive.ofMul (sqMap (Rat.castHom ℝ) (Additive.toMul d.2))
        rw [hb]
    · have hR := h.map (Rat.castHom ℝ)
      have n12 : (Rat.castHom ℝ) e₁ ≠ (Rat.castHom ℝ) e₂ :=
        fun h' => h₁₂ ((Rat.castHom ℝ).injective h')
      have n13 : (Rat.castHom ℝ) e₁ ≠ (Rat.castHom ℝ) e₃ :=
        fun h' => h₁₃ ((Rat.castHom ℝ).injective h')
      have n23 : (Rat.castHom ℝ) e₂ ≠ (Rat.castHom ℝ) e₃ :=
        fun h' => h₂₃ ((Rat.castHom ℝ).injective h')
      have a12 : ((e₁ : ℝ)) < e₂ := by exact_mod_cast h12
      have a31 : ((e₃ : ℝ)) < e₁ := by exact_mod_cast h31
      refine ⟨twoTorsionPt hR two_ne_zero n12 n13 n23 _ (Or.inl rfl), ?_⟩
      apply Prod.ext
      · show Additive.ofMul (delta ((Rat.castHom ℝ) e₁) ((Rat.castHom ℝ) e₂) ((Rat.castHom ℝ) e₃)
          ((Rat.castHom ℝ) e₁)) = Additive.ofMul (sqMap (Rat.castHom ℝ) (Additive.toMul d.1))
        rw [hd, hb, delta_self]
        congr 1
        refine sqClass_real_of_neg (mul_neg_of_neg_of_pos ?_ ?_) <;>
          simp only [Rat.coe_castHom] <;> linarith
      · show Additive.ofMul (delta ((Rat.castHom ℝ) e₂) ((Rat.castHom ℝ) e₁) ((Rat.castHom ℝ) e₃)
          ((Rat.castHom ℝ) e₁)) = Additive.ofMul (sqMap (Rat.castHom ℝ) (Additive.toMul d.2))
        rw [hb, delta_of_ne n12]
        congr 1
        refine sqClass_real_of_neg ?_
        simp only [Rat.coe_castHom]; linarith

/-! ### The Selmer group of `E_n` -/

lemma norm_intCast_eq_one {p : ℕ} [Fact p.Prime] {k : ℤ} (hk : ¬ (p : ℤ) ∣ k) :
    ‖((k : ℚ) : ℚ_[p])‖ = 1 := by
  rw [Rat.cast_intCast]
  exact le_antisymm (Padic.norm_int_le_one k)
    (not_lt.1 (mt Padic.norm_intCast_lt_one_iff.1 hk))

lemma locMap_pair {L : Type*} [Field L] [CharZero L] (a b : ℚ) :
    locMap (Rat.castHom L) (Additive.ofMul (sqClass a), Additive.ofMul (sqClass b)) =
      (Additive.ofMul (sqClass (a : L)), Additive.ofMul (sqClass (b : L))) := by
  show (Additive.ofMul (sqMap (Rat.castHom L) (sqClass a)),
    Additive.ofMul (sqMap (Rat.castHom L) (sqClass b))) = _
  rw [sqMap_sqClass, sqMap_sqClass]; rfl

variable {n : ℕ}

/-- **The 2-Selmer group of `E_n`** (`n` odd, squarefree), on classes supported on `2n`:
membership is decided by the places `∞`, `2` and the odd `p ∣ n`. -/
theorem ECN_mem_selmer2_iff (hn : Squarefree n) (hodd : Odd n) {a b : ℤ}
    (hsa : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a → p ∣ 2 * n)
    (hsb : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ b → p ∣ 2 * n) :
    (Additive.ofMul (sqClass (a : ℚ)), Additive.ofMul (sqClass (b : ℚ))) ∈
        selmer2 (ECN_isRoots n) (CNLocal.ECN_ne₁₂ hn) (CNLocal.ECN_ne₁₃ hn) (CNLocal.ECN_ne₂₃ hn) ↔
      sqClass ((a : ℚ) : ℝ) = sqClass ((b : ℚ) : ℝ) ∧
      (∀ (p : ℕ) (hp : p.Prime), p ∣ n → p ≠ 2 → haveI := Fact.mk hp;
        (Additive.ofMul (sqClass ((a : ℚ) : ℚ_[p])), Additive.ofMul (sqClass ((b : ℚ) : ℚ_[p]))) ∈
          LocalImage.torsImage ((0 : ℚ) : ℚ_[p]) ((n : ℚ) : ℚ_[p]) ((-n : ℚ) : ℚ_[p])) ∧
      (sqClass ((a : ℚ) : ℚ_[2]), sqClass ((b : ℚ) : ℚ_[2])) ∈ CNTwo.S2 ((n : ℚ) : ℚ_[2]) := by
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
    · have := (CNTwo.ECN_mem_localCond_two_iff hn hodd _).1 (hp 2 Nat.prime_two)
      simpa [sqMap_sqClass] using this
  · rintro ⟨hR, hodd', h2⟩
    refine ⟨fun p hpp => ?_, ?_⟩
    · have := Fact.mk hpp
      by_cases hp2 : p = 2
      · subst hp2
        exact (CNTwo.ECN_mem_localCond_two_iff hn hodd _).2 (by simpa [sqMap_sqClass] using h2)
      by_cases hpn : p ∣ n
      · exact (CNLocal.ECN_mem_localCond_iff hp2 hn hpn _).2 (by rw [locMap_pair]; exact hodd' p hpp hpn hp2)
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

end BsdB.ECNSelmer
