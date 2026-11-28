import BsdB.LocalCover
import BsdB.SelTest

/-!
# A computable local test from the finite cover (curves with integer roots)

For `W/ℚ` with integer roots `E₁, E₂, E₃` and any prime `p`, the local condition of `Sel⁽²⁾` at
`p` is reduced to a finite list of integer pairs (`coverPairs`): the centres `x₀ = n / p^M`,
`0 ≤ n < p^K`, of a cover of `{‖x‖ ≤ p^M}` by small discs (`mem_localCond_cover`).

All square-class tests are on integers, by `sqT` (`SelTest.sqTestP` for odd `p`,
`SelTest.sqTest2` for `p = 2`).
-/

open WeierstrassCurve WeierstrassCurve.Affine BSDTrackA

namespace BsdB.LocalCoverQ

open LocalImage LocalImageCluster LocalCover SelTest

/-- Square test of an integer in `ℚ_p`, any prime `p`. -/
def sqT (p : ℕ) (m : ℤ) : Bool := if p = 2 then sqTest2 m else sqTestP p m

variable {p : ℕ} [hp : Fact p.Prime]

theorem sqT_iff {m : ℤ} (hm : m ≠ 0) : sqClass (((m : ℚ) : ℚ_[p])) = 1 ↔ sqT p m = true := by
  unfold sqT
  split_ifs with hp2
  · subst hp2; exact sqTest2_iff hm
  · exact sqTestP_iff hp2 hm

lemma sqT_eq_iff {u w : ℤ} (hu : u ≠ 0) (hw : w ≠ 0) :
    sqClass (((u : ℚ) : ℚ_[p])) = sqClass (((w : ℚ) : ℚ_[p])) ↔ sqT p (u * w) = true := by
  rw [sqClass_int_eq_iff hu hw, sqT_iff (mul_ne_zero hu hw)]

/-! ### Covering a disc by finitely many small discs -/

lemma exists_center (M K : ℕ) (x : ℚ_[p]) (hx : ‖x‖ ≤ (p : ℝ) ^ M) :
    ∃ n < p ^ K, ‖x - ((((n : ℚ) / (p : ℚ) ^ M : ℚ)) : ℚ_[p])‖ ≤
      (p : ℝ) ^ M * (p : ℝ) ^ (-(K : ℤ)) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hnp : ‖(p : ℚ_[p]) ^ M‖ = (p : ℝ) ^ (-(M : ℤ)) := by
    rw [← zpow_natCast, Padic.norm_p_zpow]
  set z := x * (p : ℚ_[p]) ^ M with hz
  have hz1 : ‖z‖ ≤ 1 := by
    rw [hz, norm_mul, hnp]
    calc ‖x‖ * (p : ℝ) ^ (-(M : ℤ)) ≤ (p : ℝ) ^ M * (p : ℝ) ^ (-(M : ℤ)) :=
          mul_le_mul_of_nonneg_right hx (by positivity)
      _ = 1 := by rw [← zpow_natCast, ← zpow_add₀ hpr.ne']; simp
  set Z : ℤ_[p] := ⟨z, (PadicInt.mem_subring_iff p).2 hz1⟩
  refine ⟨Z.appr K, Z.appr_lt K, ?_⟩
  have hspec := ((Z - (Z.appr K : ℤ_[p])).norm_le_pow_iff_mem_span_pow K).2 (Z.appr_spec K)
  have e : x - ((((Z.appr K : ℕ) : ℚ) / (p : ℚ) ^ M : ℚ) : ℚ_[p]) =
      ((Z - (Z.appr K : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ M := by
    push_cast
    have hZ : ((Z : ℚ_[p])) = z := rfl
    rw [hZ, hz]; field_simp
  rw [e, norm_div, hnp, PadicInt.norm_def.symm.trans rfl]
  rw [div_eq_mul_inv, ← zpow_neg, neg_neg, zpow_natCast, mul_comm]
  exact mul_le_mul_of_nonneg_left hspec (by positivity)

/-! ### The computable list -/

/-- The integer pairs `(w₁, w₂)`, `wᵢ = (n - p^M Eᵢ) p^M` (the class of `n/p^M - Eᵢ`), over the
centres `n < p^K` with `wᵢ ≠ 0` and `w₁ w₂ w₃` a square. -/
def coverPairs (p M K : ℕ) (E₁ E₂ E₃ : ℤ) : List (ℤ × ℤ) :=
  (List.range (p ^ K)).filterMap fun n : ℕ =>
    let w₁ := ((n : ℤ) - (p : ℤ) ^ M * E₁) * (p : ℤ) ^ M
    let w₂ := ((n : ℤ) - (p : ℤ) ^ M * E₂) * (p : ℤ) ^ M
    let w₃ := ((n : ℤ) - (p : ℤ) ^ M * E₃) * (p : ℤ) ^ M
    if w₁ ≠ 0 ∧ w₂ ≠ 0 ∧ w₃ ≠ 0 ∧ sqT p (w₁ * w₂ * w₃) = true then some (w₁, w₂) else none

/-- Integer representatives of the image of `W[2]`. -/
def torsPairs (E₁ E₂ E₃ : ℤ) : List (ℤ × ℤ) :=
  [(1, 1), ((E₁ - E₂) * (E₁ - E₃), E₁ - E₂), (E₂ - E₁, (E₂ - E₁) * (E₂ - E₃)), (E₃ - E₁, E₃ - E₂)]

/-- The test `(a, b) ∈ L` up to squares at `p`. -/
def pairTest (p : ℕ) (L : List (ℤ × ℤ)) (a b : ℤ) : Bool :=
  L.any fun l => sqT p (a * l.1) && sqT p (b * l.2)

lemma cast_center (M n : ℕ) (E : ℤ) :
    ((((n : ℚ) / (p : ℚ) ^ M : ℚ)) : ℚ_[p]) - ((E : ℚ) : ℚ_[p]) =
      ((((((n : ℤ) - (p : ℤ) ^ M * E) * (p : ℤ) ^ M : ℤ) : ℚ)) : ℚ_[p]) /
        ((p : ℚ_[p]) ^ M) ^ 2 := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  push_cast
  field_simp

lemma sqClass_center (M n : ℕ) (E : ℤ) :
    sqClass (((((n : ℚ) / (p : ℚ) ^ M : ℚ)) : ℚ_[p]) - ((E : ℚ) : ℚ_[p])) =
      sqClass ((((((n : ℤ) - (p : ℤ) ^ M * E) * (p : ℤ) ^ M : ℤ) : ℚ)) : ℚ_[p]) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [cast_center]
  by_cases hw : (((((n : ℤ) - (p : ℤ) ^ M * E) * (p : ℤ) ^ M : ℤ) : ℚ)) = 0
  · rw [hw]; simp
  rw [div_eq_mul_inv, ← inv_pow, sqClass_mul_sq (by exact_mod_cast hw)
    (inv_ne_zero (pow_ne_zero _ hp0))]

lemma norm_int_le_one (E : ℤ) : ‖((E : ℚ) : ℚ_[p])‖ ≤ 1 := by
  have := Padic.norm_int_le_one (p := p) E
  exact_mod_cast this

lemma norm_ge_of_not_dvd {V : ℕ} {D : ℤ} (hD : ¬ (p : ℤ) ^ (V + 1) ∣ D) :
    (p : ℝ) ^ (-(V : ℤ)) ≤ ‖((D : ℚ) : ℚ_[p])‖ := by
  have hD0 : D ≠ 0 := by rintro rfl; exact hD (dvd_zero _)
  have hpr : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hD' : ((D : ℚ) : ℚ_[p]) ≠ 0 := by exact_mod_cast hD0
  rw [Padic.norm_eq_zpow_neg_valuation hD']
  apply zpow_le_zpow_right₀ hpr.le
  rw [neg_le_neg_iff]
  have hv : ((D : ℚ) : ℚ_[p]).valuation = (padicValInt p D : ℤ) := by
    rw [Padic.valuation_ratCast, padicValRat.of_int]
  rw [hv]
  have : padicValInt p D < V + 1 := by
    by_contra hc
    push_neg at hc
    exact hD ((pow_dvd_pow _ hc).trans (padicValInt_dvd D))
  omega

variable {W : WeierstrassCurve ℚ} {E₁ E₂ E₃ : ℤ}

/-- **Computable local condition** at any prime `p`, from a cover. -/
theorem mem_localCond_cover (h : IsRoots W (E₁ : ℚ) (E₂ : ℚ) (E₃ : ℚ))
    (h₁₂ : (E₁ : ℚ) ≠ E₂) (h₁₃ : (E₁ : ℚ) ≠ E₃) (h₂₃ : (E₂ : ℚ) ≠ E₃) (M K V : ℕ)
    (hM : 1 < cp p * (p : ℝ) ^ M)
    (hV₁₂ : ¬ (p : ℤ) ^ (V + 1) ∣ (E₁ - E₂)) (hV₁₃ : ¬ (p : ℤ) ^ (V + 1) ∣ (E₁ - E₃))
    (hV₂₃ : ¬ (p : ℤ) ^ (V + 1) ∣ (E₂ - E₃))
    (hK : (p : ℝ) ^ M * (p : ℝ) ^ (-(K : ℤ)) < cp p * (cp p * (p : ℝ) ^ (-(V : ℤ))))
    {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : (Additive.ofMul (sqClass (a : ℚ)), Additive.ofMul (sqClass (b : ℚ))) ∈
      Selmer.localCond h h₁₂ h₁₃ h₂₃ (Rat.castHom ℚ_[p])) :
    pairTest p (torsPairs E₁ E₂ E₃) a b = true ∨ pairTest p (coverPairs p M K E₁ E₂ E₃) a b = true := by
  obtain ⟨P, hP⟩ := hd
  have hloc : Selmer.locMap (Rat.castHom ℚ_[p])
      (Additive.ofMul (sqClass (a : ℚ)), Additive.ofMul (sqClass (b : ℚ))) =
      (Additive.ofMul (sqClass ((a : ℚ) : ℚ_[p])), Additive.ofMul (sqClass ((b : ℚ) : ℚ_[p]))) := by
    refine Prod.ext ?_ ?_
    · show Additive.ofMul (Selmer.sqMap (Rat.castHom ℚ_[p]) (sqClass (a : ℚ))) = _
      rw [Selmer.sqMap_sqClass]; rfl
    · show Additive.ofMul (Selmer.sqMap (Rat.castHom ℚ_[p]) (sqClass (b : ℚ))) = _
      rw [Selmer.sqMap_sqClass]; rfl
  rw [hloc] at hP
  have h₁₂' : ((E₁ : ℚ) : ℚ_[p]) ≠ ((E₂ : ℚ) : ℚ_[p]) := fun h' => h₁₂ (by exact_mod_cast h')
  have h₁₃' : ((E₁ : ℚ) : ℚ_[p]) ≠ ((E₃ : ℚ) : ℚ_[p]) := fun h' => h₁₃ (by exact_mod_cast h')
  have h₂₃' : ((E₂ : ℚ) : ℚ_[p]) ≠ ((E₃ : ℚ) : ℚ_[p]) := fun h' => h₂₃ (by exact_mod_cast h')
  have hc0 := cp_pos (p := p)
  have bnd : ∀ E : ℤ, ‖((E : ℚ) : ℚ_[p])‖ < cp p * (p : ℝ) ^ M := fun E =>
    lt_of_le_of_lt (norm_int_le_one E) hM
  have dist : ∀ {D₁ D₂ : ℤ}, ¬ (p : ℤ) ^ (V + 1) ∣ (D₁ - D₂) →
      (p : ℝ) ^ (-(V : ℤ)) ≤ ‖((D₁ : ℚ) : ℚ_[p]) - ((D₂ : ℚ) : ℚ_[p])‖ := fun hD => by
    have := norm_ge_of_not_dvd (p := p) hD
    push_cast at this; exact this
  have hcov := descentHom_mem_cover (W := W.map (Rat.castHom ℚ_[p])) (h.map (Rat.castHom ℚ_[p]))
    h₁₂' h₁₃' h₂₃' (B := (p : ℝ) ^ M) (m := (p : ℝ) ^ (-(V : ℤ)))
    (C := {x₀ | ∃ n < p ^ K, x₀ = ((((n : ℚ) / (p : ℚ) ^ M : ℚ)) : ℚ_[p])})
    (bnd E₁) (bnd E₂) (bnd E₃) (dist hV₁₂) (dist hV₁₃) (dist hV₂₃)
    (fun x hx => by
      obtain ⟨n, hn, hxn⟩ := exists_center (p := p) M K x hx
      exact ⟨_, ⟨n, hn, rfl⟩, lt_of_le_of_lt hxn hK⟩) P
  have hPeq : descentHom (W.map (Rat.castHom ℚ_[p])) _ _ _ (h.map (Rat.castHom ℚ_[p])) two_ne_zero
      h₁₂' h₁₃' h₂₃' P =
      (Additive.ofMul (sqClass ((a : ℚ) : ℚ_[p])), Additive.ofMul (sqClass ((b : ℚ) : ℚ_[p]))) := hP
  rw [hPeq] at hcov
  rcases hcov with ht | ⟨x₀, ⟨n, hn, rfl⟩, hx₁, hx₂, hx₃, hprod, hab⟩
  · -- torsion
    left
    unfold pairTest torsPairs
    rw [List.any_eq_true]
    have key : ∀ t : ℤ × ℤ, t.1 ≠ 0 → t.2 ≠ 0 →
        (Additive.ofMul (sqClass ((a : ℚ) : ℚ_[p])), Additive.ofMul (sqClass ((b : ℚ) : ℚ_[p]))) =
          (Additive.ofMul (sqClass ((t.1 : ℚ) : ℚ_[p])),
            Additive.ofMul (sqClass ((t.2 : ℚ) : ℚ_[p]))) →
        (sqT p (a * t.1) && sqT p (b * t.2)) = true := by
      intro t h1 h2 he
      rw [Prod.mk.injEq, Additive.ofMul.injective.eq_iff, Additive.ofMul.injective.eq_iff] at he
      rw [Bool.and_eq_true, ← sqT_eq_iff ha h1, ← sqT_eq_iff hb h2]
      exact he
    have n12 : E₁ - E₂ ≠ 0 := fun h0 => h₁₂ (by exact_mod_cast sub_eq_zero.1 h0)
    have n13 : E₁ - E₃ ≠ 0 := fun h0 => h₁₃ (by exact_mod_cast sub_eq_zero.1 h0)
    have n23 : E₂ - E₃ ≠ 0 := fun h0 => h₂₃ (by exact_mod_cast sub_eq_zero.1 h0)
    have n21 : E₂ - E₁ ≠ 0 := fun h0 => n12 (by linear_combination -h0)
    have n31 : E₃ - E₁ ≠ 0 := fun h0 => n13 (by linear_combination -h0)
    have n32 : E₃ - E₂ ≠ 0 := fun h0 => n23 (by linear_combination -h0)
    simp only [torsImage, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with ht | ht | ht | ht
    · refine ⟨(1, 1), by simp, key _ one_ne_zero one_ne_zero ?_⟩
      rw [ht]; push_cast; rw [GoodPrime.sqClass_one']
    · refine ⟨_, by simp, key ((E₁ - E₂) * (E₁ - E₃), E₁ - E₂) (mul_ne_zero n12 n13) n12 ?_⟩
      rw [ht]; push_cast; rfl
    · refine ⟨_, by simp, key (E₂ - E₁, (E₂ - E₁) * (E₂ - E₃)) n21 (mul_ne_zero n21 n23) ?_⟩
      rw [ht]; push_cast; rfl
    · refine ⟨_, by simp, key (E₃ - E₁, E₃ - E₂) n31 n32 ?_⟩
      rw [ht]; push_cast; rfl
  · -- a cover centre
    right
    simp only [Rat.coe_castHom] at hprod hab hx₁ hx₂ hx₃
    set w : ℤ → ℤ := fun E => ((n : ℤ) - (p : ℤ) ^ M * E) * (p : ℤ) ^ M with hw
    have hwc : ∀ E : ℤ, sqClass (((((n : ℚ) / (p : ℚ) ^ M : ℚ)) : ℚ_[p]) - ((E : ℚ) : ℚ_[p])) =
        sqClass (((w E : ℤ) : ℚ) : ℚ_[p]) := fun E => sqClass_center M n E
    have hw0 : ∀ E : ℤ, ((((n : ℚ) / (p : ℚ) ^ M : ℚ)) : ℚ_[p]) ≠ ((E : ℚ) : ℚ_[p]) → w E ≠ 0 := by
      intro E hne h0
      apply hne
      have := cast_center (p := p) M n E
      rw [show (((((n : ℤ) - (p : ℤ) ^ M * E) * (p : ℤ) ^ M : ℤ) : ℚ)) = ((w E : ℤ) : ℚ) from rfl,
        h0] at this
      simpa [sub_eq_zero] using this
    have w1 := hw0 E₁ hx₁
    have w2 := hw0 E₂ hx₂
    have w3 := hw0 E₃ hx₃
    unfold pairTest
    rw [List.any_eq_true]
    refine ⟨(w E₁, w E₂), ?_, ?_⟩
    · unfold coverPairs
      rw [List.mem_filterMap]
      refine ⟨n, List.mem_range.2 hn, ?_⟩
      have hsq : sqT p (w E₁ * w E₂ * w E₃) = true := by
        rw [← sqT_iff (mul_ne_zero (mul_ne_zero w1 w2) w3)]
        rw [hwc, hwc, hwc] at hprod
        rw [Int.cast_mul, Int.cast_mul, Rat.cast_mul, Rat.cast_mul]
        rw [sqClass_mul (by exact_mod_cast mul_ne_zero w1 w2) (by exact_mod_cast w3),
          sqClass_mul (by exact_mod_cast w1) (by exact_mod_cast w2)]
        exact hprod
      simp only
      rw [if_pos (show _ from ⟨w1, w2, w3, hsq⟩)]
    · rw [Prod.mk.injEq, Additive.ofMul.injective.eq_iff, Additive.ofMul.injective.eq_iff,
        hwc, hwc] at hab
      show (sqT p (a * w E₁) && sqT p (b * w E₂)) = true
      rw [Bool.and_eq_true, ← sqT_eq_iff ha w1, ← sqT_eq_iff hb w2]
      exact hab

/-- Replacing the long list by a short list of representatives, checked by computation. -/
def refines (p : ℕ) (L L' : List (ℤ × ℤ)) : Bool :=
  L.all fun w => w.1 != 0 && w.2 != 0 && pairTest p L' w.1 w.2

lemma pairTest_of_refines {L L' : List (ℤ × ℤ)} (hL : refines p L L' = true)
    (hL' : L'.all (fun l => l.1 != 0 && l.2 != 0) = true) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : pairTest p L a b = true) : pairTest p L' a b = true := by
  unfold pairTest at h ⊢
  unfold refines at hL
  rw [List.any_eq_true] at h ⊢
  rw [List.all_eq_true] at hL hL'
  obtain ⟨w, hwL, hw⟩ := h
  have hw' := hL w hwL
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hw' hw
  obtain ⟨⟨hw1, hw2⟩, hw''⟩ := hw'
  unfold pairTest at hw''
  rw [List.any_eq_true] at hw''
  obtain ⟨l, hlL, hl⟩ := hw''
  have hl0 := hL' l hlL
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hl0 hl
  refine ⟨l, hlL, ?_⟩
  rw [Bool.and_eq_true, ← sqT_eq_iff ha hl0.1, ← sqT_eq_iff hb hl0.2]
  rw [← sqT_eq_iff ha hw1, ← sqT_eq_iff hb hw2] at hw
  rw [← sqT_eq_iff hw1 hl0.1, ← sqT_eq_iff hw2 hl0.2] at hl
  exact ⟨hw.1.trans hl.1, hw.2.trans hl.2⟩

/-- **Sound local test from a cover and a short list.** -/
theorem test_of_mem_localCond (h : IsRoots W (E₁ : ℚ) (E₂ : ℚ) (E₃ : ℚ))
    (h₁₂ : (E₁ : ℚ) ≠ E₂) (h₁₃ : (E₁ : ℚ) ≠ E₃) (h₂₃ : (E₂ : ℚ) ≠ E₃) (M K V : ℕ)
    (hM : 1 < cp p * (p : ℝ) ^ M)
    (hV₁₂ : ¬ (p : ℤ) ^ (V + 1) ∣ (E₁ - E₂)) (hV₁₃ : ¬ (p : ℤ) ^ (V + 1) ∣ (E₁ - E₃))
    (hV₂₃ : ¬ (p : ℤ) ^ (V + 1) ∣ (E₂ - E₃))
    (hK : (p : ℝ) ^ M * (p : ℝ) ^ (-(K : ℤ)) < cp p * (cp p * (p : ℝ) ^ (-(V : ℤ))))
    (L : List (ℤ × ℤ)) (hL : refines p (coverPairs p M K E₁ E₂ E₃) L = true)
    (hL' : L.all (fun l => l.1 != 0 && l.2 != 0) = true)
    {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : (Additive.ofMul (sqClass (a : ℚ)), Additive.ofMul (sqClass (b : ℚ))) ∈
      Selmer.localCond h h₁₂ h₁₃ h₂₃ (Rat.castHom ℚ_[p])) :
    (pairTest p (torsPairs E₁ E₂ E₃) a b || pairTest p L a b) = true := by
  rw [Bool.or_eq_true]
  rcases mem_localCond_cover h h₁₂ h₁₃ h₂₃ M K V hM hV₁₂ hV₁₃ hV₂₃ hK ha hb hd with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (pairTest_of_refines hL hL' ha hb h1)

end BsdB.LocalCoverQ
