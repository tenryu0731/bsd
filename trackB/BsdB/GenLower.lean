import BsdB.GenSelmer

/-!
# A computable lower bound for the rank, for every curve with three integer roots

`le_rank_add_two`: if the integer pairs `g ∈ G` are descent images of rational points and the
`2^|G|` products of subsets of `G` have pairwise distinct square classes (certified by
`SelTest.sepTest`), then `|G| ≤ rank W(ℚ) + 2`.

Together with `GenSelmer.two_pow_rank_add_two_le_count` this computes the rank exactly whenever
`Ш(W/ℚ)[2] = 0`, for every rank.
-/

open WeierstrassCurve WeierstrassCurve.Affine BSDTrackA

namespace BsdB.GenLower

open SelTest

/-- The pair of classes of two integers. -/
noncomputable def cl (ab : ℤ × ℤ) : Additive (SqClass ℚ) × Additive (SqClass ℚ) :=
  (Additive.ofMul (sqClass (ab.1 : ℚ)), Additive.ofMul (sqClass (ab.2 : ℚ)))

def mulPair (g g' : ℤ × ℤ) : ℤ × ℤ := (g.1 * g'.1, g.2 * g'.2)

lemma cl_mulPair {g g' : ℤ × ℤ} (h1 : g.1 ≠ 0) (h2 : g.2 ≠ 0) (h1' : g'.1 ≠ 0) (h2' : g'.2 ≠ 0) :
    cl (mulPair g g') = cl g + cl g' := by
  have a : (g.1 : ℚ) ≠ 0 := by exact_mod_cast h1
  have b : (g.2 : ℚ) ≠ 0 := by exact_mod_cast h2
  have c : (g'.1 : ℚ) ≠ 0 := by exact_mod_cast h1'
  have d : (g'.2 : ℚ) ≠ 0 := by exact_mod_cast h2'
  simp only [cl, mulPair, Prod.mk_add_mk, Int.cast_mul, sqClass_mul a c, sqClass_mul b d]
  rfl

/-- All products of subsets. -/
def spanList : List (ℤ × ℤ) → List (ℤ × ℤ)
  | [] => [(1, 1)]
  | g :: G => spanList G ++ (spanList G).map (mulPair g)

lemma length_spanList : ∀ G : List (ℤ × ℤ), (spanList G).length = 2 ^ G.length
  | [] => rfl
  | g :: G => by simp [spanList, length_spanList G, pow_succ, mul_two]

def sepPair (L : List ℕ) (u v : ℤ × ℤ) : Bool := sepTest L u.1 v.1 || sepTest L u.2 v.2

variable {W : WeierstrassCurve ℚ} {E₁ E₂ E₃ : ℤ}
  (h : IsRoots W (E₁ : ℚ) (E₂ : ℚ) (E₃ : ℚ))
  (h₁₂ : (E₁ : ℚ) ≠ E₂) (h₁₃ : (E₁ : ℚ) ≠ E₃) (h₂₃ : (E₂ : ℚ) ≠ E₃)

/-- The descent image of `W(ℚ)`. -/
noncomputable abbrev img := (descentHom W (E₁ : ℚ) (E₂ : ℚ) (E₃ : ℚ) h two_ne_zero h₁₂ h₁₃ h₂₃).range

lemma one_mem_img : cl (1, 1) ∈ img h h₁₂ h₁₃ h₂₃ := by
  have : cl (1, 1) = 0 := by
    simp only [cl, Int.cast_one]
    rw [GoodPrime.sqClass_one']; rfl
  rw [this]; exact AddSubgroup.zero_mem _

/-- The image of the point with `x = u / w²`. -/
lemma cl_mem_img {x y : ℚ} (hns : W.toAffine.Nonsingular x y) {u w : ℤ} (hw : w ≠ 0)
    (hx : x = (u : ℚ) / (w : ℚ) ^ 2) (hx₁ : x ≠ E₁) (hx₂ : x ≠ E₂) :
    cl (u - E₁ * w ^ 2, u - E₂ * w ^ 2) ∈ img h h₁₂ h₁₃ h₂₃ := by
  refine ⟨.some x y hns, ?_⟩
  have hw' : (w : ℚ) ≠ 0 := by exact_mod_cast hw
  have key : ∀ E : ℤ, sqClass (x - E) = sqClass (((u - E * w ^ 2 : ℤ) : ℚ)) := fun E => by
    have e : x - E = ((u - E * w ^ 2 : ℤ) : ℚ) * ((w : ℚ)⁻¹) ^ 2 := by
      rw [hx]; push_cast; field_simp
    rw [e]
    by_cases h0 : ((u - E * w ^ 2 : ℤ) : ℚ) = 0
    · rw [h0]; simp
    · exact sqClass_mul_sq h0 (inv_ne_zero hw')
  show (Additive.ofMul (deltaPt W _ _ _ _), Additive.ofMul (deltaPt W _ _ _ _)) = _
  rw [deltaPt_some, deltaPt_some, delta_of_ne hx₁, delta_of_ne hx₂, key, key]
  rfl

lemma tors₁_mem_img :
    cl ((E₁ - E₂) * (E₁ - E₃), E₁ - E₂) ∈ img h h₁₂ h₁₃ h₂₃ := by
  refine ⟨twoTorsionPt h two_ne_zero h₁₂ h₁₃ h₂₃ _ (Or.inl rfl), ?_⟩
  show (Additive.ofMul (delta _ _ _ (E₁ : ℚ)), Additive.ofMul (delta _ _ _ (E₁ : ℚ))) = _
  rw [delta_self, delta_of_ne h₁₂]
  simp only [cl]; push_cast; rfl

lemma tors₂_mem_img :
    cl (E₂ - E₁, (E₂ - E₁) * (E₂ - E₃)) ∈ img h h₁₂ h₁₃ h₂₃ := by
  refine ⟨twoTorsionPt h two_ne_zero h₁₂ h₁₃ h₂₃ _ (Or.inr (Or.inl rfl)), ?_⟩
  show (Additive.ofMul (delta _ _ _ (E₂ : ℚ)), Additive.ofMul (delta _ _ _ (E₂ : ℚ))) = _
  rw [delta_of_ne (Ne.symm h₁₂), delta_self]
  simp only [cl]; push_cast; rfl

lemma spanList_mem {G : List (ℤ × ℤ)}
    (hG : ∀ g ∈ G, g.1 ≠ 0 ∧ g.2 ≠ 0 ∧ cl g ∈ img h h₁₂ h₁₃ h₂₃) :
    ∀ s ∈ spanList G, s.1 ≠ 0 ∧ s.2 ≠ 0 ∧ cl s ∈ img h h₁₂ h₁₃ h₂₃ := by
  induction G with
  | nil =>
    intro s hs
    simp only [spanList, List.mem_singleton] at hs
    subst hs
    exact ⟨one_ne_zero, one_ne_zero, one_mem_img h h₁₂ h₁₃ h₂₃⟩
  | cons g G ih =>
    have ih' := ih (fun g' hg' => hG g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨g1, g2, gm⟩ := hG g List.mem_cons_self
    intro s hs
    simp only [spanList, List.mem_append, List.mem_map] at hs
    rcases hs with hs | ⟨t, ht, rfl⟩
    · exact ih' s hs
    · obtain ⟨t1, t2, tm⟩ := ih' t ht
      refine ⟨mul_ne_zero g1 t1, mul_ne_zero g2 t2, ?_⟩
      rw [cl_mulPair g1 g2 t1 t2]
      exact AddSubgroup.add_mem _ gm tm

/-- **Rank lower bound from points**, for every rank. -/
theorem le_rank_add_two {G : List (ℤ × ℤ)}
    (hG : ∀ g ∈ G, g.1 ≠ 0 ∧ g.2 ≠ 0 ∧ cl g ∈ img h h₁₂ h₁₃ h₂₃)
    {L : List ℕ} (hL : ∀ p ∈ L, p.Prime ∧ p ≠ 2)
    (hsep : (spanList G).Pairwise (fun u v => sepPair L u v = true)) :
    G.length ≤ Module.finrank ℤ W.toAffine.Point + 2 := by
  classical
  have hmem := spanList_mem h h₁₂ h₁₃ h₂₃ hG
  have hnd : ((spanList G).map cl).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hsep
    intro u v hu hv huv heq
    obtain ⟨u1, u2, -⟩ := hmem u hu
    obtain ⟨v1, v2, -⟩ := hmem v hv
    simp only [cl, Prod.mk.injEq] at heq
    unfold sepPair at huv
    rw [Bool.or_eq_true] at huv
    rcases huv with h1 | h1
    · exact sqClass_ne_of_sepTest hL u1 v1 h1 (Additive.ofMul.injective heq.1)
    · exact sqClass_ne_of_sepTest hL u2 v2 h1 (Additive.ofMul.injective heq.2)
  have heq := two_pow_rank_add_two h h₁₂ h₁₃ h₂₃
  have hfin : Finite (img h h₁₂ h₁₃ h₂₃) :=
    Nat.finite_of_card_ne_zero (by rw [← heq]; positivity)
  have hsub : (((spanList G).map cl).toFinset : Set _) ⊆ ((img h h₁₂ h₁₃ h₂₃ : AddSubgroup _) : Set (Additive (SqClass ℚ) × Additive (SqClass ℚ))) := by
    intro d hd
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hd
    obtain ⟨s, hs, rfl⟩ := hd
    exact (hmem s hs).2.2
  have hcard : 2 ^ G.length ≤ 2 ^ (Module.finrank ℤ W.toAffine.Point + 2) := by
    rw [heq, ← length_spanList, ← List.length_map (f := cl), ← List.toFinset_card_of_nodup hnd]
    have := Nat.card_mono (Set.toFinite ((img h h₁₂ h₁₃ h₂₃ :
      Set (Additive (SqClass ℚ) × Additive (SqClass ℚ))))) hsub
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset] at this
    exact this
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 hcard

end BsdB.GenLower
