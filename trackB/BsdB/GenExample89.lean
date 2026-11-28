import BsdB.GenLower
import BsdB.OddTest

/-!
# Track B: `y² = x(x - 89)(x - 106)` has rank `3` and `Ш[2] = 0`

A rank-3 test of the generic pipeline: the cover test at `p = 2` (`LocalCoverQ`), the
classification test `OddTest.oddTest` at `p = 17, 53, 89` (no enumeration), the Selmer count
`GenSelmer.card_selmer2_le_count`, and the lower bound `GenLower.le_rank_add_two` with the points
`(53, 318)`, `(477/4, 1749/8)`, `(8, 252)`.
-/

open WeierstrassCurve BSDTrackA BsdB.LocalCoverQ BsdB.SelTest BsdB.GenSelmer BsdB.LocalCover
  BsdB.OddTest

namespace BsdB.GenExample89

noncomputable abbrev W : WeierstrassCurve ℚ := ofRoots ((0 : ℤ) : ℚ) ((89 : ℤ) : ℚ) ((106 : ℤ) : ℚ)
lemma hW : IsRoots W ((0 : ℤ) : ℚ) ((89 : ℤ) : ℚ) ((106 : ℤ) : ℚ) := isRoots_ofRoots _ _ _
lemma h12 : ((0 : ℤ) : ℚ) ≠ ((89 : ℤ) : ℚ) := by norm_num
lemma h13 : ((0 : ℤ) : ℚ) ≠ ((106 : ℤ) : ℚ) := by norm_num
lemma h23 : ((89 : ℤ) : ℚ) ≠ ((106 : ℤ) : ℚ) := by norm_num

def L2 : List (ℤ × ℤ) :=
  [(80, -5616), (512, -5184), (640, -5056), (1344, -4352), (1600, -4096), (3200, -2496)]

/-- Non-residues. -/
def gOf (p : ℕ) : ℤ := if p = 53 then 2 else 3

def T (p : ℕ) (a b : ℤ) : Bool :=
  if p = 2 then pairTest 2 (torsPairs 0 89 106) a b || pairTest 2 L2 a b
  else oddTest p (gOf p) 0 89 106 a b

set_option maxRecDepth 100000 in
lemma r2 : refines 2 (coverPairs 2 3 9 0 89 106) L2 = true := by decide

set_option maxRecDepth 100000 in
lemma cnt : (passing [2, 17, 53, 89] T).length = 32 := by decide

lemma hG : GoodList 0 89 106 [2, 17, 53, 89] :=
  GoodList.of_dvd (by decide)
    (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> decide) 1 (by decide)

lemma hT : ∀ p ∈ [2, 17, 53, 89], ∀ (hp : p.Prime) (a b : ℤ), a ≠ 0 → b ≠ 0 →
    (haveI := Fact.mk hp; (Additive.ofMul (sqClass (a : ℚ)), Additive.ofMul (sqClass (b : ℚ))) ∈
      Selmer.localCond hW h12 h13 h23 (Rat.castHom ℚ_[p])) → T p a b = true := by
  intro p hp hpp a b ha hb hd
  have := Fact.mk hpp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · unfold T; rw [if_pos rfl]
    exact test_of_mem_localCond (p := 2) hW h12 h13 h23 3 9 1 (by unfold cp; norm_num)
      (by decide) (by decide) (by decide) (by unfold cp; norm_num) L2 r2 (by decide) ha hb hd
  · unfold T gOf; rw [if_neg (by norm_num : (17:ℕ) ≠ 2)]
    rw [if_neg (by norm_num : (17:ℕ) ≠ 53)]
    exact oddTest_of_mem_localCond (p := 17) (by norm_num) hW h12 h13 h23 (g := 3) (by decide)
      (by decide) ha hb hd
  · unfold T gOf; rw [if_neg (by norm_num : (53:ℕ) ≠ 2)]
    rw [if_pos rfl]
    exact oddTest_of_mem_localCond (p := 53) (by norm_num) hW h12 h13 h23 (g := 2) (by decide)
      (by decide) ha hb hd
  · unfold T gOf; rw [if_neg (by norm_num : (89:ℕ) ≠ 2)]
    rw [if_neg (by norm_num : (89:ℕ) ≠ 53)]
    exact oddTest_of_mem_localCond (p := 89) (by norm_num) hW h12 h13 h23 (g := 3) (by decide)
      (by decide) ha hb hd

/-- `#Sel⁽²⁾ ≤ 32`. -/
theorem card_selmer2_le : Nat.card (Selmer.selmer2 hW h12 h13 h23) ≤ 32 := by
  have := card_selmer2_le_count hW h12 h13 h23 (by norm_num) (by norm_num) hG T hT
  rwa [cnt] at this

theorem rank_le : Module.finrank ℤ W.toAffine.Point ≤ 3 := by
  have := (Selmer.two_pow_rank_add_two_le hW h12 h13 h23).trans card_selmer2_le
  have h32 : (32 : ℕ) = 2 ^ 5 := by norm_num
  rw [h32] at this
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 this
  omega

lemma ns {x y : ℚ} (hxy : y ^ 2 = (x - 0) * (x - 89) * (x - 106)) : W.toAffine.Nonsingular x y :=
  (W.toAffine.equation_iff_nonsingular_of_Δ_ne_zero (hW.Δ_ne_zero two_ne_zero h12 h13 h23)).1
    ((hW.equation_iff two_ne_zero x y).2 (by
      simp only [W, ofRoots]; push_cast
      linear_combination 4 * hxy))

/-- Generators: two 2-torsion points and `(53, 318)`, `(477/4, 1749/8)`, `(8, 252)`. -/
def G : List (ℤ × ℤ) := [(9434, -89), (89, -1513), (53, -36), (477, 121), (8, -81)]

lemma hGmem : ∀ g ∈ G, g.1 ≠ 0 ∧ g.2 ≠ 0 ∧ GenLower.cl g ∈ GenLower.img hW h12 h13 h23 := by
  intro g hg
  simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl
  · refine ⟨by norm_num, by norm_num, ?_⟩
    have := GenLower.tors₁_mem_img hW h12 h13 h23; norm_num at this; exact this
  · refine ⟨by norm_num, by norm_num, ?_⟩
    have := GenLower.tors₂_mem_img hW h12 h13 h23; norm_num at this; exact this
  · refine ⟨by norm_num, by norm_num, ?_⟩
    have := GenLower.cl_mem_img hW h12 h13 h23 (ns (x := 53) (y := 318) (by norm_num))
      (u := 53) (w := 1) one_ne_zero (by norm_num) (by norm_num) (by norm_num)
    norm_num at this; exact this
  · refine ⟨by norm_num, by norm_num, ?_⟩
    have := GenLower.cl_mem_img hW h12 h13 h23 (ns (x := 477 / 4) (y := 1749 / 8) (by norm_num))
      (u := 477) (w := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at this; exact this
  · refine ⟨by norm_num, by norm_num, ?_⟩
    have := GenLower.cl_mem_img hW h12 h13 h23 (ns (x := 8) (y := 252) (by norm_num))
      (u := 8) (w := 1) one_ne_zero (by norm_num) (by norm_num) (by norm_num)
    norm_num at this; exact this

set_option maxRecDepth 100000 in
lemma hsep : (GenLower.spanList G).Pairwise
    (fun u v => GenLower.sepPair [17, 53, 89] u v = true) := by
  decide

theorem three_le_rank : 3 ≤ Module.finrank ℤ W.toAffine.Point := by
  have := GenLower.le_rank_add_two hW h12 h13 h23 hGmem (L := [17, 53, 89])
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩) hsep
  simpa [G] using this

/-- **The rank of `y² = x(x - 89)(x - 106)` is `3`.** -/
theorem rank_eq_three : Module.finrank ℤ W.toAffine.Point = 3 :=
  le_antisymm rank_le three_le_rank

/-- **`Ш[2] = 0`**. -/
theorem sha2_trivial :
    ((descentHom W ((0 : ℤ) : ℚ) ((89 : ℤ) : ℚ) ((106 : ℤ) : ℚ) hW two_ne_zero h12 h13 h23).range.addSubgroupOf
      (Selmer.selmer2 hW h12 h13 h23)).index = 1 := by
  have h := Selmer.two_pow_rank_add_two_mul_index hW h12 h13 h23
  rw [rank_eq_three] at h
  have hle := card_selmer2_le
  have hpos : 0 < ((descentHom W ((0 : ℤ) : ℚ) ((89 : ℤ) : ℚ) ((106 : ℤ) : ℚ) hW two_ne_zero h12 h13
      h23).range.addSubgroupOf (Selmer.selmer2 hW h12 h13 h23)).index := by
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0, mul_zero] at h
    have := Selmer.two_pow_rank_add_two_le hW h12 h13 h23
    have hp2 : 0 < 2 ^ (Module.finrank ℤ W.toAffine.Point + 2) := by positivity
    omega
  have h32 : (2 : ℕ) ^ (3 + 2) = 32 := by norm_num
  rw [h32] at h
  omega

end BsdB.GenExample89
