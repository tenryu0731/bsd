import BsdB.GenLower
/-!
# Track B: `y² = x(x - 66)(x - 72)` has rank `2`, by the generic Selmer pipeline

A test of `GenSelmer.two_pow_rank_add_two_le_count` with the cover tests of `LocalCoverQ` at
`p = 2, 3, 11` (kernel `decide`), and the generic lower bound `GenLower.le_rank_add_two` with the points
`(18, 216)`, `(99, 297)`: rank `= 2` and `Ш[2] = 0`.
-/

open WeierstrassCurve BSDTrackA BsdB.LocalCoverQ BsdB.SelTest BsdB.GenSelmer BsdB.LocalCover

namespace BsdB.GenExample66

noncomputable abbrev W : WeierstrassCurve ℚ := ofRoots ((0 : ℤ) : ℚ) ((66 : ℤ) : ℚ) ((72 : ℤ) : ℚ)
lemma hW : IsRoots W ((0 : ℤ) : ℚ) ((66 : ℤ) : ℚ) ((72 : ℤ) : ℚ) := isRoots_ofRoots _ _ _
lemma h12 : ((0 : ℤ) : ℚ) ≠ ((66 : ℤ) : ℚ) := by norm_num
lemma h13 : ((0 : ℤ) : ℚ) ≠ ((72 : ℤ) : ℚ) := by norm_num
lemma h23 : ((66 : ℤ) : ℚ) ≠ ((72 : ℤ) : ℚ) := by norm_num

def L2 : List (ℤ × ℤ) := [(16, -4208), (192, -4032), (1152, -3072), (1408, -2816), (3072, -1152), (4096, -128), (5632, 1408)]
def L3 : List (ℤ × ℤ) := [(9, -585), (162, -432), (189, -405)]
def L11 : List (ℤ × ℤ) := [(484, -7502), (847, -7139), (2662, -5324), (5324, -2662)]
def Lof (p : ℕ) : List (ℤ × ℤ) := if p = 2 then L2 else if p = 3 then L3 else L11
def T (p : ℕ) (a b : ℤ) : Bool := pairTest p (torsPairs 0 66 72) a b || pairTest p (Lof p) a b

set_option maxRecDepth 100000 in
lemma r2 : refines 2 (coverPairs 2 3 11 0 66 72) L2 = true := by decide
set_option maxRecDepth 100000 in
lemma r3 : refines 3 (coverPairs 3 1 4 0 66 72) L3 = true := by decide
set_option maxRecDepth 100000 in
lemma r11 : refines 11 (coverPairs 11 1 3 0 66 72) L11 = true := by decide

set_option maxRecDepth 100000 in
lemma cnt : (passing [2, 3, 11] T).length = 16 := by decide

lemma hG : GoodList 0 66 72 [2, 3, 11] :=
  GoodList.of_dvd (by decide) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> decide) 5
    (by decide)

lemma hT : ∀ p ∈ [2, 3, 11], ∀ (hp : p.Prime) (a b : ℤ), a ≠ 0 → b ≠ 0 →
    (haveI := Fact.mk hp; (Additive.ofMul (sqClass (a : ℚ)), Additive.ofMul (sqClass (b : ℚ))) ∈
      Selmer.localCond hW h12 h13 h23 (Rat.castHom ℚ_[p])) → T p a b = true := by
  intro p hp hpp a b ha hb hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · have := Fact.mk hpp
    exact test_of_mem_localCond (p := 2) hW h12 h13 h23 3 11 3 (by unfold cp; norm_num)
      (by decide) (by decide) (by decide) (by unfold cp; norm_num) L2 r2 (by decide) ha hb hd
  · have := Fact.mk hpp
    exact test_of_mem_localCond (p := 3) hW h12 h13 h23 1 4 2 (by unfold cp; norm_num)
      (by decide) (by decide) (by decide) (by unfold cp; norm_num) L3 r3 (by decide) ha hb hd
  · have := Fact.mk hpp
    exact test_of_mem_localCond (p := 11) hW h12 h13 h23 1 3 1 (by unfold cp; norm_num)
      (by decide) (by decide) (by decide) (by unfold cp; norm_num) L11 r11 (by decide) ha hb hd

/-- `#Sel⁽²⁾ ≤ 16`. -/
theorem card_selmer2_le : Nat.card (Selmer.selmer2 hW h12 h13 h23) ≤ 16 := by
  have := card_selmer2_le_count hW h12 h13 h23 (by norm_num) (by norm_num) hG T hT
  rwa [cnt] at this

theorem rank_le : Module.finrank ℤ W.toAffine.Point ≤ 2 := by
  have := (Selmer.two_pow_rank_add_two_le hW h12 h13 h23).trans card_selmer2_le
  have h16 : (16 : ℕ) = 2 ^ 4 := by norm_num
  rw [h16] at this
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 this
  omega

lemma ns {x y : ℚ} (hxy : y ^ 2 = (x - 0) * (x - 66) * (x - 72)) : W.toAffine.Nonsingular x y :=
  (W.toAffine.equation_iff_nonsingular_of_Δ_ne_zero (hW.Δ_ne_zero two_ne_zero h12 h13 h23)).1
    ((hW.equation_iff two_ne_zero x y).2 (by
      simp only [W, ofRoots]; push_cast
      linear_combination 4 * hxy))

/-- The generators of the descent image: two 2-torsion points, `(18, 216)` and `(99, 297)`. -/
def G : List (ℤ × ℤ) := [(4752, -66), (66, -396), (18, -48), (99, 33)]

lemma hGmem : ∀ g ∈ G, g.1 ≠ 0 ∧ g.2 ≠ 0 ∧ GenLower.cl g ∈ GenLower.img hW h12 h13 h23 := by
  intro g hg
  simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · refine ⟨by norm_num, by norm_num, ?_⟩
    have := GenLower.tors₁_mem_img hW h12 h13 h23; norm_num at this; exact this
  · refine ⟨by norm_num, by norm_num, ?_⟩
    have := GenLower.tors₂_mem_img hW h12 h13 h23; norm_num at this; exact this
  · refine ⟨by norm_num, by norm_num, ?_⟩
    have := GenLower.cl_mem_img hW h12 h13 h23 (ns (x := 18) (y := 216) (by norm_num))
      (u := 18) (w := 1) one_ne_zero (by norm_num) (by norm_num) (by norm_num)
    norm_num at this; exact this
  · refine ⟨by norm_num, by norm_num, ?_⟩
    have := GenLower.cl_mem_img hW h12 h13 h23 (ns (x := 99) (y := 297) (by norm_num))
      (u := 99) (w := 1) one_ne_zero (by norm_num) (by norm_num) (by norm_num)
    norm_num at this; exact this

lemma hsep : (GenLower.spanList G).Pairwise (fun u v => GenLower.sepPair [3, 11] u v = true) := by
  decide

theorem two_le_rank : 2 ≤ Module.finrank ℤ W.toAffine.Point := by
  have := GenLower.le_rank_add_two hW h12 h13 h23 hGmem (L := [3, 11])
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> exact ⟨by decide, by decide⟩) hsep
  simpa [G] using this

/-- **The rank of `y² = x(x - 66)(x - 72)` is `2`.** -/
theorem rank_eq_two : Module.finrank ℤ W.toAffine.Point = 2 := le_antisymm rank_le two_le_rank

/-- **`Ш[2] = 0`**: the descent image is the whole 2-Selmer group. -/
theorem sha2_trivial :
    ((descentHom W ((0 : ℤ) : ℚ) ((66 : ℤ) : ℚ) ((72 : ℤ) : ℚ) hW two_ne_zero h12 h13 h23).range.addSubgroupOf
      (Selmer.selmer2 hW h12 h13 h23)).index = 1 := by
  have h := Selmer.two_pow_rank_add_two_mul_index hW h12 h13 h23
  rw [rank_eq_two] at h
  have hle := card_selmer2_le
  have hpos : 0 < ((descentHom W ((0 : ℤ) : ℚ) ((66 : ℤ) : ℚ) ((72 : ℤ) : ℚ) hW two_ne_zero h12 h13
      h23).range.addSubgroupOf (Selmer.selmer2 hW h12 h13 h23)).index := by
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0, mul_zero] at h
    have := Selmer.two_pow_rank_add_two_le hW h12 h13 h23
    have hp2 : 0 < 2 ^ (Module.finrank ℤ W.toAffine.Point + 2) := by positivity
    omega
  have h16 : (2 : ℕ) ^ (2 + 2) = 16 := by norm_num
  rw [h16] at h
  omega

end BsdB.GenExample66
