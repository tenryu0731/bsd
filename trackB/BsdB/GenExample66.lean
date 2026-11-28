import BsdB.GenSelmer
/-!
# Track B: `y² = x(x - 66)(x - 72)` has rank `≤ 2`, by the generic Selmer pipeline

A test of `GenSelmer.two_pow_rank_add_two_le_count` with the cover tests of `LocalCoverQ` at
`p = 2, 3, 11` (kernel `decide`). PARI's `ellrank` gives rank `2` for this curve.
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

theorem rank_le : Module.finrank ℤ W.toAffine.Point ≤ 2 := by
  have := two_pow_rank_add_two_le_count hW h12 h13 h23 (by norm_num) (by norm_num) hG T ?_
  · rw [cnt] at this
    have h16 : (16 : ℕ) = 2 ^ 4 := by norm_num
    rw [h16] at this
    have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 this
    omega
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

end BsdB.GenExample66

