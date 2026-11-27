import BsdB.ZhaoTransfer

/-!
# Interface for Track A: 2-adic valuations from periodicity alone

If `x ≠ 0` is a periodic point of `φ(x) = -i (x² - 1) / (2x)` (any period `n > 0`) in a field of
characteristic 0 (for example the normalised `x(z) = ℘(z)/c` with `x((1+i) z) = φ(x(z))`), then
for every set `S` of algebraic numbers containing `i` and `x`, the field `ℚ(S)` carries a
2-adic absolute value in which all of Birch–Swinnerton-Dyer's Lemma 5 valuations hold.  No
group law is needed.
-/

namespace BsdB.Zhao

variable {K L : Type*} [Field K] [Field L]

lemma periodic_two_mul {i x : K} {n : ℕ} (hper : (phi i)^[n] x = x) :
    (phi i)^[2 * n] x = x := by
  rw [two_mul, Function.iterate_add_apply, hper, hper]

/-- `v(℘') = 3/2`: if `y² = x³ - x` and `|x² - 1| = |2|`, `|x| = 1`, then `|2y|² = |2|³`. -/
lemma av_two_y (v : AbsoluteValue K ℝ) {x y : K} (hy : y ^ 2 = x ^ 3 - x) (hvx : v x = 1)
    (hsq : v (x ^ 2 - 1) = v 2) : v (2 * y) ^ 2 = v 2 ^ 3 := by
  have e : (2 * y) ^ 2 = 2 * 2 * x * (x ^ 2 - 1) := by linear_combination 4 * hy
  rw [← map_pow, e, map_mul, map_mul, map_mul, hvx, hsq]; ring

/-- **From a periodic point to the 2-adic valuations** (no group law needed). -/
theorem periodic_two_adic [CharZero L] {i : L} (hi : i ^ 2 = -1) {x : L} (hx0 : x ≠ 0)
    {n : ℕ} (hn : 0 < n) (hper : (phi i)^[n] x = x)
    (S : Set L) (hS : ∀ s ∈ S, IsAlgebraic ℚ s) (hiS : i ∈ S) (hxS : x ∈ S) :
    ∃ v : AbsoluteValue (IntermediateField.adjoin ℚ S) ℝ,
      (∀ a b, v (a + b) ≤ max (v a) (v b)) ∧ v 2 = 1 / 2 ∧
      let xK : IntermediateField.adjoin ℚ S := ⟨x, IntermediateField.subset_adjoin ℚ S hxS⟩
      let iK : IntermediateField.adjoin ℚ S := ⟨i, IntermediateField.subset_adjoin ℚ S hiS⟩
      v xK = 1 ∧ v (xK - iK) ^ 4 = v 2 ^ 3 ∧ v (xK + iK) ^ 4 = v 2 ^ 3 ∧
      v (xK - 1) ^ 2 = v 2 ∧ v (xK + 1) ^ 2 = v 2 ∧ v (xK ^ 2 - 1) = v 2 ∧
      v (xK ^ 2 + 1) ^ 2 = v 2 ^ 3 ∧ v (xK ^ 2 - 2 * xK - 1) ^ 4 = v 2 ^ 7 ∧
      v (xK ^ 2 + 2 * xK - 1) ^ 4 = v 2 ^ 7 := by
  obtain ⟨v, hv, hv2⟩ := exists_two_adic_av S hS
  refine ⟨v, hv, hv2, ?_⟩
  intro xK iK
  have h2 : v 2 < 1 := by rw [hv2]; norm_num
  let σ : IntermediateField.adjoin ℚ S →+* L := (IntermediateField.adjoin ℚ S).val
  have hσx : σ xK = x := rfl
  have hσi : σ iK = i := rfl
  have hiK : iK ^ 2 = -1 := σ.injective (by simp [hσi, hi])
  have hxK0 : xK ≠ 0 := fun h0 => hx0 (by rw [← hσx, h0, map_zero])
  have hperK : (phi iK)^[2 * n] xK = xK :=
    periodic_of_map σ (by rw [hσi, hσx]; exact periodic_two_mul hper)
  exact periodic_valuations v hv h2 hiK hxK0 hn hperK

/-- Periodic points are algebraic, so they can always be put into `S`. -/
example [CharZero L] {i x : L} (hi : i ^ 2 = -1) (hx0 : x ≠ 0) {n : ℕ} (hn : 0 < n)
    (hper : (phi i)^[n] x = x) : IsAlgebraic ℚ x := isAlgebraic_of_periodic hi hx0 hn hper

end BsdB.Zhao
