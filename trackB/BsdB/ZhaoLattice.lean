import BsdB.ZhaoPeriodic
import BSDTrackA.ZhaoMulI

/-!
# 2-adic valuations of the normalised `℘`-values at odd division points of `ℤ[i]`

Joins Track A's `BSDTrackA.ZhaoW.xw_periodic` (the normalised Weierstrass value
`xw z = ℘[Lg] z / cc` at an odd division point is a periodic point of `φ`) with Track B's
`periodic_two_adic`.  Result: for odd `Δ` and `z` with `Δ z ∈ Lg`, `z ∉ Lg`, the value `xw z` is
algebraic, and for every set `S` of algebraic numbers containing `I` and `xw z`, the field
`ℚ(S)` carries a 2-adic absolute value in which `xw z` has all of Birch–Swinnerton-Dyer's
Lemma 5 valuations (`v₂(℘) = 0`, `v₂(℘ ∓ i) = 3/4`, `v₂(℘ ∓ 1) = 1/2`, …).
-/

namespace BsdB.Zhao

open Complex BSDTrackA.ZhaoW

lemma phiI_eq_phi : phiI = phi I := rfl

lemma I_sq' : (I : ℂ) ^ 2 = -1 := Complex.I_sq

theorem xw_isAlgebraic {Δ : ℕ} (hΔ : Odd Δ) {z : ℂ} (hz : (Δ : ℂ) * z ∈ Lg.lattice)
    (hz0 : z ∉ Lg.lattice) : IsAlgebraic ℚ (xw z) := by
  obtain ⟨hx0, hn, hper⟩ := xw_periodic hΔ hz hz0
  exact isAlgebraic_of_periodic I_sq' hx0 hn hper

/-- **2-adic valuations of `℘` at odd division points of the lattice `ℤ[i]`.** -/
theorem xw_two_adic {Δ : ℕ} (hΔ : Odd Δ) {z : ℂ} (hz : (Δ : ℂ) * z ∈ Lg.lattice)
    (hz0 : z ∉ Lg.lattice) (S : Set ℂ) (hS : ∀ s ∈ S, IsAlgebraic ℚ s) (hIS : I ∈ S)
    (hxS : xw z ∈ S) :
    ∃ v : AbsoluteValue (IntermediateField.adjoin ℚ S) ℝ,
      (∀ a b, v (a + b) ≤ max (v a) (v b)) ∧ v 2 = 1 / 2 ∧
      let xK : IntermediateField.adjoin ℚ S := ⟨xw z, IntermediateField.subset_adjoin ℚ S hxS⟩
      let iK : IntermediateField.adjoin ℚ S := ⟨I, IntermediateField.subset_adjoin ℚ S hIS⟩
      v xK = 1 ∧ v (xK - iK) ^ 4 = v 2 ^ 3 ∧ v (xK + iK) ^ 4 = v 2 ^ 3 ∧
      v (xK - 1) ^ 2 = v 2 ∧ v (xK + 1) ^ 2 = v 2 ∧ v (xK ^ 2 - 1) = v 2 ∧
      v (xK ^ 2 + 1) ^ 2 = v 2 ^ 3 ∧ v (xK ^ 2 - 2 * xK - 1) ^ 4 = v 2 ^ 7 ∧
      v (xK ^ 2 + 2 * xK - 1) ^ 4 = v 2 ^ 7 := by
  obtain ⟨hx0, hn, hper⟩ := xw_periodic hΔ hz hz0
  exact periodic_two_adic I_sq' hx0 hn hper S hS hIS hxS

end BsdB.Zhao
