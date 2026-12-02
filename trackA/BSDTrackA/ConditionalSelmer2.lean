import BSDTrackA.ConditionalRank
import BsdB.Selmer2

/-!
# Conditional rank-`r` BSD from a 2-Selmer bound (full rational 2-torsion)

For `W/ℚ` with all 2-torsion rational (`W : y² = (x−e₁)(x−e₂)(x−e₃)`), Track B's
`BsdB.Selmer.two_pow_rank_add_two_le` gives `2^(rank+2) ≤ #Sel⁽²⁾(W/ℚ)` with the standard local
conditions at every prime and at `ℝ`. Combining it with `bsdRank_of_selmer_bound`:

if the L-series continues to an entire function vanishing to order exactly `r` at `1`, `W(ℚ)`
has `r` independent points, and `#Sel⁽²⁾(W/ℚ) ≤ 2^(r+2)`, then `BSDRank W`.

Here the Selmer hypothesis is a finite, checkable statement about a concretely defined group,
not a restatement of `rank ≤ r`. It fails exactly when `Ш(W/ℚ)[2] ≠ 0` or the rank exceeds `r`.

For curves whose `2`-torsion is not all rational, see `ConditionalSelmer2General`
(`bsdRank_of_selmer2Stoll_bound`, L-18), which uses Stoll's 2-Selmer group of the étale algebra.
-/

open WeierstrassCurve WeierstrassCurve.Affine

namespace BSDTrackA

theorem bsdRank_of_selmer2_bound (W : WeierstrassCurve ℚ) [W.IsElliptic] {e₁ e₂ e₃ : ℚ}
    (h : IsRoots W e₁ e₂ e₃) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) (r : ℕ)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    (hord : analyticOrderAt f 1 = (r : ℕ∞))
    (hpts : ∃ P : Fin r → W.toAffine.Point, LinearIndependent ℤ P)
    (hsel : Nat.card (BsdB.Selmer.selmer2 h h₁₂ h₁₃ h₂₃) ≤ 2 ^ (r + 2)) :
    BSDRank W := by
  have : Module.Finite ℤ W.toAffine.Point := moduleFinite_point W
  have hle : mwRank W ≤ r := by
    have h1 := BsdB.Selmer.two_pow_rank_add_two_le h h₁₂ h₁₃ h₂₃
    have := (Nat.pow_le_pow_iff_right (le_refl 2)).1 (h1.trans hsel)
    simp only [mwRank]; omega
  have hge : r ≤ mwRank W := by
    obtain ⟨P, hP⟩ := hpts
    simpa [mwRank] using hP.fintype_card_le_finrank
  exact ⟨f, hf, hL, by rw [hord, le_antisymm hle hge]⟩

end BSDTrackA
