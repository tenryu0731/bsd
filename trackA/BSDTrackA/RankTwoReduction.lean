import BSDTrackA.Statement

/-!
# A109: rank two — BSD reduces to `ord ≤ 3` (i.e. `L''(1) ≠ 0`)

Abstract form of the reduction used for Zywina's infinite family of rank-two curves
(methods log A109).  Assume, for the completed `L`-function `f` of `W`,
* (GZK) if `ord_{s=1} f ≤ 1` then `ord = mwRank W` (Gross–Zagier–Kolyvagin), and
* (parity) `ord ≡ mwRank W (mod 2)` (Dokchitser's `p`-parity + Cassels–Tate).
If `mwRank W = 2`, then `ord ≤ 3` already gives `BSDRank W`.  Since `ord` is even and `≥ 2`,
`ord ≤ 3` is exactly `L''(W, 1) ≠ 0`.  Both inputs are theorems in the literature, stated
here as hypotheses (no new axioms).
-/

namespace BSDTrackA

theorem bsdRank_of_rank_two_of_order_le_three (W : WeierstrassCurve ℚ)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    (k : ℕ) (hk : analyticOrderAt f 1 = (k : ℕ∞))
    (hGZK : k ≤ 1 → k = mwRank W) (hpar : k % 2 = mwRank W % 2)
    (h2 : mwRank W = 2) (h3 : k ≤ 3) :
    BSDRank W := by
  refine ⟨f, hf, hL, ?_⟩
  rw [hk, h2]
  rw [h2] at hGZK hpar
  have : k = 2 := by
    rcases Nat.lt_or_ge k 2 with h | h
    · have := hGZK (by omega); omega
    · omega
  rw [this]

/-- Conversely, under the same hypotheses `BSDRank W` forces `ord = 2 ≤ 3`; so for rank-two
curves the rank part of BSD is equivalent to `ord ≤ 3`, i.e. to `L''(W,1) ≠ 0`. -/
theorem order_eq_two_of_rank_two (W : WeierstrassCurve ℚ) (f : ℂ → ℂ) (k : ℕ)
    (hk : analyticOrderAt f 1 = (k : ℕ∞)) (h2 : mwRank W = 2)
    (hB : analyticOrderAt f 1 = (mwRank W : ℕ∞)) : k = 2 := by
  rw [hk, h2] at hB; exact_mod_cast hB

end BSDTrackA
