import BSDTrackA.BSD41Num

/-!
# The rank part of BSD for the rank-2 curve `E₄₁ : y² = x³ - 41² x`, from Tunnell's formula

* Track B: `rank E₄₁(ℚ) = 2` (unconditional).
* Track A: `L''(E₄₁, 1) ≠ 0` in the form `∫_{1}^{∞} (log x)² Re G > 0` (rational certificate,
  `integral_hG2_pos_41`); together with the root number `+1` this gives
  `ord_{s=1} L = 2 ⇔ L(E₄₁, 1) = 0`.
* The only analytic input not proved here is the exact vanishing `L(E₄₁, 1) = 0`. Tunnell's
  formula `L(E_n, 1) = c · (A(n) - 2B(n))²` (Tunnell 1983, via Waldspurger) gives it from
  `A(41) = 32 = 2 B(41)`. It enters only as the hypothesis `TunnellConverse`.

**Theorems.**
* `bsdRank_ECN41_iff_L_one`: `BSDRank E₄₁ ↔ L(E₄₁, 1) = 0` (unconditional).
* `bsdRank_ECN41_of_tunnell`: `TunnellConverse → BSDRank E₄₁`.
-/

open WeierstrassCurve

namespace BSDTrackA

open Family BsdB.Rank41

/-- `L(E₄₁, 1) = 0` forces `ord_{s=1} L(E₄₁, s) = 2`. -/
theorem analyticOrderAt_Ln41_of_vanishing (h0 : Ln 41 sq41 odd41 1 = 0) :
    analyticOrderAt (Ln 41 sq41 odd41) 1 = 2 :=
  analyticOrderAt_Ln_eq_two sq41 odd41 εn_41 h0 (integral_hG2_pos_41 sq41 odd41)

/-- **BSD (rank part) for the rank-2 curve `y² = x³ - 41²x` is equivalent to `L(E₄₁, 1) = 0`.** -/
theorem bsdRank_ECN41_iff_L_one : BSDRank (BsdB.ECN 41) ↔ Ln 41 sq41 odd41 1 = 0 := by
  rw [bsdRank_ECN41_iff]
  constructor
  · intro h
    exact (eq_zero_of_two_le_order (differentiable_Ln sq41 odd41) h.ge).1
  · exact analyticOrderAt_Ln41_of_vanishing

/-- **Tunnell's formula ⇒ BSD (rank part) for the rank-2 curve `y² = x³ - 41²x`:
`ord_{s=1} L(E₄₁, s) = 2 = rank E₄₁(ℚ)`.** -/
theorem bsdRank_ECN41_of_tunnell (hT : TunnellConverse) : BSDRank (BsdB.ECN 41) :=
  bsdRank_ECN41_iff_L_one.2 <|
    hT 41 sq41 odd41 (by rw [tunnellA_41, tunnellB_41]) _ (differentiable_Ln sq41 odd41)
      (fun s hs ↦ (LSeries_ECN_eq_Ln sq41 odd41 hs).symm)

end BSDTrackA
