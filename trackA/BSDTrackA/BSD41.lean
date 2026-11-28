import BSDTrackA.BSDFamilyNeg
import BsdB.Rank41

/-!
# A rank-2 curve: BSD for `y² = x³ - 41² x` is equivalent to `ord_{s=1} L = 2`

Track B proves `rank E₄₁(ℚ) = 2` with no analytic input (`BsdB.Rank41.rank_eq_two`, a complete
2-descent with `#Sel⁽²⁾ = 16`). Track A proves the entire continuation `Ln 41` and the functional
equation (`ECN_analytic`). Together, the rank part of BSD for this rank-2 curve becomes exactly one
analytic statement about its explicitly constructed L-function: the order of vanishing at `s = 1`
is `2`.

That statement needs `L(E₄₁, 1) = 0`, which the functional equation does not force (root number
`+1`), and `L''(E₄₁, 1) ≠ 0`. The second is a numerical certificate of the kind used in
`FamilyNum*.lean`. The first is an exact vanishing, which no finite-precision computation can
certify. That is the obstruction recorded in methods-log A43.
-/

open WeierstrassCurve

namespace BSDTrackA

open Family

/-- **BSD (rank part) for `y² = x³ - 41² x` ⇔ `ord_{s=1} L(E₄₁, s) = 2`.** -/
theorem bsdRank_ECN41_iff :
    BSDRank (BsdB.ECN 41) ↔
      analyticOrderAt (Ln 41 BsdB.Rank41.sq41 BsdB.Rank41.odd41) 1 = 2 := by
  rw [bsdRank_ECN_iff_order BsdB.Rank41.sq41 BsdB.Rank41.odd41]
  have : mwRank (BsdB.ECN 41) = 2 := BsdB.Rank41.rank_eq_two
  rw [this]
  rfl

end BSDTrackA
