import BSDTrackA.MordellWeil
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic

/-!
# The statement of the (weak) Birch and Swinnerton-Dyer conjecture

* `mwRank W` is the Mordell–Weil rank of `W(ℚ)`, i.e. `Module.finrank ℤ W(ℚ)`. Since `W(ℚ)` is
  finitely generated (`mordellWeil_rat`, proved), this is the rank of `W(ℚ) ≅ ℤ^r ⊕ W(ℚ)_tors`.
* `WeierstrassCurve.LSeries` is Mathlib's Hasse–Weil L-series `∑ aₙ n^{-s}`, built from the local
  Euler factors at all primes (good, split/nonsplit multiplicative, additive reduction); it
  converges for `Re s > 3/2`.
* `BSDRank W` says: the L-series has an entire continuation `f`, and the order of vanishing of
  `f` at `s = 1` equals the Mordell–Weil rank.

Remarks on faithfulness.
* An entire continuation is unique (identity theorem), so the analytic rank in `BSDRank` is
  well defined; its existence is the modularity theorem (Wiles, Taylor–Wiles, BCDT), which is
  *not* formalised here and is part of the statement, not an assumption.
* `analyticOrderAt` takes values in `ℕ∞`; it is `⊤` only when `f` vanishes identically near `1`.
* This is the rank part of BSD only. The full BSD formula additionally needs the regulator,
  real period, Tate–Shafarevich group and Tamagawa numbers, which are not yet in Mathlib.
-/

open WeierstrassCurve

namespace BSDTrackA

/-- The Mordell–Weil rank of an elliptic curve over `ℚ`. -/
noncomputable def mwRank (W : WeierstrassCurve ℚ) : ℕ :=
  Module.finrank ℤ W.toAffine.Point

/-- **The rank part of the Birch and Swinnerton-Dyer conjecture** for `W/ℚ`. -/
def BSDRank (W : WeierstrassCurve ℚ) : Prop :=
  ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) ∧
    analyticOrderAt f 1 = (mwRank W : ℕ∞)

/-- **The (weak) Birch and Swinnerton-Dyer conjecture**: the rank part holds for every elliptic
curve over `ℚ`. (Open problem; stated, not proved.) -/
def BSDConjecture : Prop :=
  ∀ (W : WeierstrassCurve ℚ), W.IsElliptic → BSDRank W

/-- Sanity check: for elliptic curves, the Mordell–Weil group is a finitely generated `ℤ`-module,
so `mwRank` is the genuine rank (`W(ℚ) ≅ ℤ^(mwRank W) ⊕ torsion`). -/
theorem moduleFinite_point (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    Module.Finite ℤ W.toAffine.Point :=
  Module.Finite.iff_addGroup_fg.2 (mordellWeil_rat W)

end BSDTrackA
