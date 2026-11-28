import BSDTrackA.Statement
import BSDTrackA.BSD32
import BSDTrackA.BSD576
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Bridge to the `formal-conjectures` form of weak BSD

`google-deepmind/formal-conjectures` (file `FormalConjectures/Millennium/BSD.lean`, following
Dokchitser–Dokchitser 2010, Conjecture 2.1) states the rank part of BSD as: *there is a
meromorphic continuation `L` of the Hasse–Weil L-series (from `Re s > 3/2`) whose meromorphic
order at `s = 1` is the Mordell–Weil rank*.

Our `BSDRank` asks for an *entire* continuation and uses `analyticOrderAt`. It is the stronger
statement, and `weakBSDfc_of_bsdRank` shows it implies the `formal-conjectures` form, with the
same Hasse–Weil series `W.LSeries` (Mathlib) and the same rank `Module.finrank ℤ W(ℚ)`.
So every curve for which `BSDRank` is proved here (e.g. `bsdRank_E₃`, `bsdRank_E₃₆`) satisfies
the `formal-conjectures` statement verbatim (up to the name of the definition).
-/

open WeierstrassCurve

namespace BSDTrackA

/-- The rank part of BSD in the form used by `formal-conjectures` (`WeakBSD`): a meromorphic
continuation of `W.LSeries` from `Re s > 3/2` whose order at `1` is the Mordell–Weil rank. -/
def WeakBSDfc (W : WeierstrassCurve ℚ) : Prop :=
  ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = W.LSeries s) ∧
    meromorphicOrderAt L 1 = (Module.finrank ℤ W.toAffine.Point : WithTop ℤ)

/-- `BSDRank` (entire continuation, analytic order) implies the `formal-conjectures` form. -/
theorem weakBSDfc_of_bsdRank {W : WeierstrassCurve ℚ} (h : BSDRank W) : WeakBSDfc W := by
  obtain ⟨f, hd, hL, ho⟩ := h
  refine ⟨f, ⟨fun x => (hd.analyticAt x).meromorphicAt, hL⟩, ?_⟩
  rw [(hd.analyticAt 1).meromorphicOrderAt_eq, ho]
  simp [mwRank]

/-- `y² = x³ − x` (conductor 32, rank 0) satisfies the `formal-conjectures` weak BSD. -/
theorem weakBSDfc_E₃ : WeakBSDfc BsdB.E₃ := weakBSDfc_of_bsdRank bsdRank_E₃

/-- `y² = x³ − 36x` (conductor 576, rank 1) satisfies the `formal-conjectures` weak BSD. -/
theorem weakBSDfc_E₃₆ : WeakBSDfc BsdB.E₃₆ := weakBSDfc_of_bsdRank bsdRank_E₃₆

end BSDTrackA
