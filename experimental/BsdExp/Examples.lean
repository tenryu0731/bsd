import BsdExp.Conjectures

/-!
# Template for an experimental theorem

The shape every experimental result follows: the conjectures it needs appear as explicit
hypotheses (`hBSD : Conj.BSD`), so the dependence is visible in the type and can be traced when a
conjecture is later proved (then substitute the proof and move the result to the main line).

Register each published experimental theorem in `tools/experimental-targets.txt` with the
conjectures it assumes; the axiom audit checks that each listed conjecture occurs in a hypothesis.
-/

namespace BsdExp

/-- **BSD (rank part) implies the parity conjecture.** Template for the format; the implication
itself is immediate (if the order of vanishing equals the rank, the parities agree).
Assumes: [AS-01] `Conj.BSD`. -/
theorem parity_of_bsd (hBSD : Conj.BSD) : Conj.Parity := by
  have h : BSDTrackA.BSDConjecture := hBSD
  unfold Conj.Parity
  intro W hW
  have hW' : BSDTrackA.BSDRank W := h W hW
  unfold BSDTrackA.BSDRank at hW'
  obtain ⟨f, hf, hfL, hord⟩ := hW'
  exact ⟨f, hf, hfL, BSDTrackA.mwRank W, hord, rfl⟩

end BsdExp
