/-
The definitions `HasMeromorphicContinuation` and `WeakBSD` in the namespace
`BSDTrackA.FormalConjectures` below are copied verbatim (only the namespace and these comments
differ) from google-deepmind/formal-conjectures,
  FormalConjectures/Wikipedia/HasseWeil.lean (namespace `HasseWeil`; main, sha256 90d8e027…,
    fetched 2026-11-30, re-fetched 2026-12-01 with the same sha256)
  FormalConjectures/Millennium/BSD.lean      (namespace `WeierstrassCurve.Affine.NumberField`;
    commit 9097e2f, sha256 f0920e84…, re-fetched from main 2026-12-01 with the same sha256)
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except
in compliance with the License. You may obtain a copy of the License at
    https://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software distributed under the License
is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express
or implied. See the License for the specific language governing permissions and limitations under
the License.
The rest of this file is original to this repository.
-/
import BSDTrackA.WeakBSDBridge
import BSDTrackA.BSD64
import BSDTrackA.FamilyPos
import BSDTrackA.FamilyPosEven
import BSDTrackA.FamilyNum11
import BSDTrackA.FamilyNum19
import BSDTrackA.FamilyNum43
import BSDTrackA.FamilyNum59
import BSDTrackA.FamilyNum67
import BSDTrackA.FamilyNum83
import BSDTrackA.FamilyNumE5
import BSDTrackA.FamilyNumE13
import BSDTrackA.FamilyNumE29
import BSDTrackA.FamilyNumE37
import BSDTrackA.FamilyNumE53
import BSDTrackA.FamilyNumE61
import BSDTrackA.BSD41Vanish
import Mathlib.Analysis.Meromorphic.RCLike

/-!
# Comparison with the `formal-conjectures` statement of weak BSD

The reference Lean statement of the Clay problem is `WeierstrassCurve.Affine.Rat.weakBSD` in
`google-deepmind/formal-conjectures` (file `FormalConjectures/Millennium/BSD.lean`), whose type is
`NumberField.WeakBSD E` for `E : Affine ℚ` elliptic; `WeakBSD` uses
`HasseWeil.HasMeromorphicContinuation` from `FormalConjectures/Wikipedia/HasseWeil.lean`. We copy its two definitions verbatim (namespace `BSDTrackA.FormalConjectures`; the
underlying Mathlib definitions `WeierstrassCurve.LSeries`, `LFunction`, `meromorphicOrderAt` are
textually identical between their Mathlib `0df444a` and ours `2a7a1fb`, checked by `diff`;
unchanged from `2a7a1fb` to our current pin `5dc1db3`, checked by `diff` in L-18).

Results.
* `weakBSD_iff_weakBSDfc`: the verbatim copy agrees with the earlier transcription `WeakBSDfc`.
* `bsdRank_iff`: our target `BSDRank W` is **equivalent** to
  "`W.LSeries` has an entire continuation (Hasse–Weil, analytic form)" **and** `WeakBSD W`.
  So `BSDRank` is not a weakening: it is exactly `WeakBSD` plus the analytic Hasse–Weil
  conjecture for `W` (known over `ℚ` by modularity, not formalised; `formal-conjectures` states it
  separately as `HasseWeil.exists_hasAnalyticContinuation_rat`).
* `weakBSD_of_bsdConjecture`: our global target `BSDConjecture` implies the Clay statement
  `∀ E : Affine ℚ, E.IsElliptic → WeakBSD E`, i.e. the exact type of
  `WeierstrassCurve.Affine.Rat.weakBSD`.
* `weakBSD_E₃`, …: every curve for which `BSDRank` is proved here satisfies `WeakBSD`.
-/

open WeierstrassCurve Filter Topology

namespace BSDTrackA

namespace FormalConjectures

section NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The $L$-series of `E` has the meromorphic continuation `L`: `L` is meromorphic on
$\mathbb{C}$ and agrees with `E.LSeries` on $\operatorname{Re} s > 3/2$, where the series
converges absolutely. (Verbatim from `formal-conjectures`, `HasseWeil.HasMeromorphicContinuation`.)
-/
def HasMeromorphicContinuation (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

variable [DecidableEq K] (E : Affine K)

/-- The **weak Birch and Swinnerton-Dyer conjecture** for a number field `K` (verbatim from
`formal-conjectures`, `WeierstrassCurve.Affine.NumberField.WeakBSD`). -/
def WeakBSD : Prop :=
  ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point

end NumberField

end FormalConjectures

open FormalConjectures

/-- The verbatim copy agrees with the transcription `WeakBSDfc` of `WeakBSDBridge.lean`. -/
theorem weakBSD_iff_weakBSDfc (W : WeierstrassCurve ℚ) : WeakBSD W.toAffine ↔ WeakBSDfc W :=
  Iff.rfl

/-- Two meromorphic continuations of `W.LSeries` from `Re s > 3/2` agree on a punctured
neighbourhood of every point (identity theorem). -/
theorem continuation_eventuallyEq {K : Type*} [Field K] [NumberField K] {W : WeierstrassCurve K}
    {L L' : ℂ → ℂ} (hL : HasMeromorphicContinuation W L) (hL' : HasMeromorphicContinuation W L')
    (x : ℂ) : L =ᶠ[𝓝[≠] x] L' := by
  have h2 : meromorphicOrderAt (L - L') 2 = ⊤ := meromorphicOrderAt_eq_top_iff.2 <|
    Filter.eventually_of_mem (nhdsWithin_le_nhds <| (Complex.isOpen_re_gt (3 / 2)).mem_nhds
      (by norm_num)) fun s hs ↦ sub_eq_zero.2 ((hL.2 s hs).trans (hL'.2 s hs).symm)
  have key : meromorphicOrderAt (L - L') x = ⊤ := not_not.1 fun hx ↦
    (hL.1.sub hL'.1).exists_meromorphicOrderAt_ne_top_iff_forall.1 ⟨x, hx⟩ 2 h2
  exact (meromorphicOrderAt_eq_top_iff.1 key).mono fun s hs ↦ sub_eq_zero.1 hs

/-- `BSDRank` implies the `formal-conjectures` `WeakBSD`. -/
theorem weakBSD_of_bsdRank {W : WeierstrassCurve ℚ} (h : BSDRank W) : WeakBSD W.toAffine :=
  weakBSDfc_of_bsdRank h

/-- **`BSDRank` = `WeakBSD` + analytic continuation.** Our target statement is equivalent to the
conjunction of the analytic Hasse–Weil conjecture for `W` and the `formal-conjectures` weak BSD. -/
theorem bsdRank_iff (W : WeierstrassCurve ℚ) :
    BSDRank W ↔ (∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) ∧
      WeakBSD W.toAffine := by
  refine ⟨fun h ↦ ⟨?_, weakBSD_of_bsdRank h⟩, ?_⟩
  · obtain ⟨f, hf, hL, -⟩ := h
    exact ⟨f, hf, hL⟩
  · rintro ⟨⟨f, hf, hfL⟩, L, hL, hord⟩
    refine ⟨f, hf, hfL, ?_⟩
    have hfM : HasMeromorphicContinuation W f := ⟨fun x ↦ (hf.analyticAt x).meromorphicAt, hfL⟩
    have h' := (hf.analyticAt 1).meromorphicOrderAt_eq
    rw [meromorphicOrderAt_congr (continuation_eventuallyEq hfM hL 1), hord] at h'
    have h'' : (mwRank W : ℕ∞).map (Nat.cast : ℕ → ℤ) =
        (Module.finrank ℤ W.toAffine.Point : WithTop ℤ) := by simp [mwRank]
    exact WithTop.map_injective Nat.cast_injective (h'.symm.trans h''.symm)

/-- **The global target implies the Clay statement.** `BSDConjecture` (our `BSDRank` for every
elliptic curve over `ℚ`) implies the type of `formal-conjectures`'
`WeierstrassCurve.Affine.Rat.weakBSD`. -/
theorem weakBSD_of_bsdConjecture (h : BSDConjecture) (E : Affine ℚ) [E.IsElliptic] :
    WeakBSD E :=
  weakBSD_of_bsdRank (h E inferInstance)

/-! ### Curves for which the Clay statement is proved here -/

theorem weakBSD_E₃ : WeakBSD BsdB.E₃.toAffine := weakBSD_of_bsdRank bsdRank_E₃
theorem weakBSD_E₁ : WeakBSD BsdB.E₁.toAffine := weakBSD_of_bsdRank bsdRank_E₁
theorem weakBSD_E₂ : WeakBSD BsdB.E₂.toAffine := weakBSD_of_bsdRank bsdRank_E₂
theorem weakBSD_E₃₆ : WeakBSD BsdB.E₃₆.toAffine := weakBSD_of_bsdRank bsdRank_E₃₆
theorem weakBSD_ECN_3 : WeakBSD (BsdB.ECN 3).toAffine := weakBSD_of_bsdRank bsdRank_ECN_three
theorem weakBSD_ECN_11 : WeakBSD (BsdB.ECN 11).toAffine := weakBSD_of_bsdRank bsdRank_ECN_eleven
theorem weakBSD_ECN_19 : WeakBSD (BsdB.ECN 19).toAffine := weakBSD_of_bsdRank bsdRank_ECN_19
theorem weakBSD_ECN_43 : WeakBSD (BsdB.ECN 43).toAffine := weakBSD_of_bsdRank bsdRank_ECN_43
theorem weakBSD_ECN_59 : WeakBSD (BsdB.ECN 59).toAffine := weakBSD_of_bsdRank bsdRank_ECN_59
theorem weakBSD_ECN_67 : WeakBSD (BsdB.ECN 67).toAffine := weakBSD_of_bsdRank bsdRank_ECN_67
theorem weakBSD_ECN_83 : WeakBSD (BsdB.ECN 83).toAffine := weakBSD_of_bsdRank bsdRank_ECN_83
theorem weakBSD_ECN_10 : WeakBSD (BsdB.ECN (2 * 5)).toAffine := weakBSD_of_bsdRank bsdRank_ECN_10
theorem weakBSD_ECN_26 : WeakBSD (BsdB.ECN (2 * 13)).toAffine :=
  weakBSD_of_bsdRank bsdRank_ECN_26
theorem weakBSD_ECN_58 : WeakBSD (BsdB.ECN (2 * 29)).toAffine :=
  weakBSD_of_bsdRank bsdRank_ECN_58
theorem weakBSD_ECN_74 : WeakBSD (BsdB.ECN (2 * 37)).toAffine :=
  weakBSD_of_bsdRank bsdRank_ECN_74
theorem weakBSD_ECN_106 : WeakBSD (BsdB.ECN (2 * 53)).toAffine :=
  weakBSD_of_bsdRank bsdRank_ECN_106
theorem weakBSD_ECN_122 : WeakBSD (BsdB.ECN (2 * 61)).toAffine :=
  weakBSD_of_bsdRank bsdRank_ECN_122
/-- The rank-2 curve `y² = x³ - 41²x` (unconditional, `bsdRank_ECN_41`). -/
theorem weakBSD_ECN_41 : WeakBSD (BsdB.ECN 41).toAffine := weakBSD_of_bsdRank bsdRank_ECN_41

end BSDTrackA
