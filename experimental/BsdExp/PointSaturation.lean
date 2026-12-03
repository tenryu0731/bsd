import BsdExp.Witnesses
import BsdExp.RemainingForm

/-!
# X-44: the saturation of a Kolyvagin-type structure theorem on the rank remainder

X-43 (`BsdExp.NonDetEffect`) showed that a hypothesis on the *position* of the Kummer map acts on
the rank part of BSD only through its saturation (a dimension condition). X-44
(`bsd-research/review/X-44-point-saturation.md`, project files) tabulates the known conjectures
and theorems that *make points or classes* (Heegner points, Kolyvagin's conjecture, Perrin-Riou's
conjectures, Stark–Heegner points, elliptic Stark) by their saturation. One row is not of the form
"`rank ≥` number of points made" but a formula for the Selmer dimension in terms of a Galois-side
order: Kolyvagin's structure theorem (Kolyvagin 1991; Kim arXiv:2203.12161; Burungale–Castella–
Grossi–Skinner arXiv:2312.09301), which, when the Kolyvagin system is nonzero, gives
`corank Sel_{p^∞}(E/K)^± = ν + 1` with `ν` the Kolyvagin vanishing order (over `K`; memory-based
in this file, see the review for the exact statements).

This file records, on the abstract Selmer side of `RemainingForm` (over `ℚ`, an abstraction of the
`±`-part over `K`; **not** a formalisation of Kolyvagin's theorem), what such a shape buys:

* `KolyvaginShape p Sel ν`: `dim Sel = ν + 1`, for a natural number `ν` given from outside.
  `exists_kolyvaginShape_iff`: its saturation over `ν` is only `Sel ≠ 0`.
* `OrderLink W ν`: `L(W,s)` has an entire continuation with `ord_{s=1} = ν + 1`.
  `selmerRankBSD_iff_orderLink`: under the shape, the link is **exactly** the Selmer-corank form
  `[AS-46]` (`W2-ϱ`); no `W2-ord`, main conjecture or Schneider conjecture is involved.
* `bsdRank_iff_sha_of_orderLink`: shape and link leave exactly `O1_p` (`[AS-14]`).
* `orderLink_iff_selmerNoJordan` (`[AS-12]`, `[AS-15]`): given `W2-ord`, shape and link are
  equivalent to `Sch^Sel` (`[AS-28]`); so the link removes the `Sch^Sel` term of the remainder
  and nothing else.
* `kolyvagin_remaining_world`: in the world of excess `k ≥ 1` (`Witnesses.remaining_world`,
  abstract data, conditional on `ord_∞ = rank + k`), the shape and the link hold with
  `ν = rank + k - 1` together with the known inputs, `[AS-12]`, `[AS-13]`, `[AS-28]` and `W2-ord`,
  while `O1_p` and `BSDRank W` fail (a relative non-implication, F-40 M6).
-/

open Module TensorProduct

namespace BsdExp.PointSaturation

/-- **The shape of a Kolyvagin-type structure theorem**: the Selmer space has dimension `ν + 1`,
where `ν` is a natural number defined on the Galois side (for Kolyvagin's theorem, the vanishing
order of the Heegner point Kolyvagin system). `ν` is a parameter: nothing ties it to `L(W,s)`. -/
def KolyvaginShape (p : ℕ) [Fact p.Prime] (Sel : Type*) [AddCommGroup Sel] [Module ℚ_[p] Sel]
    (ν : ℕ) : Prop :=
  finrank ℚ_[p] Sel = ν + 1

/-- **The link of the Galois-side order to the analytic order**: `L(W,s)` has an entire
continuation whose order of vanishing at `s = 1` is `ν + 1` (the Heegner analogue of
`ord_∞ = ϱ`, H-15). -/
def OrderLink (W : WeierstrassCurve ℚ) (ν : ℕ) : Prop :=
  ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) ∧
    analyticOrderAt f 1 = ((ν + 1 : ℕ) : ℕ∞)

section Shape

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℚ}

/-- **The saturation of the shape is `Sel ≠ 0`**: as a statement about the Selmer space alone,
"`dim Sel = ν + 1` for some `ν`" says only `0 < dim Sel`. -/
theorem exists_kolyvaginShape_iff (Sel : Type*) [AddCommGroup Sel] [Module ℚ_[p] Sel] :
    (∃ ν, KolyvaginShape p Sel ν) ↔ 0 < finrank ℚ_[p] Sel := by
  unfold KolyvaginShape
  constructor
  · rintro ⟨ν, h⟩
    omega
  · intro h
    exact ⟨finrank ℚ_[p] Sel - 1, by omega⟩

/-- **Under the shape, the link is the Selmer-corank form `[AS-46]`** (`W2-ϱ`). -/
theorem selmerRankBSD_iff_orderLink {Sel : Type*} [AddCommGroup Sel] [Module ℚ_[p] Sel] {ν : ℕ}
    (hK : KolyvaginShape p Sel ν) :
    Conj.SelmerRankBSD p W Sel ↔ OrderLink W ν := by
  unfold KolyvaginShape at hK
  unfold Conj.SelmerRankBSD OrderLink
  rw [hK]

/-- **Shape and link leave exactly `O1_p`**: `BSDRank W ⇔ [AS-14]`. -/
theorem bsdRank_iff_sha_of_orderLink (S : RemainingForm.SelmerSide W p) {ν : ℕ}
    (hK : KolyvaginShape p S.Sel ν) (hL : OrderLink W ν) :
    BSDTrackA.BSDRank W ↔ Conj.ShaPrimaryFinite W S.kummer :=
  RemainingForm.bsdRank_iff_sha_of_selmerRankBSD S ((selmerRankBSD_iff_orderLink hK).2 hL)

end Shape

section Iwasawa

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℚ}
  {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
  {T : Module.End ℚ_[p] V} {charSeries Lp : PowerSeries ℤ_[p]}
  {height : LinearMap.BilinForm ℚ_[p] (ℚ_[p] ⊗[ℤ] W.toAffine.Point)}

/-- **Given `W2-ord`, the link is `Sch^Sel`**: with the known inputs, `[AS-12]` and `W2-ord`
`[AS-15]`, and the shape `dim Sel = ν + 1`, the link `ord_∞ = ν + 1` is equivalent to the
Selmer-form Schneider conjecture `[AS-28]`. So among the terms of the remainder
`Sch^Sel ∧ O1_p` (L-21), the link removes `Sch^Sel` only. -/
theorem orderLink_iff_selmerNoJordan (S : RemainingForm.SelmerSide W p)
    (hI : PadicRoute.IwasawaInputs W p T charSeries S.kummer height)
    (hIMC : Conj.IMC charSeries Lp) (hW2 : Conj.W2Ord W Lp) {ν : ℕ}
    (hK : KolyvaginShape p S.Sel ν) :
    OrderLink W ν ↔ Conj.SelmerNoJordan T :=
  (selmerRankBSD_iff_orderLink hK).symm.trans
    (RemainingForm.selmerRankBSD_iff_selmerNoJordan S hI hIMC hW2)

end Iwasawa

/-- **X-44, the link does not give `O1_p`**: in the world of excess `k ≥ 1`
(`Witnesses.remaining_world`; abstract data, conditional on a continuation of order `rank + k`,
which BSD predicts never exists), the shape and the link hold with `ν = rank + k - 1`, together
with the known inputs, `[AS-12]`, `[AS-13]`, `[AS-28]` and `W2-ord`, while `O1_p` and `BSDRank W`
fail. -/
theorem kolyvagin_remaining_world {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (hp : p ≠ 2) {k : ℕ} (hk : 1 ≤ k) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    (hm : analyticOrderAt f 1 = ((BSDTrackA.mwRank W + k : ℕ) : ℕ∞)) :
    KolyvaginShape p (Witnesses.SelW p W k) (BSDTrackA.mwRank W + k - 1) ∧
      OrderLink W (BSDTrackA.mwRank W + k - 1) ∧
      PadicRoute.IwasawaInputs W p (0 : Module.End ℚ_[p] (Witnesses.SelW p W k))
        (Witnesses.charW p W k) (Witnesses.selmerSideW p W k).kummer (Witnesses.heightW p W k) ∧
      Conj.IMC (Witnesses.charW p W k) (Witnesses.charW p W k) ∧
      Conj.Schneider W (Witnesses.heightW p W k) ∧
      Conj.SelmerNoJordan (0 : Module.End ℚ_[p] (Witnesses.SelW p W k)) ∧
      Conj.W2Ord W (Witnesses.charW p W k) ∧
      ¬ Conj.ShaPrimaryFinite W (Witnesses.selmerSideW p W k).kummer ∧
      ¬ BSDTrackA.BSDRank W := by
  obtain ⟨hI, hIMC, hSch, hJ, -, hW2, -, -, hSha, hB⟩ :=
    Witnesses.remaining_world p W hp hk hf hL hm
  have hn : BSDTrackA.mwRank W + k - 1 + 1 = BSDTrackA.mwRank W + k := by omega
  refine ⟨?_, ⟨f, hf, hL, by rw [hm, hn]⟩, hI, hIMC, hSch, hJ, hW2, hSha, hB⟩
  unfold KolyvaginShape
  rw [Witnesses.finrank_selW, hn]

end BsdExp.PointSaturation
