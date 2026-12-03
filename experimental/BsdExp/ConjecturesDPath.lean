import Mathlib
import BSDTrackA.Statement
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.PowerSeries.Order

/-!
# The `D_p`-valued route at a good ordinary prime: `[AS-62]`, `[AS-63]` (X-31)

Ledger entries of `bsd-research/assumptions-ledger.md` registered by X-31 (ticket
`review/S-62-tickets.md` §2), from H-36 (`review/H-36-dpath.md`). As everywhere in the
experimental zone they are definitions used as hypotheses (never `axiom`s), stated on abstract
data: `Lp` is the Mazur–Swinnerton-Dyer `p`-adic `L`-function (the `α`-coordinate, `α` the unit
root), `ordLβ` the order at `T = 0` of the critical-slope `p`-adic `L`-function `L_β` (the
`β`-coordinate of the `D_p`-valued `L`-function `Col(loc_p z_Kato)`), `ordCharα`, `ordCharβ` the
orders at `T = 0` of the two coordinates of the `D_p`-valued characteristic series.

* `[AS-62]` `W2OrdD` — `W2-ord^D` (H-36 §4).
* `[AS-63]` `DMainConjOrder` — the order part of the `D_p`-valued main conjecture at a good
  ordinary prime (both coordinates).

The third version of `W2`, `W2-ϱ` (`ord_∞ = r_p`, `r_p = corank Sel_{p^∞}(E/ℚ)`), is the existing
`[AS-46]` `BsdExp.Conj.SelmerRankBSD`; no new definition. The Kurihara order `ϱ := ord(δ̃)`
(Kim arXiv:2505.09121 §1, X-13) equals `r_p` only under the hypotheses of Kim's Main Theorem I
(`p ≥ 3`, big image, `δ̃ ≢ 0`; F-52 M4).
-/

namespace BsdExp.Conj

/-- **[AS-62] `W2-ord^D`** (H-36): `L(W,s)` has an entire continuation whose order at `s = 1` is
`min(ord_{T=0} L_α, ord_{T=0} L_β)`, the order at `T = 0` of the `D_p`-valued `p`-adic
`L`-function at a good ordinary, non-CM prime (`L_α = Lp`, `ord L_β = ordLβ`). Not a published
conjecture (our formulation, H-36). Strength: BSD-hard: modulo the known inputs, `[AS-63]`,
Leopoldt_G `[AS-32]` and `[AS-14]` it is equivalent to `BSDTrackA.BSDRank W`
(`BsdExp.W2Versions.bsdRank_iff_of_w2OrdD`). Known when `ord_∞ = 0` (interpolation at both
coordinates) and, for `ord_∞ = 1`, under the hypotheses of Büyükboduk–Pollack–Sasaki
arXiv:1811.08216 Thm 1.1.6 and Cor. 1.1.2 (H-36 §3; the `≤` direction needs one of the two
eigen-heights of the Heegner point to be nonzero, which is their Thm 1.1.6). -/
def W2OrdD {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℚ) (Lp : PowerSeries ℤ_[p])
    (ordLβ : ℕ∞) : Prop :=
  ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) ∧
    analyticOrderAt f 1 = min Lp.order ordLβ

/-- **[AS-63] The order part of the `D_p`-valued main conjecture at a good ordinary prime**: each
coordinate of the `D_p`-valued `p`-adic `L`-function vanishes at `T = 0` to the order of the
corresponding coordinate of the `D_p`-valued characteristic series:
`ord L_α = ord f^α` and `ord L_β = ord f^β`. The `α`-part is the order consequence of the
cyclotomic main conjecture `[AS-12]` (`BsdExp.W2Versions.dMainConjOrder_of_imc`). The `β`-part has
two inputs: (i) the critical-slope `L_β` (Pollack–Stevens) is the `β`-coordinate of the
`D_p`-valued `L`-function, up to a nonzero constant and Euler factors: Benois–Büyükboduk
arXiv:2008.12536 Thm A (ii)(c), non-`θ`-critical, running hypothesis `p ≥ 5` (F-52 M2; BPS
arXiv:1811.08216 cites it); (ii) Kato's main conjecture in Perrin-Riou's `D_p`-valued form,
equivalent to `[AS-12]` at a good ordinary prime (recalled from memory: Kato, Astérisque 295
(2004) §17; not checked against the original). The lower bound `ordCharβ ≥ r_p` is not part of
this entry (it is `W2Versions.DPathInputs.lowerβ`, Perrin-Riou 1993 Prop. 3.4.5). Strength:
known in the range of `[AS-12]` for the `α`-part; the `β`-part needs `p ≥ 5` and rests on the
recalled equivalence (ii). -/
def DMainConjOrder (ordCharα ordCharβ ordLα ordLβ : ℕ∞) : Prop :=
  ordLα = ordCharα ∧ ordLβ = ordCharβ

end BsdExp.Conj
