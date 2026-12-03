import BsdExp.Conjectures
import BsdB.AltFormParity

/-!
# Conjectures: the rank parity and the parity of `V_p Ш` (X-29)

Same rules as `BsdExp/Conjectures.lean` (kept in a separate file only to avoid edit collisions
with parallel campaigns): each statement is a `def … : Prop` in `BsdExp.Conj`, used only as a
hypothesis, with its ledger ID from `bsd-research/assumptions-ledger.md`.

`Sel` stands for `V_p Sel_{p^∞}(W/ℚ)` and `kummer : ℚ_p ⊗ W(ℚ) → Sel` for the Kummer map, as in
`BsdExp.PadicRoute`; the quotient `Sel ⧸ range kummer` stands for `V_p Ш(W/ℚ)[p^∞]`, whose
dimension is `δ_p`, the corank of the divisible part of `Ш[p^∞]`.
-/

open TensorProduct

namespace BsdExp.Conj

/-- **[AS-54] The rank parity for one curve** (the per-curve form of `[AS-02]`): every entire
continuation of `L(W,s)` vanishes at `s = 1` to an order with the parity of the Mordell–Weil rank.
Strength: open in general (the parity conjecture; e.g. T. Dokchitser, arXiv:1009.5389, Theorem A:
it holds when `Ш(W/K(W[2]))` has finite `2`- and `3`-primary parts). A consequence of BSD;
implied by `[AS-02]` (`BsdExp.RankParity.rankParityAt_of_parity`). -/
def RankParityAt (W : WeierstrassCurve ℚ) : Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → (∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) →
    ∀ m : ℕ, analyticOrderAt f 1 = m → m % 2 = BSDTrackA.mwRank W % 2

/-- **[AS-55] `δ_p` is even**: `dim V_p Ш(W/ℚ)[p^∞]` is even. Equivalently `#Ш(W/ℚ)[p]` is a
square (Dokchitser, arXiv:1009.5389, §2). The reason (F-48 M1, L-25): the Cassels–Tate pairing on
`Ш[p^∞]/Ш_div` is alternating and non-degenerate, so the finite part is of type `A × A` and
contributes a square to `#Ш[p]`; that the finite part has square order alone would not suffice
(e.g. `ℤ/p²` has square order but `#(ℤ/p²)[p] = p`). This is the alternative hypothesis
"`#Ш[2]` is a square" of Ho–Stein's Theorem 1.5.
With the `p`-parity theorem `[AS-30]` it is equivalent to `[AS-54]`
(`BsdExp.RankParity.rankParityAt_iff_shaDivEven`). Strength: open (as hard as the rank parity);
implied by `[AS-14]`. -/
def ShaDivEven {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℚ) {Sel : Type*} [AddCommGroup Sel]
    [Module ℚ_[p] Sel] (kummer : ℚ_[p] ⊗[ℤ] W.toAffine.Point →ₗ[ℚ_[p]] Sel) : Prop :=
  Even (Module.finrank ℚ_[p] (Sel ⧸ LinearMap.range kummer))

/-- **[AS-56] `[hypothesis]` A non-degenerate skew `ℚ_p`-valued form on `V_p Ш(W/ℚ)[p^∞]`** (the
retry condition of principle 18 of `walls-map.md`, read on `V_p` rather than `T_p`). Our own
statement, not a published conjecture. As a bare existence statement it is *equivalent* to
`[AS-55]` (`BsdExp.RankParity.shaAltForm_iff_shaDivEven`, from
`BsdB.AltFormParity.exists_skew_nondegenerate_iff_even`): only a construction of the form can add
content. -/
def ShaAltForm {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℚ) {Sel : Type*} [AddCommGroup Sel]
    [Module ℚ_[p] Sel] (kummer : ℚ_[p] ⊗[ℤ] W.toAffine.Point →ₗ[ℚ_[p]] Sel) : Prop :=
  ∃ B : LinearMap.BilinForm ℚ_[p] (Sel ⧸ LinearMap.range kummer),
    BsdB.AltFormParity.IsSkew B ∧ B.Nondegenerate

end BsdExp.Conj
