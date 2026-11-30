import BSDTrackA.Statement

/-!
# Conjectures used as hypotheses in the experimental zone

Every unproven statement that an experimental theorem relies on is stated here once, as a
`def … : Prop` in the namespace `BsdExp.Conj`, and is used **only as a hypothesis** of a theorem
(`theorem foo (hX : Conj.X) : …`). Declaring it as an `axiom` is forbidden here as everywhere
else; `tools/AxiomScan.lean` scans this library too.

Each definition carries its ledger ID (`[AS-nn]`) from `bsd-research/assumptions-ledger.md`
(project files), which records the source of the statement, its strength
(known but not formalised / open / BSD-hard) and the experimental theorems that use it.

Rules (see `experimental/README.md`):
* State the conjecture as in the literature, with a reference in the docstring. A statement of
  our own (a working hypothesis, not a published conjecture) is marked `[hypothesis]`.
* Use Mathlib's definitions and the main-line ones (`BSDTrackA.mwRank`, `BSDTrackA.BSDRank`).
  Do not weaken or reshape a conjecture to make it easier to use.
-/

open WeierstrassCurve

namespace BsdExp.Conj

/-- **[AS-01] The (weak) BSD conjecture, rank part**, exactly the main-line statement
`BSDTrackA.BSDConjecture`: for every elliptic curve over `ℚ`, the L-series has an entire
continuation whose order of vanishing at `s = 1` is the Mordell–Weil rank. Strength: BSD itself.
Used to record consequences of BSD (`BSD ⇒ X`) and as the target of `X ⇒ BSD` statements. -/
def BSD : Prop := BSDTrackA.BSDConjecture

/-- **[AS-02] The parity conjecture (analytic form)**: for every elliptic curve `W/ℚ` there is an
entire continuation `f` of the L-series whose order of vanishing at `s = 1` is finite and has the
same parity as the Mordell–Weil rank. (With the functional equation, the parity of the analytic
rank is given by the root number, so this is the usual `(-1)^rank = w(E)`; see Dokchitser–
Dokchitser, Ann. of Math. 172 (2010), where it is proved for Selmer ranks, not for the rank.)
Strength: open in general (it would follow from finiteness of `Ш[p^∞]`). -/
def Parity : Prop :=
  ∀ (W : WeierstrassCurve ℚ), W.IsElliptic →
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) ∧
      ∃ n : ℕ, analyticOrderAt f 1 = (n : ℕ∞) ∧ n % 2 = BSDTrackA.mwRank W % 2

end BsdExp.Conj
