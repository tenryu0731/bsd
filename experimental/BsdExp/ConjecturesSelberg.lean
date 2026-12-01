import BsdB.SelbergPin

/-!
# Conjectures on the Selberg class (X-09)

Same rules as `BsdExp/Conjectures.lean` (kept in a separate file only to avoid edit collisions
with parallel campaigns): each conjecture is a `def … : Prop` in `BsdExp.Conj`, used only as a
hypothesis, with its ledger ID from `bsd-research/assumptions-ledger.md`.

Both are stated for abstract data `D : BsdB.SelbergPin.SelbergData` standing for the Selberg
class (Mathlib has no Selberg class). Lean does not check that `D` is the real Selberg class; the
known properties it is required to have are the fields of `SelbergData`.
-/

namespace BsdExp.Conj

/-- **[AS-25] Unique factorisation in the Selberg class**: every element is a product of
shifted normalised primitive functions `P(s + i t)` in exactly one way (as a multiset of pairs
`(P, t)`). Consequence of Selberg's orthogonality conjecture (Conrey–Ghosh, Duke Math. J. 72
(1993), Prop. 4.4, which assumes Selberg's conjectures; checked against the arXiv version
math/9204217). Also a consequence of the automorphy conjecture for the Selberg class (every
primitive is `L(s, π)` for a cuspidal `π` of some `GL_n(𝔸_ℚ)`) via the Jacquet–Shalika
classification of isobaric representations (recalled from memory). Writing the factorisation
with normalised primitives (`θ_P = 0`) costs nothing: the internal shift changes by `d_P · t`
under `s ↦ s + i t`. Strength: open (existence of a factorisation is known, Conrey–Ghosh
Cor. 3.3; uniqueness is not). -/
def SelbergUniqueFactorization (D : BsdB.SelbergPin.SelbergData) : Prop :=
  Function.Injective D.realize

/-- **[AS-26] Finiteness of primitives of bounded conductor**: for every `B` only finitely many
normalised primitive functions have (integer part of the) analytic conductor at the centre
`≤ B`. Consequence of the automorphy conjecture for the Selberg class together with the
finiteness of cuspidal automorphic representations of `GL_n(𝔸_ℚ)` of bounded analytic conductor
(Harish-Chandra's finiteness theorem; Brumley–Milićević, arXiv:1805.00633, prove an asymptotic
count, `n ≥ 3` under a spherical assumption; recalled from memory and the abstract). Not a named
conjecture by itself. Strength: open. -/
def SelbergPrimitiveFiniteness (D : BsdB.SelbergPin.SelbergData) : Prop :=
  ∀ B : ℕ, {p : D.P | D.cond p ≤ B}.Finite

end BsdExp.Conj
