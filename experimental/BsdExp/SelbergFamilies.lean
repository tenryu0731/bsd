import BsdExp.ConjecturesSelberg

/-!
# Self-dual families in the Selberg class do not move `L(E, s)` (X-09)

**Assuming [AS-20] unique factorisation and [AS-21] finiteness of primitives of bounded
conductor** (both consequences of the automorphy conjecture for the Selberg class; [AS-20] also
of Selberg's orthogonality conjecture), every regular continuous family `τ ↦ F_τ` of self-dual
elements of the Selberg class (`F̄_τ = F_τ`), over a preconnected parameter space, keeps a
self-dual primitive `q` occurring at the centre with odd multiplicity at one parameter as a
factor `q(s)` (unshifted) at every parameter. Taking `q = L(E, s + 1/2)` (self-dual, primitive;
recalled), the family's central order is `ord L(E) + (rest)` throughout
(`BsdB.SelbergPin.centralOrder_split`): the deformation never moves `L(E, s)` itself. The only
self-dual continuous motion is that of pairs `q(s + i t) q̄(s - i t)` (the Eisenstein type of
B-19 K2, closed by principles 20/30).

This makes the retry condition of principle 8 (b) / 37 (7) (after B-19 K1, K2) empty modulo
[AS-20] ∧ [AS-21]. It does not touch any wall: both conjectures are independent of BSD as far as
is known (principle 22).

What is *not* in Lean: that the data are the Selberg class (`SelbergData`), and the analytic
regularity `RegularFamily.type_closed` (desk argument, log/X.md X141). The models
`BsdB.SelbergPin.pin_fails_without_finiteness` and `pin_fails_without_uniqueness` show that
neither hypothesis can be dropped from the abstract statement.
-/

namespace BsdExp.SelbergFamilies

open BsdB.SelbergPin

/-- **Assuming [AS-20] and [AS-21]**: along a regular continuous family of self-dual elements of
the Selberg class over a preconnected space, a self-dual primitive at the centre with odd
multiplicity at `τ₀` stays at the centre for every `τ`. -/
theorem pinned_of_selberg (D : SelbergData) (hUF : Conj.SelbergUniqueFactorization D)
    (hfin : Conj.SelbergPrimitiveFiniteness D) {T : Type*} [TopologicalSpace T]
    [PreconnectedSpace T] (fam : RegularFamily D T) (hsd : ∀ τ, D.conj (fam.F τ) = fam.F τ)
    (q : D.P) (hq : D.dual q = q) (τ₀ : T)
    (hodd : (fam.fac τ₀).countP (fun x => x.1 = q ∧ x.2 = 0) % 2 = 1) (τ : T) :
    (q, 0) ∈ fam.fac τ :=
  pinned_of_injective_finite D hUF hfin fam hsd q hq τ₀ hodd τ

/-- **Assuming [AS-20] and [AS-21]**: the central order of the family (the sum of the central
orders `ord : D.P × ℝ → ℕ` of its factors) is `ord q + ord(rest)` at every parameter, i.e. the
family sees the centred factor `q` only as a constant summand. -/
theorem centralOrder_pinned_of_selberg (D : SelbergData)
    (hUF : Conj.SelbergUniqueFactorization D) (hfin : Conj.SelbergPrimitiveFiniteness D)
    {T : Type*} [TopologicalSpace T] [PreconnectedSpace T] (fam : RegularFamily D T)
    (hsd : ∀ τ, D.conj (fam.F τ) = fam.F τ) (q : D.P) (hq : D.dual q = q) (τ₀ : T)
    (hodd : (fam.fac τ₀).countP (fun x => x.1 = q ∧ x.2 = 0) % 2 = 1)
    (ord : D.P × ℝ → ℕ) (τ : T) :
    ((fam.fac τ).map ord).sum = ord (q, 0) + (((fam.fac τ).erase (q, 0)).map ord).sum :=
  centralOrder_split ord (fam.fac τ) q (pinned_of_selberg D hUF hfin fam hsd q hq τ₀ hodd τ)

end BsdExp.SelbergFamilies
