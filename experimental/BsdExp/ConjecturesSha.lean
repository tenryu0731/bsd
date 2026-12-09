import Mathlib.GroupTheory.Torsion
import Mathlib.Data.ENat.Basic

/-!
# Premises of the `Ш`-finiteness skeleton `[AS-65]`–`[AS-67]` (K-01)

Ledger entries of `bsd-research/assumptions-ledger.md` registered by campaign K-01 (ticket
`review/R1-round-tickets.md`, track K). As everywhere in the experimental zone they are
definitions used as hypotheses (never `axiom`s). They are stated on abstract numerical data of
one prime `p` (Mathlib has no Selmer group, Iwasawa module or `p`-adic `L`-function):

* `r` — the Mordell–Weil rank of `E(ℚ)` (`r = 2` for 389a1 and Banwait's curves);
* `ordL : ℕ∞` — `ord_{T=0} L_p(E,T)` (Mazur–Tate–Teitelbaum; for supersingular `p` the signed or
  `D_p`-valued analogue);
* `vL : ℕ` — the `p`-adic valuation of the leading coefficient of `L_p` at `T = 0`, normalised by
  the Euler factor `(1 - 1/α)^2`, Tamagawa numbers and torsion (Banwait's `c̃₂(p)` for `r = 2`);
* `vReg : ℕ` — the valuation of the normalised `p`-adic regulator `Reg_p / p^r`.

The skeleton itself (`BsdExp.ShaSkeleton`) bundles the known theorems of Iwasawa theory at `p` as
fields of a structure; these are the *open* inputs.
-/

namespace BsdExp.Conj

/-- **[AS-65] `p`-adic analytic rank with slack one**: `ord_{T=0} L_p ≤ r + 1`.
This is the rank part of the `p`-adic BSD conjecture of Mazur–Tate–Teitelbaum (`ord L_p = r`,
`[AS-16]` upper half) weakened by one. Strength: open for general `(E, p)`; for a given `(E, p)`
it is checked by exhibiting a nonzero coefficient of `T^j`, `j ≤ r + 1`, in `L_p` (Stein–Wuthrich,
Math. Comp. 82 (2013), recalled from memory). With Kato, control and the `p`-parity theorem it
gives `Ш[p^∞]` finite (`BsdExp.ShaSkeleton.PrimeLayer.c_eq_zero_of_slack`); unlike
`ord L_p = r` it does not force the `p`-adic regulator to be non-degenerate
(`BsdExp.ShaSkeleton.slack_not_reg_world`). -/
def PadicRankSlack (r : ℕ) (ordL : ℕ∞) : Prop := ordL ≤ ((r + 1 : ℕ) : ℕ∞)

/-- **[AS-66] Banwait's unit condition at `p`**: `ord_{T=0} L_p = r` and the normalised leading
coefficient is a `p`-adic unit. For `r = 2` this is `c̃₂(p) ∈ ℤ_p^×` of Banwait,
arXiv:2609.08431, Definition 3.2 / Theorem A (Theorem 3.8) (split `p ∉ S` for the CM curves; Lean
`FinShaRank2.prop_consequence` takes it as the hypothesis `hc2`). Strength: open as a statement
about all `p`; for a given `p` it is a finite computation (Banwait's scan to `p < 30000`, and
arXiv:2611.38422 for `y² = x³ + 39x`). Its cofinite form (all but finitely many `p`) is expected
to be **false** (heuristic: `v_p(Reg_p/p^2) > 0` with probability about `1/p` and `Σ 1/p = ∞`;
ticket R-01, not verified) — so it is a working route only prime by prime. -/
def UnitLeadingTerm (r : ℕ) (ordL : ℕ∞) (vL : ℕ) : Prop := ordL = (r : ℕ∞) ∧ vL = 0

/-- **[AS-67] Exact leading term with trivial `Ш[p^∞]`**: `ord_{T=0} L_p = r` and
`v_p(L_p^*) = v_p(Reg_p / p^r)`. With `Ш[p^∞]` finite and `Reg_p ≠ 0` the `p`-adic BSD leading
term formula (Perrin-Riou, Schneider; with the main conjecture) reads `v_p(L_p^*) = t + v_p(Reg_p/p^r)`
with `#Ш[p^∞] = p^t`; so this is that formula with `t = 0`. Strength: open; under the known
layers it is equivalent at `p` to `Ш[p^∞] = 0 ∧ Sch_p`
(`BsdExp.ShaSkeleton.PrimeLayer.exact_iff`). -/
def ExactLeadingTerm (r : ℕ) (ordL : ℕ∞) (vL vReg : ℕ) : Prop :=
  ordL = (r : ℕ∞) ∧ vL = vReg

/-- **`[AS-12]` at one prime, numerical shadow**: the integral main conjecture
`char_Λ(X_∞) = (L_p)` in `Λ` gives equal orders at `T = 0` and equal valuations of the leading
coefficients. Kato (one divisibility, `[AS-11]`) and Skinner–Urban (the other, `[AS-27]`); the
integral form needs the large-image hypothesis, so it holds at all but finitely many good
ordinary `p` of a non-CM curve (Serre) — for CM curves Rubin's main conjecture at split `p`.
Strength: known theorem in that range, not formalised. -/
def IMCLayer (ordC ordL : ℕ∞) (vC vL : ℕ) : Prop := ordC = ordL ∧ vC = vL

/-- **`[AS-14]`, integral form**: the `p`-primary component of the abstract group `A` standing
for `Ш(E/ℚ)` is finite. Strength: open in rank `≥ 2` for general `p`; known for specific
`(E, p)` (Stein–Wuthrich; Banwait for split `p` with `c̃₂(p)` a unit). Used for the finitely
many excluded primes of the skeleton. -/
def ShaPrimaryFin (A : Type*) [AddCommGroup A] (p : ℕ) : Prop :=
  Finite (AddCommGroup.primaryComponent A p)

end BsdExp.Conj
