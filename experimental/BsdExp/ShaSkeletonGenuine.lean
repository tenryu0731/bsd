import BsdExp.ShaSkeleton
import BSDTrackA.Sha.Torsion

/-!
# K-01: the skeleton on the genuine `Ш(E/ℚ)` (T-01's `WeierstrassCurve.Affine.tateShafarevich`)

T-01 (PR #280) brought into the main line a genuine Tate–Shafarevich group
`E.tateShafarevich` (continuous Galois cohomology classes locally trivial at every place, from
Left to Solve / open-math-agents) and the theorem that it is torsion. This file instantiates the
abstract group of `BsdExp.ShaSkeleton.ShaModel` with it, so that the conclusion of the skeleton is
`Finite E.tateShafarevich` for the genuine group. The prime layers stay abstract: the two link
hypotheses say that the layer's `c_p` and `t_p` are the corank and the exponent of the order of
the `p`-primary part of the genuine group.

* `genuineModel`: the `ShaModel` with `A = Ш(E/ℚ)`.
* `finite_tateShafarevich_of_slack_exact`: the skeleton (main-conjecture form) for the genuine
  `Ш(E/ℚ)`.
* `E389`: the curve 389a1, `y² + y = x³ + x² − 2x` (Cremona; `Δ = 389`, `E389_Δ`), and
  `finite_tateShafarevich_389`: ladder rung L1 as a premise-carrying statement (rank `r = 2`).
-/

open AddCommGroup

namespace BsdExp.ShaSkeleton

/-- The skeleton's model with `A` the genuine `Ш(E/ℚ)`. The torsion field is T-01's
`tateShafarevich_isOfFinAddOrder` (a theorem). -/
noncomputable def genuineModel (E : WeierstrassCurve.Affine ℚ) (r : ℕ) (S0 : Finset ℕ)
    (layer : ℕ → PrimeLayer r)
    (link_finite : ∀ p, p.Prime → p ∉ S0 →
      (Finite (primaryComponent E.tateShafarevich p) ↔ (layer p).c = 0))
    (link_card : ∀ p, p.Prime → p ∉ S0 → (layer p).c = 0 →
      Nat.card (primaryComponent E.tateShafarevich p) = p ^ (layer p).t) : ShaModel r where
  A := E.tateShafarevich
  torsion := fun x => E.tateShafarevich_isOfFinAddOrder x
  S0 := S0
  layer := layer
  link_finite := link_finite
  link_card := link_card

/-- **The skeleton for the genuine `Ш(E/ℚ)`.** `[AS-14]` at the excluded primes, `[AS-65]` at
every other prime, `[AS-12]` outside `S0` and `[AS-67]` outside a finite set ⇒ `Ш(E/ℚ)` is
finite. -/
theorem finite_tateShafarevich_of_slack_exact (E : WeierstrassCurve.Affine ℚ) (r : ℕ)
    (S0 : Finset ℕ) (layer : ℕ → PrimeLayer r)
    (link_finite : ∀ p, p.Prime → p ∉ S0 →
      (Finite (primaryComponent E.tateShafarevich p) ↔ (layer p).c = 0))
    (link_card : ∀ p, p.Prime → p ∉ S0 → (layer p).c = 0 →
      Nat.card (primaryComponent E.tateShafarevich p) = p ^ (layer p).t)
    (hS0 : ∀ p ∈ S0, p.Prime → Conj.ShaPrimaryFin E.tateShafarevich p)
    (hslack : ∀ p, p.Prime → p ∉ S0 → Conj.PadicRankSlack r (layer p).ordL)
    (hI : ∀ p, p.Prime → p ∉ S0 →
      Conj.IMCLayer (layer p).ordC (layer p).ordL (layer p).vC (layer p).vL)
    (Ex : Set ℕ) (hEx : Ex.Finite)
    (hexact : ∀ p, p.Prime → p ∉ S0 → p ∉ Ex →
      Conj.ExactLeadingTerm r (layer p).ordL (layer p).vL (layer p).vReg) :
    Finite E.tateShafarevich :=
  (genuineModel E r S0 layer link_finite link_card).shaFinite_of_slack_exact hS0 hslack hI Ex hEx
    hexact

/-- The curve **389a1**: `y² + y = x³ + x² − 2x` (Cremona's tables; Mordell–Weil rank `2`,
analytic rank `2`). -/
def E389 : WeierstrassCurve ℚ := ⟨0, 1, 1, -2, 0⟩

/-- The discriminant of 389a1 is `389` (a check of the coefficients against the label). -/
theorem E389_Δ : E389.Δ = 389 := by
  simp only [E389, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

/-- **Ladder rung L1 as a premise-carrying statement**: `Ш(389a1/ℚ)` is finite, given the prime
layers (rank `2`) of `E389` and the premises `[AS-14]` (excluded primes), `[AS-65]`, `[AS-12]`,
`[AS-67]` (cofinitely). The open content is `[AS-67]` at all but finitely many primes, which is
`Ш[p^∞] = 0 ∧ Sch_p` there (`ShaModel.exact_cofinite_of_finite`). -/
theorem finite_tateShafarevich_389 (S0 : Finset ℕ) (layer : ℕ → PrimeLayer 2)
    (link_finite : ∀ p, p.Prime → p ∉ S0 →
      (Finite (primaryComponent (WeierstrassCurve.Affine.tateShafarevich E389) p) ↔
        (layer p).c = 0))
    (link_card : ∀ p, p.Prime → p ∉ S0 → (layer p).c = 0 →
      Nat.card (primaryComponent (WeierstrassCurve.Affine.tateShafarevich E389) p) =
        p ^ (layer p).t)
    (hS0 : ∀ p ∈ S0, p.Prime →
      Conj.ShaPrimaryFin (WeierstrassCurve.Affine.tateShafarevich E389) p)
    (hslack : ∀ p, p.Prime → p ∉ S0 → Conj.PadicRankSlack 2 (layer p).ordL)
    (hI : ∀ p, p.Prime → p ∉ S0 →
      Conj.IMCLayer (layer p).ordC (layer p).ordL (layer p).vC (layer p).vL)
    (Ex : Set ℕ) (hEx : Ex.Finite)
    (hexact : ∀ p, p.Prime → p ∉ S0 → p ∉ Ex →
      Conj.ExactLeadingTerm 2 (layer p).ordL (layer p).vL (layer p).vReg) :
    Finite (WeierstrassCurve.Affine.tateShafarevich E389) :=
  finite_tateShafarevich_of_slack_exact E389 2 S0 layer link_finite link_card hS0 hslack hI Ex
    hEx hexact

end BsdExp.ShaSkeleton
