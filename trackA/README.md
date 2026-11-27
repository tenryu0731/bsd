# Track A — conventional route

Goal: build toward BSD in Lean 4 + Mathlib along the established path
(Mordell–Weil → L-functions → Gross–Zagier/Kolyvagin/Euler systems/Iwasawa theory).

## Proved (no `sorry`, axioms = `propext`, `Classical.choice`, `Quot.sound`)

| Theorem | Statement |
|---|---|
| `BSDTrackA.mordellWeil` | For `W : WeierstrassCurve ℚ` with `a₁ = a₃ = 0` and `x³+a₂x²+a₄x+a₆ = (x-e₁)(x-e₂)(x-e₃)`, `eᵢ ∈ ℚ` distinct: `AddGroup.FG W.toAffine.Point` (**Mordell–Weil for elliptic curves over ℚ with full rational 2-torsion**). |
| `BSDTrackA.finiteIndex_two` | Weak Mordell–Weil for the same curves: `2·W(ℚ)` has finite index in `W(ℚ)`. |
| `BSDTrackA.deltaPt_add`, `ker_descentHom_le` | Complete 2-descent over any field with `2 ≠ 0`: `δₑ` is a homomorphism to `Fˣ/(Fˣ)²`, and `ker (δ_{e₁}, δ_{e₂}) ⊆ 2·W(F)` (explicit halving formula). |

Ingredients from Mathlib (2a7a1fb): Weierstrass curves and the group law, naive height,
approximate parallelogram law, Northcott property for number fields, `AddCommGroup.fg_of_descent'`.

## Files
- `BSDTrackA/SqClass.lean` — `Fˣ/(Fˣ)²`.
- `BSDTrackA/TwoDescent.lean` — algebraic 2-descent (any field, `2 ≠ 0`).
- `BSDTrackA/RatDescent.lean` — `p`-adic finiteness of the image over `ℚ`, weak MW, MW.
- `BSDTrackA/Examples.lean` — `y² = x³ - x`.
- `AxiomCheck.lean` — `#print axioms`.

## Next
1. Finiteness of the 2-Selmer-type group `K(S,2)` for number fields (class group + unit theorem).
2. Weak MW over number fields for full 2-torsion; then **Mordell–Weil for every E/ℚ** via the
   splitting field of the 2-division polynomial (subgroup of a f.g. abelian group is f.g.).
3. Rank, L-function statement of BSD on top of `WeierstrassCurve.LFunction`.
