import BSDTrackA.Statement
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic

/-!
# X-02: the axioms of a *central realization* (a virtual structure for any-rank BSD)

A **central realization** of an elliptic curve `W/ℚ` is the minimal list of properties that a
hypothetical new object (an "`O2`-type characteristic-zero Frobenius", a "`W2`-type
intermediary", …) would have to supply at the centre `s = 1` for the rank part of BSD to follow.
It consists of a finite-dimensional real vector space `V` with

* an endomorphism `Θ` (the "Frobenius" / generator of the flow) and a central eigenvalue `μ ≠ 0`;
* a bilinear form `B` (the polarization);
* an additive map `cl : W(ℚ) → V` (the cycle class of rational points);

subject to the axioms of `IsCentralRealization`:

* `(Det)`  `ord_{s=1} f = ` algebraic multiplicity of `μ` in `charpoly Θ`
  (a determinant / trace formula, localized at the centre);
* `(Sim)`  `B (Θ x) (Θ y) = μ² · B x y` (the functional-equation symmetry);
* `(Cl)`   every `cl P` is a `μ`-eigenvector (points are "Frobenius-fixed");
* `(Inj)`  `cl ⊗ ℝ` is injective: `rank W(ℚ) ≤ dim span (cl W(ℚ))`;
* `(Ht)`   `B` is positive on `span (cl W(ℚ))`.

`(Inj)` and `(Ht)` both follow from height compatibility `B (cl P) (cl Q) = ĥ(P, Q)` together with
the (known, not formalised) positive-definiteness of the Néron–Tate height on `W(ℚ) ⊗ ℝ`; they
are stated separately because Mathlib has no canonical height. Positivity is required on the image
of `cl` only (necessary condition N6 of `bsd-research/walls-map.md`), not on the whole eigenspace
as in the main-line `BSDTrackA.bsdRank_of_positive_realization`.

The remaining axiom, kept separate, is

* `(Surj)` `ClSurj`: `span (cl W(ℚ)) = ker (Θ - μ)` (the finiteness engine; in the function-field
  analogue it is the Tate conjecture, equivalently finiteness of `Ш[ℓ^∞]`).

Results (`BsdExp/VirtualRealization.lean`): `(Det)+(Cl)+(Inj)` give `rank ≤ ord`; given all of
`IsCentralRealization`, `(Surj) ↔ ord = rank`; and conversely `BSDRank W` produces a realization
(a trivial model), so the existence of a realization is *equivalent* to BSD (log X103–X105).
-/

open Module WeierstrassCurve

namespace BsdExp.Virtual

/-- The axioms `(Det) (Sim) (Cl) (Inj) (Ht)` of a **central realization** of `W` on `V`, for a
given function `f` (in use: the entire continuation of `L(W, s)`). See the module docstring. -/
structure IsCentralRealization (W : WeierstrassCurve ℚ) {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] (f : ℂ → ℂ) (Θ : Module.End ℝ V)
    (B : LinearMap.BilinForm ℝ V) (μ : ℝ) (cl : W.toAffine.Point →+ V) : Prop where
  /-- `(Det)`: the order at the centre is the algebraic multiplicity of `μ`. -/
  det : analyticOrderAt f 1 = (Θ.charpoly.rootMultiplicity μ : ℕ∞)
  /-- The central eigenvalue is nonzero. -/
  center : μ ≠ 0
  /-- `(Sim)`: `Θ` is a `B`-similitude with multiplier `μ²`. -/
  sim : ∀ x y, B (Θ x) (Θ y) = (μ * μ) * B x y
  /-- `(Cl)`: rational points land in the central eigenspace. -/
  cl_central : ∀ P, Θ (cl P) = μ • cl P
  /-- `(Inj)`: `cl ⊗ ℝ` is injective (the reverse inequality is automatic,
  `BsdExp.Virtual.finrank_span_range_le`). -/
  cl_inj : BSDTrackA.mwRank W ≤ finrank ℝ (Submodule.span ℝ (Set.range cl))
  /-- `(Ht)`: `B` is positive on the span of the image of `cl` (the Néron–Tate height). -/
  ht_pos : ∀ y ∈ Submodule.span ℝ (Set.range cl), y ≠ 0 → 0 < B y y

/-- `(Surj)`: the image of the cycle class spans the whole central eigenspace. -/
def ClSurj {M V : Type*} [AddCommGroup M] [AddCommGroup V] [Module ℝ V] (Θ : Module.End ℝ V)
    (μ : ℝ) (cl : M →+ V) : Prop :=
  Submodule.span ℝ (Set.range cl) = Θ.eigenspace μ

end BsdExp.Virtual
