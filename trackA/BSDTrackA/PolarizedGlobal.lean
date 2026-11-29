import BSDTrackA.ConditionalGlobal
import BsdB.Polarization

/-!
# A105: any-rank conditional BSD from a *polarized* global realization

Combines Track B's polarization lemma (B140/B142, `BsdB.Polarization`) with the statement
`BSDRank`.  If there is a finite-dimensional real space `V` with an endomorphism `φ` and a
bilinear form `B` such that

* `φ` is a `B`-similitude with multiplier `c = μ²` (functional-equation symmetry),
* `B` is positive on the central eigenspace (the rôle of the Néron–Tate height),
* the order of `L(W, s)` at `s = 1` is the multiplicity of `μ` in `charpoly φ`, and
* the central eigenspace has dimension `mwRank W`,

then `BSDRank W` holds.  Compared with `bsdRank_of_global_realization`, the anisotropic
Bockstein hypothesis is replaced by positivity, which the Néron–Tate height supplies for free;
the remaining open input is the existence of `(V, φ, B)` with the stated order (methods log
A98–A103: only the complex-vs-`p`-adic comparison is missing).
-/

open Module

namespace BSDTrackA

theorem bsdRank_of_positive_realization (W : WeierstrassCurve ℚ)
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V) (φ : Module.End ℝ V) (c μ : ℝ) (hμ : μ ≠ 0)
    (hc : μ * μ = c) (hsim : ∀ x y, B (φ x) (φ y) = c * B x y)
    (hpos : ∀ y, φ y = μ • y → y ≠ 0 → 0 < B y y)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    (hord : analyticOrderAt f 1 = (φ.charpoly.rootMultiplicity μ : ℕ∞))
    (hker : finrank ℝ (φ.eigenspace μ) = mwRank W) :
    BSDRank W := by
  have h := BsdB.Polarization.rank_eq_ord_of_positive B φ c μ hμ hc hsim hpos
  exact ⟨f, hf, hL, by rw [hord, ← h, hker]⟩

/-- Self-adjoint, non-degenerate variant (Hecke operators under a Rosati-type involution). -/
theorem bsdRank_of_selfAdjoint_realization (W : WeierstrassCurve ℚ)
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (φ : Module.End K V) (μ : K)
    (hsa : ∀ x y, B ((φ - μ • (1 : Module.End K V)) x) y =
      B x ((φ - μ • (1 : Module.End K V)) y))
    (hnd : ∀ y, (φ - μ • (1 : Module.End K V)) y = 0 →
      (∀ z, (φ - μ • (1 : Module.End K V)) z = 0 → B y z = 0) → y = 0)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    (hord : analyticOrderAt f 1 = (φ.charpoly.rootMultiplicity μ : ℕ∞))
    (hker : finrank K (φ.eigenspace μ) = mwRank W) :
    BSDRank W := by
  have h := BsdB.Polarization.rank_eq_ord_of_selfAdjoint_nondeg B φ μ hsa hnd
  exact ⟨f, hf, hL, by rw [hord, ← h, hker]⟩

end BSDTrackA
