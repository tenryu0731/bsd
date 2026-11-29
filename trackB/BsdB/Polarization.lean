import BsdB.OrdRank
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Basic.Real.Basic

/-!
# B140: polarization ⇒ no Jordan block at the centre ⇒ rank = order

Abstract form of Tate's function-field argument (Poincaré duality + Hodge index on `NS`), and of
"Kähler ⇒ formal" (the `dd^c` lemma): let `B` be a bilinear form for which `φ` is a similitude
with multiplier `c` (`B (φ x) (φ y) = c · B x y`), and let `μ` be a *central* eigenvalue,
`μ² = c` (the centre of the functional equation).  If `B` is anisotropic on the `μ`-eigenspace,
then `φ` has no Jordan block at `μ`, hence (`OrdRank.geom_eq_alg_iff_semisimple`)

  `dim (μ-eigenspace) = multiplicity of μ in charpoly φ`.

Over `ℝ`, anisotropy is implied by positivity — the rôle the Néron–Tate height would play if
`E(ℚ) ⊗ ℝ` were the central eigenspace of such a `(V, φ, B)`.  (Methods log B140.)
-/

namespace BsdB.Polarization

open Module

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- Central eigenvectors of a similitude are `B`-orthogonal to `im (φ - μ)`. -/
theorem orth_range (B : LinearMap.BilinForm K M) (φ : Module.End K M) (c μ : K) (hμ : μ ≠ 0)
    (hc : μ * μ = c) (hsim : ∀ x y, B (φ x) (φ y) = c * B x y) (x y : M) (hy : φ y = μ • y) :
    B ((φ - μ • (1 : Module.End K M)) x) y = 0 := by
  have h1 : μ * B (φ x) y = μ * (μ * B x y) := by
    have := hsim x y
    rw [hy, map_smul, ← hc, mul_assoc] at this
    simpa using this
  have h2 : B (φ x) y = μ * B x y := mul_left_cancel₀ hμ h1
  simp [LinearMap.sub_apply, h2]

/-- Polarization at a central eigenvalue excludes Jordan blocks. -/
theorem no_jordan (B : LinearMap.BilinForm K M) (φ : Module.End K M) (c μ : K) (hμ : μ ≠ 0)
    (hc : μ * μ = c) (hsim : ∀ x y, B (φ x) (φ y) = c * B x y)
    (hanis : ∀ y, φ y = μ • y → B y y = 0 → y = 0) (x : M)
    (hx : (φ - μ • (1 : Module.End K M)) ((φ - μ • (1 : Module.End K M)) x) = 0) :
    (φ - μ • (1 : Module.End K M)) x = 0 := by
  set y := (φ - μ • (1 : Module.End K M)) x with hydef
  have hy : φ y = μ • y := by
    have := hx
    rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, sub_eq_zero] at this
    exact this
  exact hanis y hy (orth_range B φ c μ hμ hc hsim x y hy)

/-- **rank = order from a polarization**: `dim ker(φ - μ) = ord_μ charpoly φ`. -/
theorem rank_eq_ord_of_polarization [Module.Finite K M] (B : LinearMap.BilinForm K M)
    (φ : Module.End K M) (c μ : K) (hμ : μ ≠ 0) (hc : μ * μ = c)
    (hsim : ∀ x y, B (φ x) (φ y) = c * B x y)
    (hanis : ∀ y, φ y = μ • y → B y y = 0 → y = 0) :
    finrank K (φ.eigenspace μ) = φ.charpoly.rootMultiplicity μ :=
  (BsdB.OrdRank.geom_eq_alg_iff_semisimple φ μ).mpr
    (no_jordan B φ c μ hμ hc hsim hanis)

/-- Over `ℝ`: positivity on the central eigenspace suffices. -/
theorem rank_eq_ord_of_positive {M : Type*} [AddCommGroup M] [Module ℝ M] [Module.Finite ℝ M]
    (B : LinearMap.BilinForm ℝ M) (φ : Module.End ℝ M) (c μ : ℝ) (hμ : μ ≠ 0) (hc : μ * μ = c)
    (hsim : ∀ x y, B (φ x) (φ y) = c * B x y)
    (hpos : ∀ y, φ y = μ • y → y ≠ 0 → 0 < B y y) :
    finrank ℝ (φ.eigenspace μ) = φ.charpoly.rootMultiplicity μ :=
  rank_eq_ord_of_polarization B φ c μ hμ hc hsim fun y hy h0 => by
    by_contra hne; exact (hpos y hy hne).ne' h0

/-- Self-adjoint variant (Hecke operators under the Rosati involution, Hilbert–Pólya type
operators): if `φ - μ` is `B`-self-adjoint and `B` is anisotropic on `ker (φ - μ)`, then
`φ` has no Jordan block at `μ`. -/
theorem no_jordan_of_selfAdjoint (B : LinearMap.BilinForm K M) (φ : Module.End K M) (μ : K)
    (hsa : ∀ x y, B ((φ - μ • (1 : Module.End K M)) x) y =
      B x ((φ - μ • (1 : Module.End K M)) y))
    (hanis : ∀ y, (φ - μ • (1 : Module.End K M)) y = 0 → B y y = 0 → y = 0) (x : M)
    (hx : (φ - μ • (1 : Module.End K M)) ((φ - μ • (1 : Module.End K M)) x) = 0) :
    (φ - μ • (1 : Module.End K M)) x = 0 :=
  hanis _ hx (by rw [hsa, hx, map_zero])

/-- Self-adjoint variant of `rank_eq_ord_of_polarization`. -/
theorem rank_eq_ord_of_selfAdjoint [Module.Finite K M] (B : LinearMap.BilinForm K M)
    (φ : Module.End K M) (μ : K)
    (hsa : ∀ x y, B ((φ - μ • (1 : Module.End K M)) x) y =
      B x ((φ - μ • (1 : Module.End K M)) y))
    (hanis : ∀ y, (φ - μ • (1 : Module.End K M)) y = 0 → B y y = 0 → y = 0) :
    finrank K (φ.eigenspace μ) = φ.charpoly.rootMultiplicity μ :=
  (BsdB.OrdRank.geom_eq_alg_iff_semisimple φ μ).mpr (no_jordan_of_selfAdjoint B φ μ hsa hanis)

/-- Non-degenerate version: it suffices that `B` restricted to the central eigenspace is
non-degenerate (for `p`-adic heights this is `Reg_p ≠ 0`, Schneider's conjecture). -/
theorem no_jordan_of_nondeg (B : LinearMap.BilinForm K M) (φ : Module.End K M) (c μ : K)
    (hμ : μ ≠ 0) (hc : μ * μ = c) (hsim : ∀ x y, B (φ x) (φ y) = c * B x y)
    (hnd : ∀ y, φ y = μ • y → (∀ z, φ z = μ • z → B y z = 0) → y = 0) (x : M)
    (hx : (φ - μ • (1 : Module.End K M)) ((φ - μ • (1 : Module.End K M)) x) = 0) :
    (φ - μ • (1 : Module.End K M)) x = 0 := by
  have hy : φ ((φ - μ • (1 : Module.End K M)) x) = μ • (φ - μ • (1 : Module.End K M)) x := by
    have := hx
    rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, sub_eq_zero] at this
    exact this
  exact hnd _ hy fun z hz => orth_range B φ c μ hμ hc hsim x z hz

theorem rank_eq_ord_of_nondeg [Module.Finite K M] (B : LinearMap.BilinForm K M)
    (φ : Module.End K M) (c μ : K) (hμ : μ ≠ 0) (hc : μ * μ = c)
    (hsim : ∀ x y, B (φ x) (φ y) = c * B x y)
    (hnd : ∀ y, φ y = μ • y → (∀ z, φ z = μ • z → B y z = 0) → y = 0) :
    finrank K (φ.eigenspace μ) = φ.charpoly.rootMultiplicity μ :=
  (BsdB.OrdRank.geom_eq_alg_iff_semisimple φ μ).mpr (no_jordan_of_nondeg B φ c μ hμ hc hsim hnd)

/-- Self-adjoint, non-degenerate version. -/
theorem rank_eq_ord_of_selfAdjoint_nondeg [Module.Finite K M] (B : LinearMap.BilinForm K M)
    (φ : Module.End K M) (μ : K)
    (hsa : ∀ x y, B ((φ - μ • (1 : Module.End K M)) x) y =
      B x ((φ - μ • (1 : Module.End K M)) y))
    (hnd : ∀ y, (φ - μ • (1 : Module.End K M)) y = 0 →
      (∀ z, (φ - μ • (1 : Module.End K M)) z = 0 → B y z = 0) → y = 0) :
    finrank K (φ.eigenspace μ) = φ.charpoly.rootMultiplicity μ :=
  (BsdB.OrdRank.geom_eq_alg_iff_semisimple φ μ).mpr fun x hx =>
    hnd _ hx fun z hz => by rw [hsa, hz, map_zero]

end BsdB.Polarization
