import Mathlib

/-!
# Isotropy of character components under an invariant pairing (A-20 Lemma D, A-22)

Let a group act linearly on `V` and let `B` be a bilinear form on `V` that the action
preserves (for Mordell–Weil: the ℂ-bilinear extension of the Néron–Tate height on
`E(K) ⊗ ℂ`, which `Gal(K/ℚ)` preserves). If `v` lies in the `χ`-eigenspace and `w` in the
`ψ`-eigenspace, then `B v w = 0` as soon as `χ g * ψ g ≠ 1` for one `g`.

Consequences used in A-20 / A-22 (bsd-research/review/A-20-twist-depth1.md §3):
* if `χ² ≠ 1`, the `χ`-component is isotropic (`isotropic_of_sq_ne_one`);
* the Gram matrix of a `χ`-vector and a `ψ`-vector with `χ² ≠ 1`, `ψ² ≠ 1` has zero diagonal,
  so its determinant is `-(B v w)²` for symmetric `B` (`det_gram_hyperbolic`).

So any self-dual container of `E ⊗ χ` sees the twist through a hyperbolic plane pairing
`χ` with `χ̄`, never through `χ` alone. This is linear algebra only; no arithmetic input.
-/

namespace BSDTrackA.TwistIsotropy

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Single operator form: an isometry `T` of `B` with eigenvectors `v` (eigenvalue `a`) and
`w` (eigenvalue `b`), `a * b ≠ 1`, forces `B v w = 0`. -/
theorem eq_zero_of_eigen (B : V →ₗ[K] V →ₗ[K] K) (T : V →ₗ[K] V)
    (hT : ∀ x y, B (T x) (T y) = B x y) {v w : V} {a b : K}
    (hv : T v = a • v) (hw : T w = b • w) (hab : a * b ≠ 1) : B v w = 0 := by
  have h := hT v w
  rw [hv, hw, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at h
  have h' : (a * b - 1) * B v w = 0 := by linear_combination h
  rcases mul_eq_zero.1 h' with h1 | h1
  · exact absurd (sub_eq_zero.1 h1) hab
  · exact h1

/-- Group form: `ρ g` preserves `B` for every `g`; `v` is a `χ`-vector, `w` a `ψ`-vector. -/
theorem pairing_eq_zero_of_isotypic {G : Type*} (ρ : G → V →ₗ[K] V) (B : V →ₗ[K] V →ₗ[K] K)
    (hB : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (χ ψ : G → K) {v w : V}
    (hv : ∀ g, ρ g v = χ g • v) (hw : ∀ g, ρ g w = ψ g • w) (g : G) (hg : χ g * ψ g ≠ 1) :
    B v w = 0 :=
  eq_zero_of_eigen B (ρ g) (hB g) (hv g) (hw g) hg

/-- If `χ g ^ 2 ≠ 1` for some `g`, the `χ`-component is totally isotropic. -/
theorem isotropic_of_sq_ne_one {G : Type*} (ρ : G → V →ₗ[K] V) (B : V →ₗ[K] V →ₗ[K] K)
    (hB : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (χ : G → K) {v v' : V}
    (hv : ∀ g, ρ g v = χ g • v) (hv' : ∀ g, ρ g v' = χ g • v') (g : G) (hg : χ g ^ 2 ≠ 1) :
    B v v' = 0 :=
  pairing_eq_zero_of_isotypic ρ B hB χ χ hv hv' g (by rwa [← sq])

/-- Hyperbolic Gram matrix: for symmetric invariant `B`, a `χ`-vector `v` and a `ψ`-vector `w`
with `χ g ^ 2 ≠ 1` and `ψ h ^ 2 ≠ 1`, the 2×2 Gram determinant is `-(B v w)²`. -/
theorem det_gram_hyperbolic {G : Type*} (ρ : G → V →ₗ[K] V) (B : V →ₗ[K] V →ₗ[K] K)
    (hB : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (hsymm : ∀ x y, B x y = B y x) (χ ψ : G → K)
    {v w : V} (hv : ∀ g, ρ g v = χ g • v) (hw : ∀ g, ρ g w = ψ g • w) (g h : G)
    (hg : χ g ^ 2 ≠ 1) (hh : ψ h ^ 2 ≠ 1) :
    Matrix.det !![B v v, B v w; B w v, B w w] = -(B v w) ^ 2 := by
  rw [Matrix.det_fin_two_of, isotropic_of_sq_ne_one ρ B hB χ hv hv g hg,
    isotropic_of_sq_ne_one ρ B hB ψ hw hw h hh, hsymm w v]
  ring

end BSDTrackA.TwistIsotropy
