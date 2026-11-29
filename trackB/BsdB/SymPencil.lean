import BsdB.Pencil
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Basic.Real.Basic

/-!
# B146: symmetric pencils — `ord det (A₀ + X A₁) = dim ker A₀` from a polarization

If `A₀` is self-adjoint for a bilinear form `G` and the form `(k, k') ↦ G (A₁ k) k'` is
non-degenerate on `ker A₀`, then the Bockstein `ker A₀ → coker A₀` is bijective, so
`ord_{X=0} det (A₀ + X A₁) = dim ker A₀` (`Pencil.X_pow_succ_dvd_det_pencil_iff`).
Over `ℝ` with `G` the dot product, `A₀` symmetric and `A₁` positive definite, this is the
Helton–Vinnikov-type situation `det (A₀ + X A₁)` with a definite direction.  (Methods log B146.)
-/

namespace BsdB.SymPencil

open Module Polynomial BsdB.Pencil

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem bockstein_bijective_of_selfAdjoint (G : LinearMap.BilinForm K V) (A₀ A₁ : V →ₗ[K] V)
    (hsa : ∀ x y, G (A₀ x) y = G x (A₀ y))
    (hnd : ∀ k ∈ LinearMap.ker A₀, (∀ k' ∈ LinearMap.ker A₀, G (A₁ k) k' = 0) → k = 0) :
    Function.Bijective (bockstein A₀ A₁) := by
  have hdim : finrank K (LinearMap.ker A₀) = finrank K (V ⧸ LinearMap.range A₀) := by
    have h1 := (LinearMap.range A₀).finrank_quotient_add_finrank
    have h2 := LinearMap.finrank_range_add_finrank_ker A₀
    omega
  have hinj : Function.Injective (bockstein A₀ A₁) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨k, hk⟩ hb
    have hb' : A₁ k ∈ LinearMap.range A₀ := by
      simpa [bockstein, Submodule.Quotient.mk_eq_zero] using hb
    obtain ⟨y, hy⟩ := hb'
    have : k = 0 := hnd k hk fun k' hk' => by
      rw [← hy, hsa, LinearMap.mem_ker.mp hk', map_zero]
    simp [this]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj⟩

/-- **ord = dim ker for symmetric pencils.** -/
theorem not_X_pow_succ_dvd_of_selfAdjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b c : Basis ι K V) (G : LinearMap.BilinForm K V) (A₀ A₁ : V →ₗ[K] V)
    (hsa : ∀ x y, G (A₀ x) y = G x (A₀ y))
    (hnd : ∀ k ∈ LinearMap.ker A₀, (∀ k' ∈ LinearMap.ker A₀, G (A₁ k) k' = 0) → k = 0) :
    ¬ X ^ (finrank K (LinearMap.ker A₀) + 1) ∣ (pencil b c A₀ A₁).det := by
  rw [X_pow_succ_dvd_det_pencil_iff, not_not]
  exact bockstein_bijective_of_selfAdjoint G A₀ A₁ hsa hnd

/-- Over `ℝ`: a definite direction `A₁` suffices. -/
theorem not_X_pow_succ_dvd_of_definite {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b c : Basis ι ℝ V) (G : LinearMap.BilinForm ℝ V) (A₀ A₁ : V →ₗ[ℝ] V)
    (hsa : ∀ x y, G (A₀ x) y = G x (A₀ y))
    (hpos : ∀ k ∈ LinearMap.ker A₀, k ≠ 0 → 0 < G (A₁ k) k) :
    ¬ X ^ (finrank ℝ (LinearMap.ker A₀) + 1) ∣ (pencil b c A₀ A₁).det :=
  not_X_pow_succ_dvd_of_selfAdjoint b c G A₀ A₁ hsa fun k hk h => by
    by_contra hne; exact (hpos k hk hne).ne' (h k hk)

end BsdB.SymPencil
