import BsdB.Pencil
import BsdB.OrdRank

/-!
# B126: one criterion behind B91 (Pencil) and B125 (OrdRank)

For the pencil `A₀ + X·A₁` with `A₀ = φ - μ` and `A₁ = id` (the characteristic-polynomial
pencil), the Bockstein `ker A₀ → coker A₀` is bijective exactly when `φ` has no Jordan block
at `μ`, i.e. exactly when geometric multiplicity = algebraic multiplicity ("rank = ord").
An anisotropic pairing on the Bockstein (Hodge-index type, B91) is a sufficient condition.

So the whole Track B Lean chain reduces `rank = ord` to one hypothesis on a *single global*
linear-algebra object `(V, φ, δ)`; constructing such an object over a number field is
exactly the open problem O2 (methods log B126).
-/

open Module

namespace BsdB.Capstone

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [FiniteDimensional K V] in
theorem bockstein_id_injective_iff (N : V →ₗ[K] V) :
    Function.Injective (BsdB.Pencil.bockstein N LinearMap.id) ↔
      ∀ x : V, N (N x) = 0 → N x = 0 := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  constructor
  · intro h x hx
    have hk : N x ∈ LinearMap.ker N := hx
    have : (⟨N x, hk⟩ : LinearMap.ker N) ∈ LinearMap.ker (BsdB.Pencil.bockstein N LinearMap.id) := by
      simp only [BsdB.Pencil.bockstein, LinearMap.mem_ker, LinearMap.coe_comp,
        Function.comp_apply, Submodule.coe_subtype, LinearMap.id_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact ⟨x, rfl⟩
    have h0 := h this
    rw [Submodule.mem_bot] at h0
    exact congrArg Subtype.val h0
  · intro h k hk
    rw [Submodule.mem_bot]
    simp only [BsdB.Pencil.bockstein, LinearMap.mem_ker, LinearMap.coe_comp,
      Function.comp_apply, Submodule.coe_subtype, LinearMap.id_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hk
    obtain ⟨x, hx⟩ := hk
    have hNk : N (N x) = 0 := by rw [hx]; exact k.2
    exact Subtype.ext (by rw [← hx]; exact h x hNk)

theorem bockstein_id_bijective_iff (N : V →ₗ[K] V) :
    Function.Bijective (BsdB.Pencil.bockstein N LinearMap.id) ↔
      ∀ x : V, N (N x) = 0 → N x = 0 := by
  have hdim : finrank K (LinearMap.ker N) = finrank K (V ⧸ LinearMap.range N) := by
    have h1 := (LinearMap.range N).finrank_quotient_add_finrank
    have h2 := LinearMap.finrank_range_add_finrank_ker N
    omega
  rw [← bockstein_id_injective_iff]
  exact ⟨fun h => h.1, fun h =>
    ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 h⟩⟩

/-- **Capstone.** `rank = ord` (geometric = algebraic multiplicity of `μ`) iff the Bockstein of
the characteristic-polynomial pencil is an isomorphism. -/
theorem rank_eq_ord_iff_bockstein (φ : Module.End K V) (μ : K) :
    finrank K (φ.eigenspace μ) = φ.charpoly.rootMultiplicity μ ↔
      Function.Bijective (BsdB.Pencil.bockstein (φ - μ • (1 : Module.End K V)) LinearMap.id) := by
  rw [BsdB.OrdRank.geom_eq_alg_iff_semisimple, bockstein_id_bijective_iff]

/-- **Capstone, sufficient form.** An anisotropic pairing on the Bockstein (Hodge-index type)
forces `rank = ord`. -/
theorem rank_eq_ord_of_anisotropic (φ : Module.End K V) (μ : K)
    (δ : (V ⧸ LinearMap.range (φ - μ • (1 : Module.End K V))) →ₗ[K]
      Module.Dual K (LinearMap.ker (φ - μ • (1 : Module.End K V))))
    (hδ : ∀ k : LinearMap.ker (φ - μ • (1 : Module.End K V)), k ≠ 0 →
      δ (BsdB.Pencil.bockstein _ LinearMap.id k) k ≠ 0) :
    finrank K (φ.eigenspace μ) = φ.charpoly.rootMultiplicity μ :=
  (rank_eq_ord_iff_bockstein φ μ).2
    (BsdB.Pencil.bockstein_bijective_of_anisotropic _ _ δ hδ)

end BsdB.Capstone
