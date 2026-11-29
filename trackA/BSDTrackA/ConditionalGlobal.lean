import BSDTrackA.Statement
import BsdB.Capstone
import BsdB.UniformShaPencil

/-!
# A94: rank-general conditional BSD from one global realization (joins Track B's Capstone)

Track B (B126, `BsdB.Capstone`) reduced `rank = ord` to one hypothesis on a single global
linear-algebra object `(V, φ, δ)`, and B102 (`BsdB.UniformSha.finite_card_dvd_of_pencil`) reduced
the finiteness of `Ш` (with `#Ш ∣ c`) to one global integral pencil receiving every `Ш[p^∞]`.
This file states the resulting **conditional theorem for every rank `r`** in terms of Track A's
`BSDRank` (Mathlib's Hasse–Weil L-series and `Module.finrank ℤ W(ℚ)`).

Hypotheses (all explicit, none is an axiom; they are exactly the open problem O2 of the
methods log, B126):
* `hf`, `hL`: an entire continuation `f` of `W.LSeries` (modularity; not formalised).
* `hord` — (a): the order of `f` at `1` is the algebraic multiplicity of an eigenvalue `μ` of
  an endomorphism `φ` of a finite-dimensional `K`-vector space `V`.
* `hker` — (b): the geometric multiplicity of `μ` is the Mordell–Weil rank. In the intended
  construction `ker(φ - μ) ≅ W(ℚ) ⊗ K`; `bsdRank_of_global_realization_rat` takes exactly this
  isomorphism (over `K = ℚ`) and derives the dimension count via `finrank_rat_tensor`.
* `δ`, `hδ` — (c): an anisotropic pairing on the Bockstein `ker(φ-μ) → coker(φ-μ)`. In the
  intended construction this is the Néron–Tate height, anisotropic by Faltings–Hriljac.
* For `Ш`: an integral pencil `A₀ + X A₁` on a lattice `M` with nondegenerate Bockstein, and
  injections of every `p`-primary component of a torsion group `Sha` into the torsion of
  `coker A₀`. The conclusion `#Sha ∣ |c_m|` is the integral shadow of `R_r`: in the intended
  construction `c_m` is the numerator of `L^{(r)}(1)/(r!·Ω·Reg)·#tors²/∏ c_p`.

What is *not* claimed: no such `(V, φ, δ)` or pencil is constructed here, and `Ш`, `Ω`, `Reg`
are not defined in Mathlib, so `Sha` is an abstract torsion group and `R_r` appears only through
`c_m`. Over function fields the object exists (Frobenius on `H¹`, B125); over `ℚ` its
construction is the open problem.
-/

open Module TensorProduct

namespace BSDTrackA

/-- **Rank part of BSD, any rank, from a global realization.** If the order of vanishing of the
L-function is the algebraic multiplicity of `μ` for some `φ`, the geometric multiplicity is the
Mordell–Weil rank, and the Bockstein carries an anisotropic pairing, then `BSDRank W`. -/
theorem bsdRank_of_global_realization (W : WeierstrassCurve ℚ)
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (φ : Module.End K V) (μ : K)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    (hord : analyticOrderAt f 1 = (φ.charpoly.rootMultiplicity μ : ℕ∞))
    (hker : finrank K (φ.eigenspace μ) = mwRank W)
    (δ : (V ⧸ LinearMap.range (φ - μ • (1 : Module.End K V))) →ₗ[K]
      Module.Dual K (LinearMap.ker (φ - μ • (1 : Module.End K V))))
    (hδ : ∀ k : LinearMap.ker (φ - μ • (1 : Module.End K V)), k ≠ 0 →
      δ (BsdB.Pencil.bockstein _ LinearMap.id k) k ≠ 0) :
    BSDRank W := by
  have h := BsdB.Capstone.rank_eq_ord_of_anisotropic φ μ δ hδ
  exact ⟨f, hf, hL, by rw [hord, ← h, hker]⟩

/-- **BSD rank part and `Ш` finite with `#Ш ∣ c`, any rank, from global data.** This is the
conjunction of `bsdRank_of_global_realization` and Track B's
`finite_card_dvd_of_pencil`; in the intended construction both data come from one object. -/
theorem bsd_and_sha_of_global_data (W : WeierstrassCurve ℚ)
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (φ : Module.End K V) (μ : K)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    (hord : analyticOrderAt f 1 = (φ.charpoly.rootMultiplicity μ : ℕ∞))
    (hker : finrank K (φ.eigenspace μ) = mwRank W)
    (δ : (V ⧸ LinearMap.range (φ - μ • (1 : Module.End K V))) →ₗ[K]
      Module.Dual K (LinearMap.ker (φ - μ • (1 : Module.End K V))))
    (hδ : ∀ k : LinearMap.ker (φ - μ • (1 : Module.End K V)), k ≠ 0 →
      δ (BsdB.Pencil.bockstein _ LinearMap.id k) k ≠ 0)
    {Sha : Type*} [AddCommGroup Sha] (hT : IsAddTorsion Sha)
    {M : Type*} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ M) (A₀ A₁ : M →ₗ[ℤ] M)
    (hinj : ∀ k ∈ LinearMap.ker A₀, ∀ n : ℤ, n ≠ 0 → n • A₁ k ∈ LinearMap.range A₀ → k = 0)
    (e : ∀ p : ℕ, p.Prime → AddCommGroup.primaryComponent Sha p →+
      Submodule.torsion ℤ (M ⧸ LinearMap.range A₀))
    (he : ∀ p hp, Function.Injective (e p hp)) :
    BSDRank W ∧ Finite Sha ∧ Nat.card Sha ∣
      ((BsdB.PencilInt.pencilZ b A₀ A₁).det.coeff (finrank ℤ (LinearMap.ker A₀))).natAbs :=
  ⟨bsdRank_of_global_realization W φ μ f hf hL hord hker δ hδ,
    BsdB.UniformSha.finite_card_dvd_of_pencil b A₀ A₁ hinj hT e he⟩

/-- `dim_ℚ (ℚ ⊗_ℤ M) = rank_ℤ M` for every abelian group `M` (torsion dies after `⊗ ℚ`). -/
theorem finrank_rat_tensor (M : Type*) [AddCommGroup M] :
    finrank ℚ (ℚ ⊗[ℤ] M) = finrank ℤ M := by
  have h1 := IsLocalizedModule.finrank_eq (R := ℤ) (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ M 1) le_rfl
  have h2 := IsFractionRing.finrank_right_eq ℤ ℚ (ℚ ⊗[ℤ] M)
  rw [h2]
  convert h1 using 2
  exact Subsingleton.elim _ _

/-- **Hypothesis (b) in its intended form.** Over `K = ℚ`, it suffices that the eigenspace is
isomorphic to `W(ℚ) ⊗ ℚ`; the dimension count `finrank = mwRank` then follows. -/
theorem bsdRank_of_global_realization_rat (W : WeierstrassCurve ℚ)
    {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (φ : Module.End ℚ V) (μ : ℚ)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    (hord : analyticOrderAt f 1 = (φ.charpoly.rootMultiplicity μ : ℕ∞))
    (e : φ.eigenspace μ ≃ₗ[ℚ] ℚ ⊗[ℤ] W.toAffine.Point)
    (δ : (V ⧸ LinearMap.range (φ - μ • (1 : Module.End ℚ V))) →ₗ[ℚ]
      Module.Dual ℚ (LinearMap.ker (φ - μ • (1 : Module.End ℚ V))))
    (hδ : ∀ k : LinearMap.ker (φ - μ • (1 : Module.End ℚ V)), k ≠ 0 →
      δ (BsdB.Pencil.bockstein _ LinearMap.id k) k ≠ 0) :
    BSDRank W :=
  bsdRank_of_global_realization W φ μ f hf hL hord
    (by rw [e.finrank_eq, finrank_rat_tensor]; rfl) δ hδ

end BSDTrackA
