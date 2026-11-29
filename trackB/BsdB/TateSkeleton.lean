import BSDTrackA.Statement
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# The skeleton of Tate's argument (rank ≤ order of vanishing)

Over a global function field, the inequality `rank E(K) ≤ ord_{s=1} L(E,s)` comes from Tate's argument.
* (a) `L` is the (reversed) characteristic polynomial of Frobenius `φ` on a finite-dimensional
  cohomology space `H` (Grothendieck).
* (b) Rational points give linearly independent `φ`-fixed vectors (Kummer map plus
  Hochschild–Serre).
* (c) The geometric multiplicity of an eigenvalue is at most its algebraic multiplicity.

Equality holds iff the fixed vectors coming from points fill the generalised eigenspace, which
amounts to finiteness of Ш and semisimplicity.

Over `ℚ`, (b) and (c) are formal. What is missing is (a): a space with a flow whose spectral
multiplicities are the orders of vanishing of `L(E,s)` (Deninger, and the Weil-étale programme of
Lichtenbaum and Flach–Morin). This file isolates that missing input as a hypothesis
(`IsSpectralRealization`) and proves the formal part.

* `finrank_le_rootMultiplicity_one`: (b)+(c) in finite dimension, function-field form.
* `finrank_eq_rootMultiplicity_one_iff`: equality iff the point space equals the generalised
  eigenspace.
* `mwRank_le_analyticOrder`: over `ℚ`, a spectral realization of `L(E,s)` at `s = 1`, together
  with `mwRank` independent `Θ`-fixed vectors, gives `mwRank ≤ ord_{s=1}`.
* `bsdRank_of_spectralRealization`: adding the upper bound (generalised eigenspace of dimension
  `≤ mwRank`, the analogue of finiteness of Ш plus semisimplicity) gives `BSDRank`.

Nothing here constructs a spectral realization from arithmetic.

**Caveat (B77).** `IsSpectralRealization` alone has no content: for any `f` of finite order `n`
at `1`, the zero map on `ℂⁿ` is one (`isSpectralRealization_zero`). Conversely, `BSDRank W` gives
all the hypotheses of `bsdRank_of_spectralRealization` with that trivial realization
(`exists_spectralRealization_of_bsdRank`). So the hypotheses are *equivalent* to `BSDRank W`.
The real missing input is a construction of `H`, `Θ` and the vectors `v` that does not refer to
`L` or to `mwRank`. In particular `v` would be the image of a natural Kummer-type map from
`W(ℚ) ⊗ ℂ`, as in the function-field case, where `H` is étale cohomology and `φ` is Frobenius.
-/

open Module

namespace BsdB.TateSkeleton

section FiniteDim

variable {K H : Type*} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]

/-- Tate's inequality in finite dimension: a subspace of `φ`-fixed vectors has dimension at most
the multiplicity of `1` as a root of the characteristic polynomial of `φ`. -/
theorem finrank_le_rootMultiplicity_one (φ : End K H) (W : Submodule K H)
    (hW : W ≤ φ.eigenspace 1) : finrank K W ≤ φ.charpoly.rootMultiplicity 1 :=
  (Submodule.finrank_mono hW).trans (LinearMap.finrank_eigenspace_le φ 1)

/-- Equality in Tate's inequality holds iff the fixed vectors fill the generalised eigenspace. -/
theorem finrank_eq_rootMultiplicity_one_iff (φ : End K H) (W : Submodule K H)
    (hW : W ≤ φ.eigenspace 1) :
    finrank K W = φ.charpoly.rootMultiplicity 1 ↔ W = φ.maxGenEigenspace 1 := by
  have hle : W ≤ φ.maxGenEigenspace 1 := hW.trans End.eigenspace_le_maxGenEigenspace
  rw [← LinearMap.finrank_maxGenEigenspace_eq]
  constructor
  · intro h
    exact Submodule.eq_of_le_of_finrank_eq hle h
  · intro h
    rw [h]

/-- The Iwasawa-theoretic form, with `T = γ - 1` on `H = X_∞ ⊗ ℚ_p` (finite-dimensional when
`μ = 0`). The control theorem bounds `rank E(ℚ)` by the dimension of the coinvariants `H/TH`.
Since `dim coker T = dim ker T` in finite dimension, this dimension is at most the multiplicity of
`0` as a root of the characteristic polynomial of `T`. Under the main conjecture, that
multiplicity is the order of vanishing of the `p`-adic `L`-function. -/
theorem finrank_quotient_range_le_rootMultiplicity_zero (T : End K H) :
    finrank K (H ⧸ LinearMap.range T) ≤ T.charpoly.rootMultiplicity 0 := by
  have h1 := (LinearMap.range T).finrank_quotient_add_finrank
  have h2 := LinearMap.finrank_range_add_finrank_ker T
  have h3 := LinearMap.finrank_eigenspace_le T 0
  rw [End.eigenspace_zero] at h3
  omega

end FiniteDim

section SpectralRealization

/-- **The missing input over `ℚ`** (the analogue of Grothendieck's cohomological interpretation).
A `ℂ`-linear "flow generator" `Θ` on a possibly infinite-dimensional space `H` is a spectral
realization of `f` at `s = 1` when its generalised `0`-eigenspace is finite-dimensional and its
dimension is the order of vanishing of `f` at `1`. -/
def IsSpectralRealization (f : ℂ → ℂ) {H : Type*} [AddCommGroup H] [Module ℂ H]
    (Θ : End ℂ H) : Prop :=
  FiniteDimensional ℂ (Θ.maxGenEigenspace 0) ∧
    analyticOrderAt f 1 = (finrank ℂ (Θ.maxGenEigenspace 0) : ℕ∞)

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- The formal part of Tate's argument over `ℚ`: a spectral realization of `f` plus `r` linearly
independent `Θ`-invariant vectors give `r ≤ ord_{s=1} f`. -/
theorem le_analyticOrder {f : ℂ → ℂ} {Θ : End ℂ H} (hΘ : IsSpectralRealization f Θ) {r : ℕ}
    (v : Fin r → H) (hv : LinearIndependent ℂ v) (hfix : ∀ i, Θ (v i) = 0) :
    (r : ℕ∞) ≤ analyticOrderAt f 1 := by
  have := hΘ.1
  have hspan : Submodule.span ℂ (Set.range v) ≤ Θ.maxGenEigenspace 0 := by
    refine (Submodule.span_le.2 ?_).trans End.eigenspace_le_maxGenEigenspace
    rintro _ ⟨i, rfl⟩
    exact (End.mem_eigenspace_iff).2 (by rw [hfix i, zero_smul])
  have h1 : finrank ℂ (Submodule.span ℂ (Set.range v)) = r := by
    rw [finrank_span_eq_card hv, Fintype.card_fin]
  have h2 := Submodule.finrank_mono hspan
  rw [hΘ.2]
  exact_mod_cast h1 ▸ h2

open BSDTrackA

/-- Over `ℚ`: a spectral realization of an entire continuation of `L(W,s)`, carrying `mwRank W`
independent fixed vectors (the would-be Kummer images of a basis of `W(ℚ)/tors`), gives
`mwRank W ≤ ord_{s=1}`. -/
theorem mwRank_le_analyticOrder (W : WeierstrassCurve ℚ) {f : ℂ → ℂ} {Θ : End ℂ H}
    (hΘ : IsSpectralRealization f Θ) (v : Fin (mwRank W) → H) (hv : LinearIndependent ℂ v)
    (hfix : ∀ i, Θ (v i) = 0) : (mwRank W : ℕ∞) ≤ analyticOrderAt f 1 :=
  le_analyticOrder hΘ v hv hfix

/-- **Conditional rank BSD from a spectral realization.** Suppose `f` is an entire continuation
of `L(W,s)` with a spectral realization `Θ`, the points give `mwRank W` independent fixed
vectors, and the generalised `0`-eigenspace has dimension `≤ mwRank W` (the analogue of
"Ш finite and `Θ` semisimple at `0`"). Then `BSDRank W`. -/
theorem bsdRank_of_spectralRealization (W : WeierstrassCurve ℚ) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) {Θ : End ℂ H}
    (hΘ : IsSpectralRealization f Θ) (v : Fin (mwRank W) → H) (hv : LinearIndependent ℂ v)
    (hfix : ∀ i, Θ (v i) = 0) (hup : finrank ℂ (Θ.maxGenEigenspace 0) ≤ mwRank W) :
    BSDRank W := by
  refine ⟨f, hf, hL, le_antisymm ?_ (mwRank_le_analyticOrder W hΘ v hv hfix)⟩
  rw [hΘ.2]
  exact_mod_cast hup

/-- `IsSpectralRealization` is cheap: if `f` has order `n` at `1`, the zero map on `ℂⁿ` is a
spectral realization. -/
theorem isSpectralRealization_zero {f : ℂ → ℂ} {n : ℕ} (hn : analyticOrderAt f 1 = n) :
    IsSpectralRealization f (0 : End ℂ (Fin n → ℂ)) := by
  have htop : (0 : End ℂ (Fin n → ℂ)).maxGenEigenspace 0 = ⊤ := by
    refine eq_top_iff.2 (le_trans ?_ End.eigenspace_le_maxGenEigenspace)
    intro x _
    exact (End.mem_eigenspace_iff).2 (by simp)
  refine ⟨inferInstance, ?_⟩
  rw [hn, htop, finrank_top, Module.finrank_fin_fun]

/-- The converse of `bsdRank_of_spectralRealization`, using the trivial realization. Its
hypotheses are therefore equivalent to `BSDRank W`, and all the arithmetic content lies in
constructing `Θ` and `v` naturally. -/
theorem exists_spectralRealization_of_bsdRank (W : WeierstrassCurve ℚ) (h : BSDRank W) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) ∧
      ∃ Θ : End ℂ (Fin (mwRank W) → ℂ), IsSpectralRealization f Θ ∧
        ∃ v : Fin (mwRank W) → (Fin (mwRank W) → ℂ), LinearIndependent ℂ v ∧
          (∀ i, Θ (v i) = 0) ∧ finrank ℂ (Θ.maxGenEigenspace 0) ≤ mwRank W := by
  obtain ⟨f, hf, hL, hord⟩ := h
  have hΘ := isSpectralRealization_zero (f := f) hord
  refine ⟨f, hf, hL, 0, hΘ, Pi.basisFun ℂ (Fin (mwRank W)),
    (Pi.basisFun ℂ (Fin (mwRank W))).linearIndependent, fun _ => rfl, ?_⟩
  have := hΘ.2
  rw [hord] at this
  exact_mod_cast this.ge

end SpectralRealization

end BsdB.TateSkeleton
