import Mathlib

/-!
# Galois orbits of character components (A-20 Lemma K, L-06)

**Lemma K** (A-20, `bsd-research/review/A-20-twist-depth1.md` §1). Let `p` be a prime that is
*fully inert* in `ℚ(ζ_m)` (one prime above `p`), so that `Gal(ℚ_p(ζ_m)/ℚ_p) = Gal(ℚ(ζ_m)/ℚ)`.
The Kato element is an element of a module over the group ring `ℤ_p[G]` (`G = Gal(K_χ/ℚ)`) that is
defined over `ℚ_p`; its `χ`-component lives after extending coefficients to a field containing
the values of `χ`. Then `res_p z_χ ≠ 0` is invariant under `χ ↦ χ^σ`, `σ ∈ Gal(ℚ(ζ_m)/ℚ)`.

This file is the algebraic skeleton (no arithmetic input, no hypothesis left open):

* `K` is the coefficient field over which the module is defined (`ℚ_p`), `L ⊇ K` a field
  containing the values of the characters (`ℚ_p(ζ_m)`), `M` a `K`-module with a `K`-linear action
  `ρ` of a finite type `G` (in use: the local cohomology `H¹(ℚ_p, V ⊗ ℚ_p[G])` with its
  `G`-action), and `z : M` the localized Kato element.
* `component ρ χ z = |G|⁻¹ ∑_g χ(g)⁻¹ • (1 ⊗ ρ g z) ∈ L ⊗_K M` is the `χ`-component `e_χ z`.
* `σ : L ≃ₐ[K] L` acts on the coefficients by `σ ⊗ id` (`coeffAction`). This is a bijective
  `σ`-semilinear map fixing `1 ⊗ M`, and it sends `e_χ z` to `e_{σ ∘ χ} z`
  (`coeffAction_component`), hence `e_χ z ≠ 0 ↔ e_{σ∘χ} z ≠ 0` (`component_ne_zero_iff`).
* The full-orbit hypothesis appears as: the global Galois element `τ` of the field of values `E`
  (`ℚ(ζ_m)`), embedded by `ι : E → L`, is realized by some `σ` with `σ ∘ ι = ι ∘ τ`
  (`component_ne_zero_iff_of_orbit`). Such a `σ` exists exactly for `τ` in the decomposition group
  of `p`. A prime with full decomposition group (fully inert, `p ∤ m`) exists only when `(ℤ/m)ˣ`
  is cyclic (F-12); the conditional chain therefore also has a several-primes form (Lemma K′,
  `BsdExp.TwistGIAO.giao_depth_one_of_perrinRiou_primes`).
* `component_map`: a `G`-equivariant `K`-linear map `r` (in use: the restriction to `p`) commutes
  with taking components, `(r z)_χ = r(z_χ)`.

Simplifications (recorded in `bsd-research/log/L.md`, L10): we work with vector spaces, so
"non-torsion" is "nonzero"; Galois cohomology is not modelled (Mathlib has none), only the module
it produces; `G` and `χ` are arbitrary (`G` need not be a group and `χ` need not be a character —
the statements are more general than needed, no hypothesis is dropped).

The same file defines the twisted L-series `L(W, χ, s) = ∑ χ(n) aₙ n^{-s}` from Mathlib's
`WeierstrassCurve.LFunction` (`twistLSeries`, `twistLSeries_one` checks the trivial character
gives back `WeierstrassCurve.LSeries`) and the predicate "`f` is an entire continuation of it",
used by the conditional chain in `experimental/BsdExp/TwistGIAO.lean`.
-/

open TensorProduct

namespace BSDTrackA.TwistOrbit

section Component

variable {K L M G : Type*} [Field K] [Field L] [Algebra K L] [AddCommGroup M] [Module K M]
  [Fintype G]

/-- The `χ`-component `e_χ (1 ⊗ z) = |G|⁻¹ ∑_g χ(g)⁻¹ • (1 ⊗ ρ g z)` of an element `z` of a
`K`-module with an action `ρ`, after extending coefficients to `L`. -/
noncomputable def component (ρ : G → M →ₗ[K] M) (χ : G → L) (z : M) : L ⊗[K] M :=
  (Fintype.card G : L)⁻¹ • ∑ g, (χ g)⁻¹ • ((1 : L) ⊗ₜ[K] ρ g z)

/-- The action of `σ ∈ Aut_K(L)` on the coefficients of `L ⊗_K M`: `σ ⊗ id`. -/
noncomputable def coeffAction (σ : L ≃ₐ[K] L) : (L ⊗[K] M) ≃ₗ[K] (L ⊗[K] M) :=
  LinearEquiv.rTensor M σ.toLinearEquiv

@[simp] theorem coeffAction_tmul (σ : L ≃ₐ[K] L) (a : L) (m : M) :
    coeffAction σ (a ⊗ₜ[K] m) = σ a ⊗ₜ[K] m := by
  simp [coeffAction]

/-- `σ ⊗ id` is `σ`-semilinear for the `L`-module structure. -/
theorem coeffAction_smul (σ : L ≃ₐ[K] L) (c : L) (x : L ⊗[K] M) :
    coeffAction σ (c • x) = σ c • coeffAction σ x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | tmul a m =>
    rw [smul_tmul', coeffAction_tmul, coeffAction_tmul, smul_tmul', smul_eq_mul, smul_eq_mul,
      map_mul]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

/-- `σ ⊗ id` sends `e_χ z` to `e_{σ ∘ χ} z`, because `z` and the action are defined over `K`. -/
theorem coeffAction_component (σ : L ≃ₐ[K] L) (ρ : G → M →ₗ[K] M) (χ : G → L) (z : M) :
    coeffAction σ (component ρ χ z) = component ρ (fun g => σ (χ g)) z := by
  unfold component
  rw [coeffAction_smul, map_sum, map_inv₀, map_natCast]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [coeffAction_smul, coeffAction_tmul, map_one, map_inv₀]

/-- **Lemma K, algebraic skeleton**: the nonvanishing of a character component is invariant
under the action of `Aut_K(L)` on the character values. -/
theorem component_ne_zero_iff (σ : L ≃ₐ[K] L) (ρ : G → M →ₗ[K] M) (χ : G → L) (z : M) :
    component ρ (fun g => σ (χ g)) z ≠ 0 ↔ component ρ χ z ≠ 0 := by
  rw [← coeffAction_component, ne_eq, ne_eq, LinearEquiv.map_eq_zero_iff]

/-- **Lemma K, full-orbit form**: characters with values in a field `E` (`ℚ(ζ_m)`), embedded in
`L` by `ι`. If the global Galois element `τ` of `E` is realized on `L` by some `σ` over `K`
(`σ ∘ ι = ι ∘ τ`: this is where "`p` fully inert in `ℚ(ζ_m)`" enters), then `e_χ z ≠ 0` iff
`e_{χ^τ} z ≠ 0`. -/
theorem component_ne_zero_iff_of_orbit {E : Type*} [Field E] (ι : E →+* L) (τ : E →+* E)
    (σ : L ≃ₐ[K] L) (hστ : ∀ x, σ (ι x) = ι (τ x)) (ρ : G → M →ₗ[K] M) (χ : G → E) (z : M) :
    component ρ (fun g => ι (τ (χ g))) z ≠ 0 ↔ component ρ (fun g => ι (χ g)) z ≠ 0 := by
  simp_rw [← hστ]
  exact component_ne_zero_iff σ ρ (fun g => ι (χ g)) z

/-- Taking components commutes with a `G`-equivariant `K`-linear map (e.g. restriction to `p`):
`(r z)_χ = (L ⊗ r)(z_χ)`. -/
theorem component_map {N : Type*} [AddCommGroup N] [Module K N] (ρM : G → M →ₗ[K] M)
    (ρN : G → N →ₗ[K] N) (r : M →ₗ[K] N) (hr : ∀ g x, r (ρM g x) = ρN g (r x)) (χ : G → L)
    (z : M) : r.baseChange L (component ρM χ z) = component ρN χ (r z) := by
  unfold component
  rw [map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_smul, LinearMap.baseChange_tmul, hr]

end Component

section TwistLSeries

/-- The twisted L-series `L(W, χ, s) = ∑ χ(n) aₙ n^{-s}`, with `aₙ` the coefficients of Mathlib's
`WeierstrassCurve.LFunction` (the formal Euler product). For an imprimitive `χ` this is the
imprimitive twist (Euler factors at `p ∣ m` removed). -/
noncomputable def twistLSeries (W : WeierstrassCurve ℚ) {m : ℕ} (χ : DirichletCharacter ℂ m)
    (s : ℂ) : ℂ :=
  LSeries (fun n => χ n * (W.LFunction n : ℂ)) s

/-- Sanity check: the trivial character modulo `1` gives back `WeierstrassCurve.LSeries`. -/
theorem twistLSeries_one (W : WeierstrassCurve ℚ) :
    twistLSeries W (1 : DirichletCharacter ℂ 1) = W.LSeries := by
  funext s
  have : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.2 rfl
  have h : ∀ n : ℕ, (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := fun n =>
    MulChar.one_apply (isUnit_of_subsingleton _)
  simp only [twistLSeries, WeierstrassCurve.LSeries, h, one_mul]
  rfl

/-- `f` is an entire continuation of `L(W, χ, s)` (agreeing with the series for `Re s > 3/2`, the
same convention as `BSDTrackA.BSDRank`). -/
def IsTwistContinuation (W : WeierstrassCurve ℚ) {m : ℕ} (χ : DirichletCharacter ℂ m)
    (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∀ s : ℂ, 3 / 2 < s.re → f s = twistLSeries W χ s

/-- Uniqueness of the continuation (identity theorem): two entire functions that agree with
`L(W, χ, s)` for `Re s > 3/2` are equal. So "the order of vanishing of `L(W, χ, s)` at `s = 1`"
does not depend on the continuation chosen. -/
theorem IsTwistContinuation.eq {W : WeierstrassCurve ℚ} {m : ℕ} {χ : DirichletCharacter ℂ m}
    {f g : ℂ → ℂ} (hf : IsTwistContinuation W χ f) (hg : IsTwistContinuation W χ g) : f = g := by
  have hfa : AnalyticOnNhd ℂ f Set.univ := fun s _ => hf.1.analyticAt s
  have hga : AnalyticOnNhd ℂ g Set.univ := fun s _ => hg.1.analyticAt s
  have hopen : IsOpen {s : ℂ | 3 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {s : ℂ | 3 / 2 < s.re} := by
    show (3 : ℝ) / 2 < (2 : ℂ).re
    norm_num
  refine hfa.eq_of_eventuallyEq hga (z₀ := 2) ?_
  filter_upwards [hopen.mem_nhds h2] with s hs
  rw [hf.2 s hs, hg.2 s hs]

end TwistLSeries

end BSDTrackA.TwistOrbit
