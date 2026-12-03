import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Determinant

/-!
# X-43: a hypothesis on the *position* acts on an invariant target only through its saturation

X-43 (`bsd-research/review/X-43-nondet-effect.md`, project files) asks what a hypothetical
"non-determinantal `L`-side object" (I-38: an object depending on the lattice `Λ = E(ℚ)/tors`
inside `Sel ⊗ ℚ_p` through more than `∧^top Λ`) would buy for the rank part of BSD and for the
rationality of the leading term. Such an object is, in its minimal form, a hypothesis
`F (position) = Ψ (L-data)` on the position of the Kummer map. This file proves the
assumption-free linear algebra behind the answer:

* `forall_imp_iff_saturation`: for a `G`-invariant target `Φ`, a hypothesis `A` implies `Φ`
  everywhere iff its `G`-saturation `x ↦ ∃ g, A (g • x)` does. So whatever is finer than the
  `G`-orbits in `A` is invisible to `Φ`.
* `exists_linearEquiv_comp_eq`: two injective linear maps `A → V` (`V` finite-dimensional over a
  field) differ by an automorphism of `V`. So the `GL(V)`-saturation of any hypothesis on an
  injective map `k` is `∃ k', Injective k' ∧ P k'`, a statement that does not mention `k`
  (`exists_comp_iff`): a position hypothesis acts on a `GL(V)`-invariant target (such as the
  rank part of BSD and its remainder `Sch^Sel ∧ O1_p`) only through a dimension condition.
* `det_gram_smul` and `det_effect_iff_saturation`: the Gram determinant of a lattice with basis
  matrix `A` for a fixed form `H` is `SL^±`-invariant (`det (g A)ᵀ H (g A) = det g ^ 2 · det Aᵀ H A`),
  so a hypothesis on the lattice acts on any statement about the Gram determinant (the regulator,
  the rationality `R_r`) only through its `SL^±`-saturation, i.e. through its determinantal shadow.
* `neg_comp_ne`: the finest position hypothesis (`F = id`) is not `SL^±`-invariant once `k ≠ 0`
  (`-1` has determinant `±1`), so non-determinantal position hypotheses exist and are covered.

These are elementary; the content of X-43 is the application in `BsdExp.NonDetEffect`.
-/

open Module

namespace BsdB.PositionSaturation

/-- **Saturation lemma.** For a target `Φ` invariant under a group action, a hypothesis `A`
implies `Φ` at every point iff its saturation `∃ g, A (g • x)` does. -/
theorem forall_imp_iff_saturation {G X : Type*} [Group G] [MulAction G X] (A Φ : X → Prop)
    (hΦ : ∀ (g : G) (x : X), Φ (g • x) ↔ Φ x) :
    (∀ x, A x → Φ x) ↔ ∀ x, (∃ g : G, A (g • x)) → Φ x := by
  constructor
  · rintro h x ⟨g, hg⟩
    exact (hΦ g x).1 (h _ hg)
  · intro h x hx
    exact h x ⟨1, by simpa using hx⟩

section Orbit

variable {K A V : Type*} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- **One orbit.** Two injective linear maps `A → V` into a finite-dimensional space differ by an
automorphism of `V`. -/
theorem exists_linearEquiv_comp_eq {k k' : A →ₗ[K] V} (hk : Function.Injective k)
    (hk' : Function.Injective k') : ∃ g : V ≃ₗ[K] V, (g : V →ₗ[K] V) ∘ₗ k = k' := by
  classical
  let e1 : A ≃ₗ[K] LinearMap.range k := LinearEquiv.ofInjective k hk
  let e2 : A ≃ₗ[K] LinearMap.range k' := LinearEquiv.ofInjective k' hk'
  let e : LinearMap.range k ≃ₗ[K] LinearMap.range k' := e1.symm.trans e2
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range k)
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl (LinearMap.range k')
  have hdim : finrank K C = finrank K C' := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hC
    have h2 := Submodule.finrank_add_eq_of_isCompl hC'
    have h3 := e.finrank_eq
    omega
  let f : C ≃ₗ[K] C' := LinearEquiv.ofFinrankEq C C' hdim
  let g : V ≃ₗ[K] V := (Submodule.prodEquivOfIsCompl _ _ hC).symm.trans
    ((e.prodCongr f).trans (Submodule.prodEquivOfIsCompl _ _ hC'))
  refine ⟨g, LinearMap.ext fun a => ?_⟩
  have hmem : k a ∈ LinearMap.range k := LinearMap.mem_range_self k a
  have h1 : (Submodule.prodEquivOfIsCompl _ _ hC).symm (k a) = (⟨k a, hmem⟩, 0) :=
    Submodule.prodEquivOfIsCompl_symm_apply_left _ _ hC ⟨k a, hmem⟩
  have h2 : e ⟨k a, hmem⟩ = ⟨k' a, LinearMap.mem_range_self k' a⟩ := by
    have : (⟨k a, hmem⟩ : LinearMap.range k) = e1 a := rfl
    apply Subtype.ext
    rw [this]
    simp [e, e2]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, g, LinearEquiv.trans_apply, h1,
    LinearEquiv.prodCongr_apply, h2, map_zero, Submodule.coe_prodEquivOfIsCompl', Submodule.coe_zero,
    add_zero]

/-- **The `GL(V)`-saturation of a hypothesis on an injective map does not depend on the map.** -/
theorem exists_comp_iff {P : (A →ₗ[K] V) → Prop} {k : A →ₗ[K] V} (hk : Function.Injective k) :
    (∃ g : V ≃ₗ[K] V, P ((g : V →ₗ[K] V) ∘ₗ k)) ↔
      ∃ k' : A →ₗ[K] V, Function.Injective k' ∧ P k' := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨_, g.injective.comp hk, hg⟩
  · rintro ⟨k', hk', hP⟩
    obtain ⟨g, hg⟩ := exists_linearEquiv_comp_eq hk hk'
    exact ⟨g, hg ▸ hP⟩

omit [FiniteDimensional K V] in
/-- `-1` has determinant `±1`. -/
theorem det_neg_id_sq : (LinearMap.det (-LinearMap.id : V →ₗ[K] V)) ^ 2 = 1 := by
  rw [show (-LinearMap.id : V →ₗ[K] V) = (-1 : K) • LinearMap.id by simp, LinearMap.det_smul,
    LinearMap.det_id, mul_one, ← pow_mul, mul_comm, pow_mul]
  simp

omit [FiniteDimensional K V] in
/-- **The finest position hypothesis is non-determinantal**: if `2 ≠ 0` in `K` and `k ≠ 0`, the
element `-1` of `SL^±(V)` moves `k`. -/
theorem neg_comp_ne (h2 : (2 : K) ≠ 0) {k : A →ₗ[K] V} (hk : k ≠ 0) :
    (-LinearMap.id : V →ₗ[K] V) ∘ₗ k ≠ k := by
  intro h
  apply hk
  ext a
  have := congrArg (fun φ : A →ₗ[K] V => φ a) h
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply] at this
  have h' : (2 : K) • k a = 0 := by rw [two_smul]; nth_rewrite 1 [← this]; simp
  simpa [h2] using h'

end Orbit

section Gram

variable {K : Type*} [CommRing K] {n : Type*} [Fintype n] [DecidableEq n]

/-- **Gram determinants are `SL^±`-invariant**: moving the lattice with basis matrix `A` by `g`
multiplies the Gram determinant for the form `H` by `det g ^ 2`. -/
theorem det_gram_smul (H A g : Matrix n n K) :
    ((g * A).transpose * H * (g * A)).det = g.det ^ 2 * (A.transpose * H * A).det := by
  simp only [Matrix.transpose_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

/-- **A hypothesis on the lattice acts on a statement about the Gram determinant only through its
`SL^±`-saturation** (its determinantal shadow). -/
theorem det_effect_iff_saturation (H : Matrix n n K) (Ax : Matrix n n K → Prop) (φ : K → Prop) :
    (∀ A, Ax A → φ (A.transpose * H * A).det) ↔
      ∀ A, (∃ g : Matrix n n K, g.det ^ 2 = 1 ∧ Ax (g * A)) → φ (A.transpose * H * A).det := by
  constructor
  · rintro h A ⟨g, hg, hA⟩
    have := h _ hA
    rwa [det_gram_smul, hg, one_mul] at this
  · intro h A hA
    exact h A ⟨1, by simp, by simpa using hA⟩

end Gram

end BsdB.PositionSaturation
