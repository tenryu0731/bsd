/-
The two definitions `WeierstrassCurve.Affine.galoisRepresentation` and
`WeierstrassCurve.Affine.tateShafarevich` below, and the four auxiliary lemmas before them, are copied
verbatim from google-deepmind/formal-conjectures, file
  FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/TateShafarevich.lean
at commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53 (sha256 e4fc1152…c799c46), the pin used by
Left to Solve / open-math-agents. Changes made in this repository (T-01, 2026-12-09): the Lean module
header (`module`, `public import`, `@[expose] public section`) is replaced by plain imports, because
this repository does not use the module system; the import of the formal-conjectures copy of
`ContCohomology.Sha` is replaced by the identical Mathlib file, which our Mathlib pin `5dc1db3`
already contains.
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except
in compliance with the License. You may obtain a copy of the License at
    https://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software distributed under the License
is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express
or implied. See the License for the specific language governing permissions and limitations under
the License.
-/
import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace

/-!
# The Tate–Shafarevich group of an elliptic curve over a number field

This is the definition used by the `formal-conjectures` statement of strong BSD
(`WeierstrassCurve.Affine.NumberField.StrongBSD`) and by every Left to Solve step about `Ш`.
Having the same definition here lets the wall O1 (finiteness of `Ш`) be stated in this repository
about the genuine group, with the same meaning as the reference statement.

The non-singular points over an algebraic closure of `K` carry a discrete Galois representation.
For a number field, `Ш` is the intersection of the kernels of restriction to all infinite and
finite completions (Silverman, *The Arithmetic of Elliptic Curves*, X.4).
-/

@[simp]
lemma Field.absoluteGaloisGroup.one_toAlgHom {K : Type*} [Field K] :
    (1 : Field.absoluteGaloisGroup K).toAlgHom = AlgHom.id K (AlgebraicClosure K) := rfl

@[simp]
lemma Field.absoluteGaloisGroup.mul_toAlgHom {K : Type*} [Field K]
    (σ τ : Field.absoluteGaloisGroup K) :
    (σ * τ).toAlgHom = σ.toAlgHom.comp τ.toAlgHom := rfl

@[simp]
lemma WeierstrassCurve.Affine.Point.map_id' {R S F : Type*} [CommRing R] [CommRing S]
    [Field F] {W' : WeierstrassCurve.Affine R} [DecidableEq F] [Algebra R S] [Algebra R F]
    [Algebra S F] [IsScalarTower R S F] (P : (W'.baseChange F).Point) :
    WeierstrassCurve.Affine.Point.map (AlgHom.id S F) P = P := by
  cases P <;> rfl

lemma ContinuousLinearMap.mk_apply {R S M M₂ : Type*} [Semiring R] [Semiring S]
    {σ : R →+* S} [TopologicalSpace M] [AddCommMonoid M] [TopologicalSpace M₂]
    [AddCommMonoid M₂] [Module R M] [Module S M₂] (toLinearMap : M →ₛₗ[σ] M₂)
    (cont : Continuous toLinearMap.toFun) (m : M) :
    ContinuousLinearMap.mk toLinearMap cont m = toLinearMap m := rfl

namespace WeierstrassCurve.Affine

open ContinuousCohomology IsDedekindDomain NumberField

variable {K : Type*} [Field K] (W : Affine K)

/-- The geometric non-singular points as a topological space. -/
local instance : TopologicalSpace (W⁄(AlgebraicClosure K)).Point := ⊥

/-- The geometric non-singular points equipped with the discrete topology. -/
local instance : DiscreteTopology (W⁄(AlgebraicClosure K)).Point := ⟨rfl⟩

open scoped Classical in
/-- The natural Galois action on geometric non-singular points with their discrete topology.

This uses `AlgebraicClosure K` to match `Field.absoluteGaloisGroup`. For number fields, which are
perfect, an algebraic closure is also a separable closure. Over an imperfect field, the coefficient
module for the usual Galois cohomology of an elliptic curve should use `SeparableClosure K` instead.

TODO: use `SeparableClosure K` for the coefficient field when the API for absolute Galois groups
supports this directly. The automorphism group of the algebraic closure itself gives the usual
absolute Galois group by restriction to the separable closure. -/
noncomputable def galoisRepresentation : TopRep ℤ <| Field.absoluteGaloisGroup K := .of <|
  .ofMonoidHom {
    toFun σ := { __ := (Affine.Point.map (W' := W) σ.toAlgHom).toIntLinearMap }
    map_one' := by ext; simp
    map_mul' σ τ := by ext; simp [ContinuousLinearMap.mk_apply _, Point.map_map] }

/-- The subgroup of the first continuous Galois cohomology group consisting of classes whose
restrictions vanish at every infinite and finite place. When `W.IsElliptic`, this is the classical
Tate--Shafarevich group of `W` over `K`. The construction also applies to the nonsingular locus
of a singular Weierstrass curve. -/
noncomputable def tateShafarevich [NumberField K] :
    AddSubgroup <| continuousCohomology 1 W.galoisRepresentation :=
  ContinuousCohomology.tateShafarevich
      (fun v : InfinitePlace K ↦ v.Completion) W.galoisRepresentation 1 ⊓
    ContinuousCohomology.tateShafarevich
      (fun v : HeightOneSpectrum <| 𝓞 K ↦ v.adicCompletion K) W.galoisRepresentation 1

end WeierstrassCurve.Affine
