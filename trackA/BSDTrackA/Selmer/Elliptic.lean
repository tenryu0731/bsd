import BSDTrackA.Selmer.Kummer
import BSDTrackA.Sha.Defs

/-!
# The genuine `n`-Selmer group of an elliptic curve and the descent sequence (L-30)

For a Weierstrass curve `W` over a number field `K`, `E(K̄)` with its Galois action is the
formal-conjectures/Left to Solve module `W.galoisRepresentation` (`BSDTrackA.Sha.Defs`), and
`W.tateShafarevich` is the genuine `Ш(E/K)` used by formal-conjectures' `StrongBSD`. Here:

* `continuous_orbit` : the Galois action on `E(K̄)` (discrete) has open stabilisers.
* `ratEquiv` : `E(K) ≃ E(K̄)^{G_K}` (needs `K` of characteristic `0`).
* `torsionRep W n` : the Galois module `E[n]`.
* `ellSelmer W n` : **the `n`-Selmer group by local conditions** at all infinite and finite
  places; `ellSelmer_eq` : it is the preimage of `Ш(E/K)` in `H¹(G_K, E[n])`.
* `kummerE`, `shaMap`, `descent_exact_sequence` : the exact sequence
  `0 → E(K)/n → Sel_n(E/K) → Ш(E/K)[n] → 0`.

The only hypothesis is `hdiv : ∀ P : E(K̄), ∃ Q, n • Q = P` (multiplication by `n ≠ 0` is
surjective on `E(K̄)`): a known theorem (Silverman, AEC III.4.2(a): a non-constant isogeny is
surjective), not yet in Mathlib. It is used for the definition of the Kummer map and for
surjectivity onto `Ш[n]`. No conjecture is assumed.

Convention (shared with Mathlib's and formal-conjectures' `Ш`): the decomposition groups act on
`E(K̄)` through `G_{K_v} → G_K`, i.e. local classes live in `H¹(G_{K_v}, E(K̄))`; by Greenberg
approximation this agrees with the classical `H¹(G_{K_v}, E(K̄_v))`, so the Selmer group here is the
classical one under the same convention that makes `W.tateShafarevich` the classical `Ш`.
-/

universe u

set_option linter.unusedSectionVars false

noncomputable section

open scoped Pointwise

open CategoryTheory TopRep ContinuousCohomology WeierstrassCurve WeierstrassCurve.Affine

namespace BSDSelmer.Elliptic

open BSDSelmer.Kummer BSDSelmer.H1

section places

open NumberField IsDedekindDomain

variable {K : Type u} [Field K] [NumberField K]

/-- The restriction maps to the completions at the infinite places. -/
def φInf (v : InfinitePlace K) :
    Field.absoluteGaloisGroup v.Completion →ₜ* Field.absoluteGaloisGroup K :=
  Field.absoluteGaloisGroup.map (algebraMap K v.Completion)

/-- The restriction maps to the completions at the finite places. -/
def φFin (v : HeightOneSpectrum (𝓞 K)) :
    Field.absoluteGaloisGroup (v.adicCompletion K) →ₜ* Field.absoluteGaloisGroup K :=
  Field.absoluteGaloisGroup.map (algebraMap K (v.adicCompletion K))

end places

variable {K : Type u} [Field K] (W : Affine K)

open scoped Classical in
lemma ρ_apply (σ : Field.absoluteGaloisGroup K) (P : W.galoisRepresentation) :
    W.galoisRepresentation.ρ σ P =
      Point.map (W' := W) (σ.toAlgHom : AlgebraicClosure K →ₐ[K] AlgebraicClosure K) P := rfl

instance : DiscreteTopology W.galoisRepresentation := ⟨rfl⟩

/-- Every geometric point has an open stabiliser: the Galois action on `E(K̄)` (discrete) is
continuous orbitwise. -/
lemma continuous_orbit (P : W.galoisRepresentation) :
    Continuous fun σ : Field.absoluteGaloisGroup K => W.galoisRepresentation.ρ σ P := by
  classical
  -- an open subgroup fixing `P`
  obtain ⟨U, hUo, hU⟩ : ∃ U : Subgroup (Field.absoluteGaloisGroup K), IsOpen (U : Set (Field.absoluteGaloisGroup K)) ∧
      ∀ u ∈ U, W.galoisRepresentation.ρ u P = P := by
    rcases P with _ | ⟨x, y, h⟩
    · exact ⟨⊤, by rw [Subgroup.coe_top]; exact isOpen_univ, fun u _ => map_zero _⟩
    · let E := IntermediateField.adjoin K ({x, y} : Set (AlgebraicClosure K))
      have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin_pair
        (Algebra.IsIntegral.isIntegral x) (Algebra.IsIntegral.isIntegral y)
      refine ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen, fun u hu => ?_⟩
      have hx : u.toAlgHom x = x := (IntermediateField.mem_fixingSubgroup_iff E u).1 hu x
        (IntermediateField.subset_adjoin K _ (by simp))
      have hy : u.toAlgHom y = y := (IntermediateField.mem_fixingSubgroup_iff E u).1 hu y
        (IntermediateField.subset_adjoin K _ (by simp))
      show Point.map (W' := W) u.toAlgHom (Point.some _ _ h) = Point.some _ _ h
      rw [Point.map_some]
      simp only [Point.some.injEq]
      exact ⟨hx, hy⟩
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_exists_open]
  intro σ
  refine ⟨σ • (U : Set (Field.absoluteGaloisGroup K)), hUo.leftCoset σ, ⟨1, U.one_mem, mul_one σ⟩, fun τ hτ => ?_⟩
  obtain ⟨u, hu, rfl⟩ := hτ
  show W.galoisRepresentation.ρ (σ * u) P = _
  rw [rho_mul_apply, hU u hu]

variable [DecidableEq K]

/-- `W(K)` and `(W⁄K)(K)` are the same group. -/
def toBC : W.Point →+ (W⁄K).Point := AddMonoidHom.id _

open scoped Classical in
/-- `E(K) → E(K̄)`, the base change of rational points. -/
def ratMap : W.Point →+ W.galoisRepresentation :=
  (Point.map (W' := W) (Algebra.ofId K (AlgebraicClosure K))).comp (toBC W)

open scoped Classical in
lemma ratMap_mem (P : W.Point) : ratMap W P ∈ W.galoisRepresentation.ρ.invariants := by
  rw [ContRepresentation.mem_invariants]
  intro σ
  show Point.map (W' := W) σ.toAlgHom
    (Point.map (W' := W) (Algebra.ofId K (AlgebraicClosure K)) (toBC W P)) = _
  have e : (σ.toAlgHom : AlgebraicClosure K →ₐ[K] AlgebraicClosure K).comp
      (Algebra.ofId K (AlgebraicClosure K)) = Algebra.ofId K (AlgebraicClosure K) :=
    Subsingleton.elim _ _
  rw [Point.map_map, e]; rfl

/-- `E(K) → E(K̄)^{G_K}`, the base change of rational points. -/
def ratPoint : W.Point →+ W.galoisRepresentation.ρ.invariants where
  toFun P := ⟨ratMap W P, ratMap_mem W P⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' P Q := Subtype.ext (map_add _ P Q)

lemma ratPoint_injective : Function.Injective (ratPoint W) := by
  intro P Q h
  classical
  exact Point.map_injective (W' := W) (Algebra.ofId K (AlgebraicClosure K)) (congrArg Subtype.val h)

lemma ratPoint_surjective [CharZero K] : Function.Surjective (ratPoint W) := by
  classical
  rintro ⟨P, hP⟩
  rw [ContRepresentation.mem_invariants] at hP
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨0, rfl⟩
  · have hfix : ∀ σ : Field.absoluteGaloisGroup K, σ.toAlgHom x = x ∧ σ.toAlgHom y = y := by
      intro σ
      have := hP σ
      change Point.map (W' := W) σ.toAlgHom (Point.some _ _ h) = Point.some _ _ h at this
      rw [Point.map_some] at this
      simpa only [Point.some.injEq] using this
    obtain ⟨x₀, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) x).2
      fun σ => (hfix σ).1
    obtain ⟨y₀, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) y).2
      fun σ => (hfix σ).2
    have h₀ : (W⁄K).Nonsingular x₀ y₀ :=
      (W.baseChange_nonsingular (Algebra.ofId K (AlgebraicClosure K)).injective x₀ y₀).1 h
    exact ⟨(Point.some _ _ h₀ : (W⁄K).Point), rfl⟩

/-- `E(K) ≃ E(K̄)^{G_K}`. -/
def ratEquiv [CharZero K] : W.Point ≃+ W.galoisRepresentation.ρ.invariants :=
  AddEquiv.ofBijective (ratPoint W) ⟨ratPoint_injective W, ratPoint_surjective W⟩

lemma ratEquiv_apply [CharZero K] (P : W.Point) : ratEquiv W P = ratPoint W P := rfl

section selmer

open NumberField IsDedekindDomain

variable [NumberField K] (n : ℤ)

/-- The Galois module `E[n] ⊆ E(K̄)`. -/
abbrev torsionRep : TopRep.{u} ℤ (Field.absoluteGaloisGroup K) := A.{u, u, 0} W.galoisRepresentation n

/-- **The `n`-Selmer group** `Sel_n(E/K) ⊆ H¹(G_K, E[n])`: the classes whose restriction to
every completion `K_v` (all infinite and all finite places) lies in the image of the local Kummer
map, i.e. maps to `0` in `H¹(G_{K_v}, E)`. (As in Mathlib's and formal-conjectures' `Ш`, the local
groups act on `E(K̄)` through `G_{K_v} → G_K`; by Greenberg approximation this gives the classical
local condition.) -/
def ellSelmer : AddSubgroup (continuousCohomology.{0, u, u} 1 (torsionRep W n)) :=
  selmerLocal.{u, u, 0, u} W.galoisRepresentation n (φInf (K := K)) ⊓
    selmerLocal.{u, u, 0, u} W.galoisRepresentation n (φFin (K := K))

/-- The map `H¹(G_K, E[n]) → H¹(G_K, E)`. -/
abbrev iStarE : continuousCohomology.{0, u, u} 1 (torsionRep W n) ⟶
    continuousCohomology.{0, u, u} 1 W.galoisRepresentation :=
  iStar.{u, u, 0} W.galoisRepresentation _ (tors_stable.{u, u, 0} W.galoisRepresentation n)

/-- The local-condition `n`-Selmer group is the preimage of the genuine `Ш(E/K)`
(`WeierstrassCurve.Affine.tateShafarevich`, the formal-conjectures definition). -/
theorem ellSelmer_eq : ellSelmer W n = selmerOf.{u, u, 0} n W.tateShafarevich := by
  ext x
  have h1 := congrArg (x ∈ ·) (selmerLocal_eq.{u, u, 0, u} W.galoisRepresentation n (φInf (K := K)))
  have h2 := congrArg (x ∈ ·) (selmerLocal_eq.{u, u, 0, u} W.galoisRepresentation n (φFin (K := K)))
  simp only [eq_iff_iff] at h1 h2
  rw [ellSelmer, AddSubgroup.mem_inf, h1, h2]
  rfl

variable (hdiv : ∀ P : W.galoisRepresentation, ∃ Q, n • Q = P)

include hdiv in
lemma hdivE : ∀ m : W.galoisRepresentation,
    ∃ q : W.galoisRepresentation, (n • q : W.galoisRepresentation) = m := fun m => by
  obtain ⟨Q, hQ⟩ := hdiv m
  exact ⟨Q, hQ⟩

include hdiv in
lemma hdivInvE : ∀ m ∈ W.galoisRepresentation.ρ.invariants,
    ∃ q : W.galoisRepresentation, (n • q : W.galoisRepresentation) = m := fun m _ =>
  hdivE W n hdiv m

/-- **The Kummer map** `δ : E(K) → Sel_n(E/K)`, `P ↦ [σ ↦ σQ - Q]` with `nQ = P`. -/
def kummerE : W.Point →+ selmerOf.{u, u, 0} n W.tateShafarevich :=
  (kummerSel.{u, u, 0} n (continuous_orbit W) (hdivInvE W n hdiv) W.tateShafarevich).comp
    (ratEquiv W).toAddMonoidHom

/-- The map `Sel_n(E/K) → Ш(E/K)`. -/
def shaMap : selmerOf.{u, u, 0} n W.tateShafarevich →+ W.tateShafarevich :=
  selToSha.{u, u, 0} n W.tateShafarevich

/-- The image of the Kummer map lies in the local-condition Selmer group. -/
theorem kummerE_mem_ellSelmer (P : W.Point) :
    (kummerE W n hdiv P : continuousCohomology.{0, u, u} 1 (torsionRep W n)) ∈ ellSelmer W n := by
  rw [ellSelmer_eq]; exact (kummerE W n hdiv P).2

/-- **Injectivity of `E(K)/n → Sel_n(E/K)`**: `δ P = 0` iff `P ∈ n E(K)`. -/
theorem kummerE_eq_zero_iff (P : W.Point) : kummerE W n hdiv P = 0 ↔ ∃ Q : W.Point, n • Q = P := by
  rw [kummerE, AddMonoidHom.comp_apply]
  refine (kummerSel_eq_zero_iff.{u, u, 0} n (continuous_orbit W) (hdivInvE W n hdiv)
    W.tateShafarevich _).trans ?_
  constructor
  · rintro ⟨m₀, hm₀⟩
    refine ⟨(ratEquiv W).symm m₀, (ratEquiv W).injective ?_⟩
    rw [map_zsmul, AddEquiv.apply_symm_apply]
    exact hm₀
  · rintro ⟨Q, rfl⟩
    exact ⟨ratEquiv W Q, (map_zsmul (ratEquiv W) n Q).symm⟩

/-- **Exactness at `Sel_n(E/K)`**: the kernel of `Sel_n → Ш` is the image of `E(K)`. -/
theorem exact_kummerE_shaMap : Function.Exact (kummerE W n hdiv) (shaMap W n) := by
  intro x
  refine (exact_kummerSel_selToSha.{u, u, 0} n (continuous_orbit W) (hdivInvE W n hdiv)
    W.tateShafarevich x).trans ?_
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨(ratEquiv W).symm m, by simp [kummerE]⟩
  · rintro ⟨P, rfl⟩
    exact ⟨ratEquiv W P, rfl⟩

/-- The image of `Sel_n → Ш` is killed by `n`. -/
theorem smul_shaMap (x : selmerOf.{u, u, 0} n W.tateShafarevich) :
    n • (shaMap W n x : continuousCohomology.{0, u, u} 1 W.galoisRepresentation) = 0 := by
  have := smul_selToSha.{u, u, 0} n W.tateShafarevich x
  rw [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id]; exact this

include hdiv in
/-- **Surjectivity of `Sel_n(E/K) → Ш(E/K)[n]`**. -/
theorem shaMap_surjective (t : W.tateShafarevich)
    (ht : n • (t : continuousCohomology.{0, u, u} 1 W.galoisRepresentation) = 0) :
    ∃ x, shaMap W n x = t :=
  selToSha_surjective.{u, u, 0} n (continuous_orbit W) W.tateShafarevich (hdivE W n hdiv) t
    (by rw [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] at ht; exact ht)

/-- **The `n`-descent exact sequence** `0 → E(K)/n → Sel_n(E/K) → Ш(E/K)[n] → 0` for the genuine
Selmer and Tate–Shafarevich groups, given that `E(K̄)` is `n`-divisible. -/
theorem descent_exact_sequence :
    (∀ P : W.Point, kummerE W n hdiv P = 0 ↔ ∃ Q : W.Point, n • Q = P) ∧
    Function.Exact (kummerE W n hdiv) (shaMap W n) ∧
    (∀ x, n • (shaMap W n x : continuousCohomology.{0, u, u} 1 W.galoisRepresentation) = 0) ∧
    (∀ t : W.tateShafarevich,
      n • (t : continuousCohomology.{0, u, u} 1 W.galoisRepresentation) = 0 →
        ∃ x, shaMap W n x = t) :=
  ⟨kummerE_eq_zero_iff W n hdiv, exact_kummerE_shaMap W n hdiv, smul_shaMap W n,
    fun t ht => shaMap_surjective W n hdiv t ht⟩

end selmer

end BSDSelmer.Elliptic
