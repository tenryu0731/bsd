import BsdExp.Conjectures
import BsdB.OrdRank
import BsdB.Polarization
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# X-02: what a virtual structure must supply, and why its existence is BSD itself

Axioms: `BsdExp.Virtual.IsCentralRealization` (`(Det) (Sim) (Cl) (Inj) (Ht)`) and
`BsdExp.Virtual.ClSurj` (`(Surj)`), see `BsdExp/RealizationAxioms.lean`.

Per curve, unconditionally (linear algebra):
* `rank_le_ord`: `(Det) + (Cl) + (Inj)` give `rank W(ℚ) ≤ ord_{s=1} f` (the `(Σ)` half). Neither
  the polarization nor surjectivity is used.
* `ord_eq_rank_iff_clSurj`: for a central realization, `ord_{s=1} f = rank ↔ (Surj)`. So the
  finiteness engine `(Surj)` is exactly the missing half, nothing weaker.
* `finrank_span_range_le`: a finitely generated abelian group spans, under any additive map to a
  real vector space, a subspace of dimension at most its rank (so `(Inj)` is an equality).

Trivial model (`model_isCentralRealization`): if `ord f = n ≥ rank`, take
`V = ℝ^(W(ℚ)/tors basis) ⊕ ℝ^(n - rank)`, `Θ = 1`, `μ = 1`, `B` the dot product and `cl` the
coordinates of `W(ℚ)/tors`. All axioms hold, so as existence statements

* `[AS-04] CentralRealization ↔ [AS-01] BSD`
  (`bsd_of_centralRealization`, `centralRealization_of_bsd`);
* `[AS-05] SigmaRealization ↔ [AS-06] RankLeOrd`
  (`rankLeOrd_of_sigmaRealization`, `sigmaRealization_of_rankLeOrd`).

Reading (log X103–X105): the axioms (and the necessary conditions N1–N10 of `walls-map.md`, which
the trivial model also satisfies) say what a new structure must *do*; they cannot certify that a
structure is new. A non-circular structure must be *defined* without `W(ℚ)` and without
`ord_{s=1}`, and then `(Det)` and `(Cl)` become theorems about that definition.
-/

open Module WeierstrassCurve BSDTrackA

namespace BsdExp.Virtual

/-! ### A finitely generated group spans at most its rank -/

/-- Under an additive map from a finitely generated abelian group `M` to a real vector space, the
real span of the image has dimension at most the rank of `M`. -/
theorem finrank_span_range_le {M V : Type*} [AddCommGroup M] [Module.Finite ℤ M]
    [AddCommGroup V] [Module ℝ V] (g : M →+ V) :
    finrank ℝ (Submodule.span ℝ (Set.range g)) ≤ finrank ℤ M := by
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent ℝ (Set.range g)
  choose m hm using fun x : b => hbs x.2
  have hliZ : LinearIndependent ℤ ((↑) : b → V) :=
    hli.restrict_scalars (by intro a c h; simpa using h)
  have hcomp : ((↑) : b → V) = g.toIntLinearMap ∘ m := by
    funext x; simp [hm x]
  rw [hcomp] at hliZ
  have hliM : LinearIndependent ℤ m := LinearIndependent.of_comp g.toIntLinearMap hliZ
  haveI : Finite b := Cardinal.lt_aleph0_iff_finite.mp hliM.lt_aleph0_of_finite
  haveI : Fintype b := Fintype.ofFinite b
  have h1 : finrank ℝ (Submodule.span ℝ (Set.range ((↑) : b → V))) = Fintype.card b :=
    finrank_span_eq_card hli
  rw [Subtype.range_coe] at h1
  rw [← hspan, h1]
  exact hliM.fintype_card_le_finrank

/-! ### Consequences of the axioms (one curve, no conjecture) -/

section Axioms

variable {W : WeierstrassCurve ℚ} {V : Type*} [AddCommGroup V] [Module ℝ V]
  [FiniteDimensional ℝ V] {f : ℂ → ℂ} {Θ : Module.End ℝ V} {B : LinearMap.BilinForm ℝ V}
  {μ : ℝ} {cl : W.toAffine.Point →+ V}

theorem span_le_eigenspace (h : IsCentralRealization W f Θ B μ cl) :
    Submodule.span ℝ (Set.range cl) ≤ Θ.eigenspace μ := by
  rw [Submodule.span_le]
  rintro _ ⟨P, rfl⟩
  exact Module.End.mem_eigenspace_iff.mpr (h.cl_central P)

/-- **`(Σ)`: rank ≤ order** from `(Det) + (Cl) + (Inj)` alone. -/
theorem rank_le_ord (h : IsCentralRealization W f Θ B μ cl) :
    (mwRank W : ℕ∞) ≤ analyticOrderAt f 1 := by
  rw [h.det]
  exact_mod_cast h.cl_inj.trans ((Submodule.finrank_mono (span_le_eigenspace h)).trans
    (BsdB.OrdRank.geom_le_alg Θ μ))

/-- `(Inj)` is an equality: the image of `W(ℚ)` spans exactly `rank W(ℚ)` dimensions. -/
theorem finrank_span_eq_mwRank [W.IsElliptic] (h : IsCentralRealization W f Θ B μ cl) :
    finrank ℝ (Submodule.span ℝ (Set.range cl)) = mwRank W := by
  haveI := moduleFinite_point W
  exact le_antisymm (finrank_span_range_le cl) h.cl_inj

/-- **`(T)` ⇔ BSD**: for a central realization, the order equals the rank iff the cycle class
spans the central eigenspace. (`→` uses `(Det) (Cl) (Inj)`; `←` uses `(Sim)` and `(Ht)` through
the polarization lemma `BsdB.Polarization.rank_eq_ord_of_positive`.) -/
theorem ord_eq_rank_iff_clSurj [W.IsElliptic] (h : IsCentralRealization W f Θ B μ cl) :
    analyticOrderAt f 1 = (mwRank W : ℕ∞) ↔ ClSurj Θ μ cl := by
  have hspan := finrank_span_eq_mwRank h
  constructor
  · intro hord
    have hmult : Θ.charpoly.rootMultiplicity μ = mwRank W := by
      rw [h.det] at hord
      exact_mod_cast hord
    apply Submodule.eq_of_le_of_finrank_eq (span_le_eigenspace h)
    apply le_antisymm (Submodule.finrank_mono (span_le_eigenspace h))
    rw [hspan, ← hmult]
    exact BsdB.OrdRank.geom_le_alg Θ μ
  · intro hs
    have hpos : ∀ y, Θ y = μ • y → y ≠ 0 → 0 < B y y := fun y hy hy0 =>
      h.ht_pos y (by
        unfold ClSurj at hs
        rw [hs]
        exact Module.End.mem_eigenspace_iff.mpr hy) hy0
    have hss := BsdB.Polarization.rank_eq_ord_of_positive B Θ (μ * μ) μ h.center rfl h.sim hpos
    unfold ClSurj at hs
    rw [h.det, ← hss, ← hs, hspan]

/-- A central realization with `(Surj)` proves the rank part of BSD for `W`. -/
theorem bsdRank_of_clSurj [W.IsElliptic] (h : IsCentralRealization W f Θ B μ cl)
    (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    (hs : ClSurj Θ μ cl) : BSDRank W := by
  unfold BSDRank
  exact ⟨f, hf, hL, (ord_eq_rank_iff_clSurj h).mpr hs⟩

end Axioms

/-! ### The trivial model -/

/-- The standard dot product on `κ → ℝ`. -/
noncomputable def dotForm (κ : Type*) [Fintype κ] : LinearMap.BilinForm ℝ (κ → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => ∑ i, x i * y i)
    (fun x x' y => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c x y => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun x y y' => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c x y => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)

theorem dotForm_apply {κ : Type*} [Fintype κ] (x y : κ → ℝ) :
    dotForm κ x y = ∑ i, x i * y i := rfl

theorem dotForm_pos {κ : Type*} [Fintype κ] (y : κ → ℝ) (hy : y ≠ 0) : 0 < dotForm κ y y := by
  rw [dotForm_apply]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)) ?_
  intro h
  apply hy
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (y i))).mp h.symm i
    (Finset.mem_univ i)
  simpa using this

attribute [local instance] moduleFinite_point

variable (W : WeierstrassCurve ℚ)

/-- `W(ℚ)` modulo torsion (a free `ℤ`-module of rank `mwRank W`). -/
abbrev PointMod := W.toAffine.Point ⧸ Submodule.torsion ℤ W.toAffine.Point

/-- The index set of a basis of `W(ℚ)/tors`. -/
abbrev ModelIdx [W.IsElliptic] := Module.Free.ChooseBasisIndex ℤ (PointMod W)

theorem card_modelIdx [W.IsElliptic] : Fintype.card (ModelIdx W) = mwRank W := by
  rw [← Module.finrank_eq_card_chooseBasisIndex]
  exact finrank_quotient_eq_of_le_torsion le_rfl

/-- The trivial cycle class: coordinates of `W(ℚ)/tors` in the first summand, `0` in the second
(padding to the analytic rank). -/
noncomputable def modelCl [W.IsElliptic] (k : ℕ) :
    W.toAffine.Point →+ (ModelIdx W ⊕ Fin k → ℝ) where
  toFun P := Sum.elim (fun i => ((Module.Free.chooseBasis ℤ (PointMod W)).repr
      (Submodule.Quotient.mk P) i : ℝ)) (fun _ => 0)
  map_zero' := by funext j; cases j <;> simp
  map_add' P Q := by funext j; cases j <;> simp

theorem modelCl_apply [W.IsElliptic] (k : ℕ) (P : W.toAffine.Point) :
    modelCl W k P = Sum.elim (fun i => ((Module.Free.chooseBasis ℤ (PointMod W)).repr
      (Submodule.Quotient.mk P) i : ℝ)) (fun _ => 0) := rfl

theorem modelCl_lift [W.IsElliptic] (k : ℕ) (i : ModelIdx W) (P : W.toAffine.Point)
    (hP : (Submodule.torsion ℤ W.toAffine.Point).mkQ P =
      Module.Free.chooseBasis ℤ (PointMod W) i) :
    modelCl W k P = Pi.basisFun ℝ (ModelIdx W ⊕ Fin k) (Sum.inl i) := by
  classical
  rw [Submodule.mkQ_apply] at hP
  rw [Pi.basisFun_apply, modelCl_apply, hP, Basis.repr_self]
  funext j
  rcases j with i' | j'
  · by_cases h : i = i'
    · subst h
      simp
    · simp [Finsupp.single_apply, Pi.single_apply, h, Ne.symm h]
  · simp [Pi.single_apply]

/-- **The trivial model.** If `ord f = n ≥ rank W(ℚ)`, then `V = ℝ^(rank) ⊕ ℝ^(n - rank)` with
`Θ = 1`, `μ = 1`, the dot product and the coordinates of `W(ℚ)/tors` satisfy every axiom of a
central realization. -/
theorem model_isCentralRealization [W.IsElliptic] {f : ℂ → ℂ} {n : ℕ}
    (hord : analyticOrderAt f 1 = (n : ℕ∞)) (hr : mwRank W ≤ n) :
    IsCentralRealization W f (1 : Module.End ℝ (ModelIdx W ⊕ Fin (n - mwRank W) → ℝ))
      (dotForm _) 1 (modelCl W (n - mwRank W)) where
  det := by
    rw [hord, LinearMap.charpoly_one, ← Polynomial.C_1, Polynomial.rootMultiplicity_X_sub_C_pow,
      Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, card_modelIdx]
    congr 1
    omega
  center := one_ne_zero
  sim := fun x y => by simp
  cl_central := fun P => by simp
  cl_inj := by
    classical
    choose P hP using fun i : ModelIdx W =>
      (Submodule.torsion ℤ W.toAffine.Point).mkQ_surjective
        (Module.Free.chooseBasis ℤ (PointMod W) i)
    have hle : Submodule.span ℝ (Set.range
        (Pi.basisFun ℝ (ModelIdx W ⊕ Fin (n - mwRank W)) ∘ Sum.inl)) ≤
        Submodule.span ℝ (Set.range (modelCl W (n - mwRank W))) := by
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨P i, modelCl_lift W _ i (P i) (hP i)⟩
    have hli : LinearIndependent ℝ
        (Pi.basisFun ℝ (ModelIdx W ⊕ Fin (n - mwRank W)) ∘ Sum.inl) :=
      (Pi.basisFun ℝ _).linearIndependent.comp _ Sum.inl_injective
    have := Submodule.finrank_mono hle
    rw [finrank_span_eq_card hli, card_modelIdx] at this
    exact this
  ht_pos := fun y _ hy => dotForm_pos y hy

/-! ### The equivalences (experimental theorems) -/

/-- **[AS-04] ⇒ [AS-01]**: if every elliptic curve has a central realization with surjective
cycle class, the rank part of BSD holds. Assumes `[AS-04] Conj.CentralRealization`. -/
theorem bsd_of_centralRealization (h : Conj.CentralRealization) : Conj.BSD := by
  unfold Conj.CentralRealization at h
  show ∀ W : WeierstrassCurve ℚ, W.IsElliptic → BSDRank W
  intro W hW
  haveI := hW
  obtain ⟨f, hf, hL, V, i1, i2, i3, Θ, B, μ, cl, hR, hS⟩ := h W hW
  exact bsdRank_of_clSurj hR hf hL hS

/-- **[AS-01] ⇒ [AS-04]**: BSD produces a central realization (the trivial model), so
`[AS-04]` is a restatement of BSD. Assumes `[AS-01] Conj.BSD`. -/
theorem centralRealization_of_bsd (h : Conj.BSD) : Conj.CentralRealization := by
  have h' : ∀ W : WeierstrassCurve ℚ, W.IsElliptic → BSDRank W := h
  unfold Conj.CentralRealization
  intro W hW
  haveI := hW
  have hW' := h' W hW
  unfold BSDRank at hW'
  obtain ⟨f, hf, hL, hord⟩ := hW'
  have hR := model_isCentralRealization W hord le_rfl
  exact ⟨f, hf, hL, (ModelIdx W ⊕ Fin (mwRank W - mwRank W) → ℝ), inferInstance, inferInstance,
    inferInstance, 1, dotForm _, 1, modelCl W _, hR, (ord_eq_rank_iff_clSurj hR).mp hord⟩

/-- **[AS-05] ⇒ [AS-06]**: realizations without `(Surj)` give `rank ≤ ord`.
Assumes `[AS-05] Conj.SigmaRealization`. -/
theorem rankLeOrd_of_sigmaRealization (h : Conj.SigmaRealization) : Conj.RankLeOrd := by
  unfold Conj.SigmaRealization at h
  unfold Conj.RankLeOrd
  intro W hW
  obtain ⟨f, hf, hL, V, i1, i2, i3, Θ, B, μ, cl, hR⟩ := h W hW
  refine ⟨f, hf, hL, Θ.charpoly.rootMultiplicity μ, hR.det, ?_⟩
  have := rank_le_ord hR
  rw [hR.det] at this
  exact_mod_cast this

/-- **[AS-06] ⇒ [AS-05]**: `rank ≤ ord` produces a realization (the trivial model, padded).
Assumes `[AS-06] Conj.RankLeOrd`. -/
theorem sigmaRealization_of_rankLeOrd (h : Conj.RankLeOrd) : Conj.SigmaRealization := by
  unfold Conj.RankLeOrd at h
  unfold Conj.SigmaRealization
  intro W hW
  haveI := hW
  obtain ⟨f, hf, hL, n, hord, hr⟩ := h W hW
  exact ⟨f, hf, hL, (ModelIdx W ⊕ Fin (n - mwRank W) → ℝ), inferInstance, inferInstance,
    inferInstance, 1, dotForm _, 1, modelCl W _, model_isCentralRealization W hord hr⟩

end BsdExp.Virtual
