import BsdExp.Conjectures
import BSDTrackA.ConditionalGlobal
import BsdB.OrdRank
import BsdB.TateSkeleton
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# X-08: the `p`-adic route to the rank part of BSD, with every hypothesis named

For an elliptic curve `W/ℚ` and a good ordinary prime `p`, the classical chain
(Mazur, Schneider, Perrin-Riou, Kato, Skinner–Urban) reads

  `ord_{s=1} L(W,s) = ord_{T=0} L_p`            (`W2-ord`, `[AS-15]`)
  `                 = ord_{T=0} char_Λ(X_∞)`     (main conjecture, `[AS-12]`)
  `                 = dim coker(T | X_∞ ⊗ ℚ_p)`  (no Jordan block at `T = 0`: Schneider, `[AS-13]`)
  `                 = dim V_p Sel_{p^∞}(W/ℚ)`    (Mazur's control theorem)
  `                 = rank W(ℚ)`                 (`Ш[p^∞]` finite, `[AS-14]`).

This file proves the chain in Lean with each open input a separate hypothesis
(`BsdExp.Conj.*`), and the known theorems of Iwasawa theory collected in one predicate
`IwasawaInputs` on the data. Main results:

* `bsdRank_of_padic`: `[AS-12] ∧ [AS-13] ∧ [AS-14] ∧ [AS-15] ⇒ BSDRank W` (any rank).
* `w2Ord_of_bsdRank`: `BSDRank W ∧ [AS-12] ∧ [AS-13] ∧ [AS-14] ⇒ [AS-15]`. So `W2-ord` is
  equivalent to `BSDRank W` modulo the three `p`-adic conjectures: it is the whole residual, and it
  is BSD-hard (procedure 17 of the walls map).
* `mwRank_le_order_of_kato`: Kato's divisibility `[AS-11]` alone gives `rank ≤ ord_{T=0} L_p`
  (a known theorem; sanity check of the data).
* `padicBSD_of_imc_schneider_sha`: `[AS-12] ∧ [AS-13] ∧ [AS-14] ⇒ ord_{T=0} L_p = rank`.
* `sha_schneider_of_padicRankUpper`: `[AS-11] ∧ [AS-16] ⇒ [AS-14] ∧ [AS-13]` and
  `ord_{T=0} L_p = rank`. So for a single `(W, p)` the inequality `ord L_p ≤ rank`, which can be
  certified numerically, gives finiteness of `Ш[p^∞]` and Schneider's conjecture.
* `bsdRank_of_kato_padicRankUpper_w2Ord`: `[AS-11] ∧ [AS-16] ∧ [AS-15] ⇒ BSDRank W`, the reduced
  assumption set (the main conjecture and Schneider are not needed as separate inputs).
* `rankLeOrd_of_kato_of_w2OrdGe`: Kato and the half `ord_{T=0} L_p ≤ ord_{s=1} L` of `W2-ord` give
  `rank ≤ ord_{s=1} L` (the BSD-hard half `[AS-06]` for `W`).

**What Lean checks and what it does not.** Mathlib has no Selmer groups, Iwasawa modules or
`p`-adic L-functions. The data `(V, T, Sel, kummer, height, charSeries, Lp)` are abstract and
stand for `(X_∞ ⊗ ℚ_p, γ - 1, V_p Sel_{p^∞}(W/ℚ), Kummer map, cyclotomic p-adic height,
char_Λ X_∞, L_p)`. The real Mathlib objects are `W`, `W(ℚ)`, `mwRank`, `W.LSeries`,
`analyticOrderAt`, `ℚ_[p]`, `ℤ_[p]`, `PowerSeries`. Lean checks the deductions; that the abstract
data are the true objects and satisfy `IwasawaInputs` is a citation (each field below), not a
Lean check.
-/

open Module TensorProduct

namespace BsdExp.PadicRoute

/-! ### Linear algebra over a field -/

section Field

variable {K : Type*} [Field K]
  {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {S : Type*} [AddCommGroup S] [Module K S] [FiniteDimensional K S]
  {P : Type*} [AddCommGroup P] [Module K P]

/-- `ker T = coker T` in dimension (finite-dimensional rank–nullity). -/
theorem finrank_ker_eq_finrank_quot (T : Module.End K V) :
    finrank K (LinearMap.ker T) = finrank K (V ⧸ LinearMap.range T) := by
  have h1 := (LinearMap.range T).finrank_quotient_add_finrank
  have h2 := LinearMap.finrank_range_add_finrank_ker T
  omega

/-- Geometric = algebraic multiplicity of `0` iff `T` has no Jordan block at `0`, with the
geometric side written as `dim coker T`. -/
theorem finrank_quot_eq_iff_noJordan (T : Module.End K V) :
    finrank K (V ⧸ LinearMap.range T) = T.charpoly.rootMultiplicity 0 ↔
      ∀ v : V, T (T v) = 0 → T v = 0 := by
  rw [← finrank_ker_eq_finrank_quot, ← Module.End.eigenspace_zero T,
    BsdB.OrdRank.geom_eq_alg_iff_semisimple]
  simp

/-- **Schneider's mechanism.** If the Bockstein `ker T → coker T` is identified (through
`ι : S ≃ ker T` and `ctrl : coker T ≃ S^*`) with a bilinear form `hS` on `S`, and `hS` has trivial
left kernel, then `T` has no Jordan block at `0`. -/
theorem noJordan_of_sepLeft (T : Module.End K V)
    (ctrl : (V ⧸ LinearMap.range T) ≃ₗ[K] Module.Dual K S) (ι : S ≃ₗ[K] LinearMap.ker T)
    (hS : LinearMap.BilinForm K S)
    (hb : ∀ x y, ctrl (Submodule.Quotient.mk (ι x : V)) y = hS x y)
    (hnd : LinearMap.SeparatingLeft hS) :
    ∀ v : V, T (T v) = 0 → T v = 0 := by
  intro v hv
  have hk : T v ∈ LinearMap.ker T := hv
  have hx : ι.symm ⟨T v, hk⟩ = 0 := by
    refine hnd _ fun y => ?_
    rw [← hb, LinearEquiv.apply_symm_apply]
    have h0 : (Submodule.Quotient.mk (T v) : V ⧸ LinearMap.range T) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 ⟨v, rfl⟩
    show ctrl (Submodule.Quotient.mk (T v)) y = 0
    rw [h0, map_zero, LinearMap.zero_apply]
  have hk0 : (⟨T v, hk⟩ : LinearMap.ker T) = 0 := by
    have := congrArg ι hx
    rwa [LinearEquiv.apply_symm_apply, map_zero] at this
  simpa using congrArg Subtype.val hk0

/-- Converse of `noJordan_of_sepLeft`: no Jordan block at `0` makes the Bockstein form
left-separating. -/
theorem sepLeft_of_noJordan (T : Module.End K V)
    (ctrl : (V ⧸ LinearMap.range T) ≃ₗ[K] Module.Dual K S) (ι : S ≃ₗ[K] LinearMap.ker T)
    (hS : LinearMap.BilinForm K S)
    (hb : ∀ x y, ctrl (Submodule.Quotient.mk (ι x : V)) y = hS x y)
    (hJ : ∀ v : V, T (T v) = 0 → T v = 0) :
    LinearMap.SeparatingLeft hS := by
  intro x hx
  have hq : (Submodule.Quotient.mk (ι x : V) : V ⧸ LinearMap.range T) = 0 := by
    apply ctrl.injective
    rw [map_zero]
    ext y
    rw [hb, LinearMap.zero_apply]
    exact hx y
  obtain ⟨v, hv⟩ := (Submodule.Quotient.mk_eq_zero _).1 hq
  have hker : T (ι x : V) = 0 := (ι x).2
  have hTv : T v = 0 := hJ v (by rw [hv]; exact hker)
  have h0 : (ι x : V) = 0 := by rw [← hv, hTv]
  have h0' : ι x = 0 := Subtype.ext h0
  simpa using congrArg ι.symm h0'

/-- The height on `P` and the Bockstein form on `S` agree through `κ : P → S`; if `κ` is
surjective and the height has trivial left kernel, so has the Bockstein form. -/
theorem sepLeft_of_height (κ : P →ₗ[K] S) (hκs : Function.Surjective κ)
    (hS : LinearMap.BilinForm K S) (h : LinearMap.BilinForm K P)
    (hc : ∀ a b, hS (κ a) (κ b) = h a b) (hnd : LinearMap.SeparatingLeft h) :
    LinearMap.SeparatingLeft hS := by
  intro x hx
  obtain ⟨a, rfl⟩ := hκs x
  have : a = 0 := hnd a fun b => by rw [← hc]; exact hx _
  rw [this, map_zero]

/-- Conversely, a left-separating Bockstein form and an injective `κ` make a symmetric height
non-degenerate (if `κ` is also surjective). -/
theorem nondegenerate_of_sepLeft (κ : P →ₗ[K] S) (hκi : Function.Injective κ)
    (hS : LinearMap.BilinForm K S) (h : LinearMap.BilinForm K P)
    (hc : ∀ a b, hS (κ a) (κ b) = h a b) (hsymm : ∀ a b, h a b = h b a)
    (hκs : Function.Surjective κ) (hnd : LinearMap.SeparatingLeft hS) :
    LinearMap.BilinForm.Nondegenerate h := by
  have hl : LinearMap.SeparatingLeft h := by
    intro a ha
    apply hκi
    rw [map_zero]
    refine hnd _ fun y => ?_
    obtain ⟨b, rfl⟩ := hκs y
    rw [hc]
    exact ha b
  show LinearMap.SeparatingLeft h ∧ LinearMap.SeparatingRight h
  exact ⟨hl, fun b hb => hl b fun a => by rw [hsymm]; exact hb a⟩

/-- Dimension count `dim P ≤ dim coker T ≤ mult_0 charpoly T` from an injective Kummer map and
the control isomorphism `coker T ≃ S^*` (the Iwasawa form of Tate's inequality). -/
theorem finrank_le_rootMultiplicity (T : Module.End K V)
    (ctrl : (V ⧸ LinearMap.range T) ≃ₗ[K] Module.Dual K S) (κ : P →ₗ[K] S)
    (hκi : Function.Injective κ) :
    finrank K P ≤ finrank K (V ⧸ LinearMap.range T) ∧
      finrank K (V ⧸ LinearMap.range T) ≤ T.charpoly.rootMultiplicity 0 := by
  refine ⟨?_, BsdB.TateSkeleton.finrank_quotient_range_le_rootMultiplicity_zero T⟩
  rw [ctrl.finrank_eq, Subspace.dual_finrank_eq]
  exact LinearMap.finrank_le_finrank_of_injective hκi

end Field

/-! ### Dimension of `K ⊗ W(ℚ)` and orders of power series -/

/-- `dim_K (K ⊗_ℤ W(ℚ)) = rank W(ℚ)` for a field `K` of characteristic `0` (e.g. `ℚ_p`). -/
theorem finrank_tensor_point (W : WeierstrassCurve ℚ) (K : Type*) [Field K] [CharZero K] :
    finrank K (K ⊗[ℤ] W.toAffine.Point) = BSDTrackA.mwRank W := by
  have e := TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ K K W.toAffine.Point
  rw [← e.finrank_eq, Module.finrank_baseChange, BSDTrackA.finrank_rat_tensor]
  rfl

/-- The order at `0` of a nonzero polynomial, as a power series, is its root multiplicity at `0`. -/
theorem order_coe_polynomial {R : Type*} [CommRing R] [IsDomain R] (g : Polynomial R)
    (hg : g ≠ 0) : PowerSeries.order (g : PowerSeries R) = (g.rootMultiplicity 0 : ℕ∞) := by
  rw [Polynomial.rootMultiplicity_eq_natTrailingDegree', PowerSeries.order_eq_nat]
  refine ⟨?_, fun i hi => ?_⟩
  · rw [Polynomial.coeff_coe]
    exact Polynomial.trailingCoeff_ne_zero.mpr hg
  · rw [Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hi

/-- The order of `u · c · g` (unit, nonzero constant, polynomial) is the root multiplicity of `g`
at `0`. -/
theorem order_unit_mul_C_mul {R : Type*} [CommRing R] [IsDomain R] (u : (PowerSeries R)ˣ)
    (c : R) (hc : c ≠ 0) (g : Polynomial R) (hg : g ≠ 0) :
    PowerSeries.order ((u : PowerSeries R) * PowerSeries.C c * (g : PowerSeries R)) =
      (g.rootMultiplicity 0 : ℕ∞) := by
  have hC : PowerSeries.order (PowerSeries.C c : PowerSeries R) = ((0 : ℕ) : ℕ∞) :=
    PowerSeries.order_eq_nat.2
      ⟨by rw [PowerSeries.coeff_zero_C]; exact hc, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  rw [PowerSeries.order_mul, PowerSeries.order_mul, PowerSeries.order_zero_of_isUnit u.isUnit,
    hC, order_coe_polynomial g hg]
  simp

/-! ### The known theorems of Iwasawa theory, as one predicate on the data -/

/-- **The known inputs** for `(W, p)`, `p` good ordinary, as properties of the abstract data
`V = X_∞ ⊗ ℚ_p` with `T = γ - 1`, `Sel = V_p Sel_{p^∞}(W/ℚ)`, `kummer`, `height`, `charSeries`.
All fields are theorems in the literature (citations recalled from memory, not re-checked):

* `structure_thm`: the structure theorem for finitely generated torsion `Λ`-modules (`X_∞` is
  `Λ`-torsion by Kato): `char_Λ(X_∞) = (p^μ · g)` with `g ∈ ℤ_p[T]` the characteristic polynomial of
  `T` on `X_∞ ⊗ ℚ_p` (a product of distinguished polynomials). We allow any nonzero constant
  `c` (`= p^μ`) and any unit `u` of `Λ`.
* `kummer_injective`: `W(ℚ) ⊗ ℚ_p/ℤ_p ↪ Sel_{p^∞}(W/ℚ)`, hence injectivity after `V_p`.
* `bockstein`: Mazur's control theorem gives `ctrl : (X_∞)_Γ ⊗ ℚ_p ≃ (V_p Sel)^*`; Schneider
  (Invent. Math. 79 (1985)) and Perrin-Riou (Invent. Math. 109 (1992)) describe the `p`-adic height
  on the Selmer group as the Bockstein `X_∞^Γ → (X_∞)_Γ`, i.e. a form `hSel` on `Sel` with
  `ctrl [ι x] = hSel x ·` for an identification `ι : Sel ≃ ker T`, and `hSel` restricts to the
  height on `W(ℚ)` through `kummer`. Checked (X-08, via Ray arXiv:2206.06296 Thm 3.4): Schneider,
  Invent. Math. 79 (1985) Thm 2′ proves that `Ш[p^∞]` finite and `R_p ≠ 0` give
  `ord_{T=0} char = rank`, the consequence used in `padicBSD_of_imc_schneider_sha`. The Bockstein
  form of the identification, used in both directions (also in
  `sha_schneider_of_padicRankUpper`), is Perrin-Riou's semisimplicity description (generalized in
  Howard arXiv:1202.6343 §4); its exact published form was **not** re-checked.
* `height_symm`: the cyclotomic `p`-adic height is symmetric. -/
structure IwasawaInputs (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
    (T : Module.End ℚ_[p] V) (charSeries : PowerSeries ℤ_[p])
    {Sel : Type*} [AddCommGroup Sel] [Module ℚ_[p] Sel]
    (kummer : ℚ_[p] ⊗[ℤ] W.toAffine.Point →ₗ[ℚ_[p]] Sel)
    (height : LinearMap.BilinForm ℚ_[p] (ℚ_[p] ⊗[ℤ] W.toAffine.Point)) : Prop where
  structure_thm : ∃ (c : ℤ_[p]) (u : (PowerSeries ℤ_[p])ˣ) (g : Polynomial ℤ_[p]),
    c ≠ 0 ∧ charSeries = (u : PowerSeries ℤ_[p]) * PowerSeries.C c * (g : PowerSeries ℤ_[p]) ∧
      g.map (algebraMap ℤ_[p] ℚ_[p]) = T.charpoly
  kummer_injective : Function.Injective kummer
  bockstein : ∃ (ctrl : (V ⧸ LinearMap.range T) ≃ₗ[ℚ_[p]] Module.Dual ℚ_[p] Sel)
    (ι : Sel ≃ₗ[ℚ_[p]] LinearMap.ker T) (hSel : LinearMap.BilinForm ℚ_[p] Sel),
      (∀ x y, ctrl (Submodule.Quotient.mk (ι x : V)) y = hSel x y) ∧
        ∀ a b, hSel (kummer a) (kummer b) = height a b
  height_symm : ∀ a b, height a b = height b a

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℚ}
  {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
  {Sel : Type*} [AddCommGroup Sel] [Module ℚ_[p] Sel] [FiniteDimensional ℚ_[p] Sel]
  {T : Module.End ℚ_[p] V} {charSeries Lp : PowerSeries ℤ_[p]}
  {kummer : ℚ_[p] ⊗[ℤ] W.toAffine.Point →ₗ[ℚ_[p]] Sel}
  {height : LinearMap.BilinForm ℚ_[p] (ℚ_[p] ⊗[ℤ] W.toAffine.Point)}

/-- `ord_{T=0} char_Λ(X_∞)` is the multiplicity of `0` in the characteristic polynomial of `T`. -/
theorem order_charSeries (hI : IwasawaInputs W p T charSeries kummer height) :
    charSeries.order = (T.charpoly.rootMultiplicity 0 : ℕ∞) := by
  obtain ⟨c, u, g, hc, rfl, hg⟩ := hI.structure_thm
  have hinj : Function.Injective (algebraMap ℤ_[p] ℚ_[p]) := IsFractionRing.injective ℤ_[p] ℚ_[p]
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hg
    exact (LinearMap.charpoly_monic T).ne_zero hg.symm
  rw [order_unit_mul_C_mul u c hc g hg0, Polynomial.eq_rootMultiplicity_map hinj 0, hg, map_zero]

/-- `rank W(ℚ) ≤ dim coker T ≤ ord_{T=0} char_Λ(X_∞)` (known: control theorem and Kummer). -/
theorem mwRank_le_finrank_quot_le (hI : IwasawaInputs W p T charSeries kummer height) :
    BSDTrackA.mwRank W ≤ finrank ℚ_[p] (V ⧸ LinearMap.range T) ∧
      finrank ℚ_[p] (V ⧸ LinearMap.range T) ≤ T.charpoly.rootMultiplicity 0 := by
  obtain ⟨ctrl, _, _, _, _⟩ := hI.bockstein
  have h := finrank_le_rootMultiplicity T ctrl kummer hI.kummer_injective
  rw [finrank_tensor_point] at h
  exact h

/-- Order of a power series under an associate. -/
theorem order_eq_of_imc (h : Conj.IMC charSeries Lp) : Lp.order = charSeries.order := by
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.1 h
  rw [← hu, PowerSeries.order_mul, PowerSeries.order_zero_of_isUnit u.isUnit, add_zero]

/-- **Kato ⇒ `rank ≤ ord_{T=0} L_p`** (a known theorem; sanity check of the data). -/
theorem mwRank_le_order_of_kato (hI : IwasawaInputs W p T charSeries kummer height)
    (hK : Conj.KatoDivisibility charSeries Lp) :
    (BSDTrackA.mwRank W : ℕ∞) ≤ Lp.order := by
  obtain ⟨h1, h2⟩ := mwRank_le_finrank_quot_le hI
  obtain ⟨q, rfl⟩ := hK
  rw [PowerSeries.order_mul, order_charSeries hI]
  exact le_trans (by exact_mod_cast h1.trans h2) le_self_add

/-- **`p`-adic BSD, rank part**: `[AS-12] ∧ [AS-13] ∧ [AS-14] ⇒ ord_{T=0} L_p = rank`. -/
theorem padicBSD_of_imc_schneider_sha (hI : IwasawaInputs W p T charSeries kummer height)
    (hIMC : Conj.IMC charSeries Lp) (hSch : Conj.Schneider W height)
    (hSha : Conj.ShaPrimaryFinite W kummer) :
    Lp.order = (BSDTrackA.mwRank W : ℕ∞) := by
  obtain ⟨ctrl, ι, hSel, hb, hc⟩ := hI.bockstein
  have hSch' : LinearMap.SeparatingLeft height :=
    (show LinearMap.SeparatingLeft height ∧ LinearMap.SeparatingRight height from hSch).1
  have hS : LinearMap.SeparatingLeft hSel := sepLeft_of_height kummer hSha hSel height hc hSch'
  have hJ := noJordan_of_sepLeft T ctrl ι hSel hb hS
  have heq := (finrank_quot_eq_iff_noJordan T).2 hJ
  have hdim : finrank ℚ_[p] (V ⧸ LinearMap.range T) = BSDTrackA.mwRank W := by
    rw [ctrl.finrank_eq, Subspace.dual_finrank_eq, ← finrank_tensor_point W ℚ_[p]]
    exact (LinearEquiv.ofBijective kummer ⟨hI.kummer_injective, hSha⟩).finrank_eq.symm
  rw [order_eq_of_imc hIMC, order_charSeries hI, ← heq, hdim]

/-- **Main theorem (X-08).** If the Iwasawa main conjecture `[AS-12]`, Schneider's conjecture
`[AS-13]`, finiteness of `Ш[p^∞]` `[AS-14]` and `W2-ord` `[AS-15]` hold for `(W, p)` (with the known
inputs `IwasawaInputs`), then the rank part of BSD holds for `W`, for any rank. -/
theorem bsdRank_of_padic (hI : IwasawaInputs W p T charSeries kummer height)
    (hIMC : Conj.IMC charSeries Lp) (hSch : Conj.Schneider W height)
    (hSha : Conj.ShaPrimaryFinite W kummer) (hW2 : Conj.W2Ord W Lp) :
    BSDTrackA.BSDRank W := by
  obtain ⟨f, hf, hL, hord⟩ := hW2
  exact ⟨f, hf, hL, by rw [hord, padicBSD_of_imc_schneider_sha hI hIMC hSch hSha]⟩

/-- **Converse.** Modulo the three `p`-adic conjectures, `BSDRank W` gives `W2-ord`. With
`bsdRank_of_padic`: `W2-ord ⇔ BSDRank W` under `[AS-12] ∧ [AS-13] ∧ [AS-14]`. -/
theorem w2Ord_of_bsdRank (hI : IwasawaInputs W p T charSeries kummer height)
    (hIMC : Conj.IMC charSeries Lp) (hSch : Conj.Schneider W height)
    (hSha : Conj.ShaPrimaryFinite W kummer) (hB : BSDTrackA.BSDRank W) :
    Conj.W2Ord W Lp := by
  obtain ⟨f, hf, hL, hord⟩ := hB
  exact ⟨f, hf, hL, by rw [hord, padicBSD_of_imc_schneider_sha hI hIMC hSch hSha]⟩

/-- **Reduction of the `p`-adic inputs.** Kato's divisibility `[AS-11]` and `ord_{T=0} L_p ≤ rank`
`[AS-16]` give finiteness of `Ш[p^∞]` `[AS-14]`, Schneider's conjecture `[AS-13]`, and
`ord_{T=0} L_p = rank`. -/
theorem sha_schneider_of_padicRankUpper (hI : IwasawaInputs W p T charSeries kummer height)
    (hK : Conj.KatoDivisibility charSeries Lp) (hU : Conj.PadicRankUpper W Lp) :
    Conj.ShaPrimaryFinite W kummer ∧ Conj.Schneider W height ∧
      Lp.order = (BSDTrackA.mwRank W : ℕ∞) := by
  obtain ⟨ctrl, ι, hSel, hb, hc⟩ := hI.bockstein
  have hlow := mwRank_le_order_of_kato hI hK
  have hEq : Lp.order = (BSDTrackA.mwRank W : ℕ∞) := le_antisymm hU hlow
  -- the chain `rank ≤ dim Sel = dim coker T ≤ mult_0 = ord char ≤ ord L_p = rank` collapses
  obtain ⟨q, rfl⟩ := hK
  have hmul : (charSeries * q).order = charSeries.order + q.order := PowerSeries.order_mul _ _
  have hchar : (T.charpoly.rootMultiplicity 0 : ℕ∞) ≤ BSDTrackA.mwRank W := by
    rw [← order_charSeries hI, ← hEq, hmul]
    exact le_self_add
  have hchar' : T.charpoly.rootMultiplicity 0 ≤ BSDTrackA.mwRank W := by exact_mod_cast hchar
  obtain ⟨h1, h2⟩ := mwRank_le_finrank_quot_le hI
  have hq : finrank ℚ_[p] (V ⧸ LinearMap.range T) = T.charpoly.rootMultiplicity 0 := by omega
  have hSelDim : finrank ℚ_[p] (ℚ_[p] ⊗[ℤ] W.toAffine.Point) = finrank ℚ_[p] Sel := by
    rw [finrank_tensor_point, ← Subspace.dual_finrank_eq, ← ctrl.finrank_eq]
    omega
  have : FiniteDimensional ℚ_[p] (ℚ_[p] ⊗[ℤ] W.toAffine.Point) :=
    Module.Finite.of_injective kummer hI.kummer_injective
  have hsurj : Function.Surjective kummer :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hSelDim).1 hI.kummer_injective
  have hJ := (finrank_quot_eq_iff_noJordan T).1 hq
  have hS := sepLeft_of_noJordan T ctrl ι hSel hb hJ
  exact ⟨hsurj, nondegenerate_of_sepLeft kummer hI.kummer_injective hSel height hc
    hI.height_symm hsurj hS, hEq⟩

/-- **Reduced assumption set.** Kato's divisibility `[AS-11]` (known), `ord_{T=0} L_p ≤ rank`
`[AS-16]` and `W2-ord` `[AS-15]` give the rank part of BSD for `W`. The main conjecture and
Schneider's conjecture are not separate inputs. -/
theorem bsdRank_of_kato_padicRankUpper_w2Ord (hI : IwasawaInputs W p T charSeries kummer height)
    (hK : Conj.KatoDivisibility charSeries Lp) (hU : Conj.PadicRankUpper W Lp)
    (hW2 : Conj.W2Ord W Lp) : BSDTrackA.BSDRank W := by
  obtain ⟨f, hf, hL, hord⟩ := hW2
  exact ⟨f, hf, hL, by rw [hord, (sha_schneider_of_padicRankUpper hI hK hU).2.2]⟩

/-- **The `≥` half of `W2-ord` is as strong as the BSD-hard half `rank ≤ ord`.** With Kato's
divisibility (known), `ord_{T=0} L_p ≤ ord_{s=1} L(W,s)` gives `rank ≤ ord_{s=1} L(W,s)`. -/
theorem rankLeOrd_of_kato_of_w2OrdGe (hI : IwasawaInputs W p T charSeries kummer height)
    (hK : Conj.KatoDivisibility charSeries Lp) (f : ℂ → ℂ)
    (hge : Lp.order ≤ analyticOrderAt f 1) :
    (BSDTrackA.mwRank W : ℕ∞) ≤ analyticOrderAt f 1 :=
  (mwRank_le_order_of_kato hI hK).trans hge

end BsdExp.PadicRoute
