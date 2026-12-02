import BsdExp.Conjectures
import BSDTrackA.ConditionalGlobal
import BsdB.OrdRank
import BsdB.TateSkeleton
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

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

L-08 (insertion points for procedure 22 of the walls map):
* `[AS-11]` is now Kato's divisibility in `Λ[1/p]` (`p^k L_p = char · q`), the form Kato proves for
  every good ordinary `p`; all results above go through (`order_eq_of_kato`).
* `w2Ord_iff_w2OrdLe_and_w2OrdGe`: `W2-ord` splits into the `(Σ)` half `ord_p ≤ ord_∞`
  (`rankLeOrd_of_kato_of_w2OrdLe`: with Kato, `rank ≤ ord_∞`) and the `(T)` half `ord_∞ ≤ ord_p`
  (`ordLeRank_of_w2OrdGe_of_padicRankUpper`: with `[AS-16]`, `ord_∞ ≤ rank`).
* Known range from the known theorems `[AS-19]`–`[AS-21]`: the `(Σ)` half for `ord_∞ = 0`
  (`w2OrdLe_of_order_zero`), the `(T)` half for `ord_∞ ≤ 3` (`w2OrdGe_of_order_le_three`).
* First open cases `[AS-22]`–`[AS-24]` and what they buy: `mwRank_le_two_of_kato_of_leFirstOpen`,
  `four_le_mwRank_of_geFirstOpen_of_padicRankUpper`, `w2OrdLe_of_order_le_two`,
  `w2OrdGe_of_order_le_four`.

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

omit [FiniteDimensional K V] [FiniteDimensional K S] in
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

omit [FiniteDimensional K V] [FiniteDimensional K S] in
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

omit [FiniteDimensional K S] in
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

omit [FiniteDimensional K S] in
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

/-- The embedding `t ↦ (t, 0)` of `K` into `K²` (models M1, M2 below). -/
def lineInPlane : K →ₗ[K] (Fin 2 → K) where
  toFun t := ![t, 0]
  map_add' a b := by
    ext i
    fin_cases i <;> simp
  map_smul' c a := by
    ext i
    fin_cases i <;> simp

/-- **Independence of `[AS-13]` and `[AS-28]` without `[AS-14]`** (A-32 §4, models M1 and M2;
L-11). Take `Sel = K²`, `W(ℚ) ⊗ K = K` and the Kummer map `κ t = (t, 0)` (injective, not
surjective: `Ш[p^∞]` infinite). Through `selmerNoJordan_iff_sepLeft`, `[AS-28]` is "the Bockstein
form `hS` on `Sel` has trivial left kernel", and `[AS-13]` is "the height `hS (κ ·) (κ ·)` is
non-degenerate" (field `bockstein` of `IwasawaInputs`).
* M1, `hS = [[0,1],[1,0]]`: `[AS-28]` holds, `[AS-13]` fails.
* M2, `hS = diag(1,0)`: `[AS-28]` fails, `[AS-13]` holds.
With `κ` surjective (`[AS-14]`) the two are equivalent (`selmerNoJordan_iff_schneider_of_sha`).
A model of linear algebra, not a statement about a curve. -/
theorem schneider_selmer_independent :
    Function.Injective (lineInPlane (K := K)) ∧ ¬ Function.Surjective (lineInPlane (K := K)) ∧
      (∃ hS : LinearMap.BilinForm K (Fin 2 → K), LinearMap.SeparatingLeft hS ∧
          ¬ LinearMap.BilinForm.Nondegenerate (hS.compl₁₂ lineInPlane lineInPlane)) ∧
      (∃ hS : LinearMap.BilinForm K (Fin 2 → K), ¬ LinearMap.SeparatingLeft hS ∧
          LinearMap.BilinForm.Nondegenerate (hS.compl₁₂ lineInPlane lineInPlane)) := by
  have hκ : ∀ t : K, lineInPlane t = ![t, 0] := fun _ => rfl
  refine ⟨fun a b h => by simpa [hκ] using congrFun h 0, fun hs => ?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hs ![0, 1]
    have := congrFun ht 1
    simp [hκ] at this
  · refine ⟨LinearMap.mk₂ K (fun x y : Fin 2 → K => x 0 * y 1 + x 1 * y 0)
      (fun _ _ _ => by simp only [Pi.add_apply]; ring)
      (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ => by simp only [Pi.add_apply]; ring)
      (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring), ?_, ?_⟩
    · intro x hx
      have h0 := hx ![0, 1]
      have h1 := hx ![1, 0]
      simp only [LinearMap.mk₂_apply] at h0 h1
      simp at h0 h1
      ext i
      fin_cases i <;> simp [h0, h1]
    · intro hnd
      have hl := (show LinearMap.SeparatingLeft _ ∧ LinearMap.SeparatingRight _ from hnd).1
      have := hl 1 fun y => by simp [LinearMap.compl₁₂_apply, LinearMap.mk₂_apply, hκ]
      exact one_ne_zero this
  · refine ⟨LinearMap.mk₂ K (fun x y : Fin 2 → K => x 0 * y 0)
      (fun _ _ _ => by simp only [Pi.add_apply]; ring)
      (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ => by simp only [Pi.add_apply]; ring)
      (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring), ?_, ?_⟩
    · intro hl
      have := hl ![0, 1] fun y => by simp [LinearMap.mk₂_apply]
      have h1 := congrFun this 1
      simp at h1
    · show LinearMap.SeparatingLeft _ ∧ LinearMap.SeparatingRight _
      refine ⟨fun a ha => ?_, fun b hb => ?_⟩
      · simpa [LinearMap.compl₁₂_apply, LinearMap.mk₂_apply, hκ] using ha 1
      · simpa [LinearMap.compl₁₂_apply, LinearMap.mk₂_apply, hκ] using hb 1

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

/-- Multiplying by a nonzero constant does not change the order at `0`. -/
theorem order_C_mul {R : Type*} [CommRing R] [IsDomain R] {c : R} (hc : c ≠ 0)
    (f : PowerSeries R) : (PowerSeries.C c * f).order = f.order := by
  have hC : PowerSeries.order (PowerSeries.C c : PowerSeries R) = ((0 : ℕ) : ℕ∞) :=
    PowerSeries.order_eq_nat.2
      ⟨by rw [PowerSeries.coeff_zero_C]; exact hc, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  rw [PowerSeries.order_mul, hC]
  simp

/-! ### The known theorems of Iwasawa theory, as one predicate on the data -/

/-- **The known inputs** for `(W, p)`, `p` good ordinary, as properties of the abstract data
`V = X_∞ ⊗ ℚ_p` with `T = γ - 1`, `Sel = V_p Sel_{p^∞}(W/ℚ)`, `kummer`, `height`, `charSeries`.
All fields are theorems in the literature for odd `p` (citations recalled from memory unless
marked as checked):

* `p_ne_two`: `p` is odd (L-09, from F-15). The Bockstein description in `bockstein` (Schneider,
  Perrin-Riou, Howard) and the known theorems `[AS-20]` (Perrin-Riou's `p`-adic Gross–Zagier) and
  `[AS-27]` (Skinner–Urban) are proved for odd `p` only; `p = 2` is not covered.
* `char_ne_zero`: `X_∞` is `Λ`-torsion (Kato), so `char_Λ(X_∞) ≠ 0`.
* `charpoly_eq`: the structure theorem for finitely generated torsion `Λ`-modules: in any
  factorization `char_Λ(X_∞) = u · c · g` (`u ∈ Λ^×`, `c ≠ 0` constant, `g` distinguished), `g` is
  the characteristic polynomial of `T` on `X_∞ ⊗ ℚ_p`. (The distinguished factor is unique.)
  L-08: until L-08 the field was the existence statement `structure_thm`; the existence of the
  factorization is now proved from Mathlib's Weierstrass preparation theorem
  (`exists_unit_C_distinguished`), and `IwasawaInputs.structure_thm` is a theorem.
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
  Howard arXiv:1202.6343 §4). F-15 checked the sources: Schneider, Invent. Math. 79 (1985) §1
  p. 335 defines the height through the map induced by the identity from `Γ`-invariants to
  `Γ`-coinvariants and proves "non-degenerate ⇔ that map is a pseudo-isomorphism"; Perrin-Riou,
  Invent. Math. 109 (1992) §0.2 lemma (`ord char ≥ dim M_Γ`, equality ⇔ `M^Γ → M_Γ` is an
  isomorphism after `⊗ ℚ_p`), Thms 3.3.4 / 3.4.2 (both directions) and 3.4.3 (the restriction to
  `ℚ_p ⊗ W(ℚ)` is the Schneider / Mazur–Tate height); Howard arXiv:1202.6343 Cor 4.3(a).
  All three assume `p` odd and use that `X_∞` is `Λ`-torsion (Kato 17.4(1)); Schneider's height is
  normalised by `log_p κ(γ)`, which does not affect non-degeneracy.
* `height_symm`: the cyclotomic `p`-adic height is symmetric. -/
structure IwasawaInputs (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
    (T : Module.End ℚ_[p] V) (charSeries : PowerSeries ℤ_[p])
    {Sel : Type*} [AddCommGroup Sel] [Module ℚ_[p] Sel]
    (kummer : ℚ_[p] ⊗[ℤ] W.toAffine.Point →ₗ[ℚ_[p]] Sel)
    (height : LinearMap.BilinForm ℚ_[p] (ℚ_[p] ⊗[ℤ] W.toAffine.Point)) : Prop where
  p_ne_two : p ≠ 2
  char_ne_zero : charSeries ≠ 0
  charpoly_eq : ∀ (c : ℤ_[p]) (u : (PowerSeries ℤ_[p])ˣ) (g : Polynomial ℤ_[p]), c ≠ 0 →
    g.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) →
    charSeries = (u : PowerSeries ℤ_[p]) * PowerSeries.C c * (g : PowerSeries ℤ_[p]) →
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

/-! ### Weierstrass preparation: the algebraic half of the structure theorem (L-08) -/

/-- `p^k ≠ 0` in `ℤ_p`. -/
theorem p_pow_ne_zero (k : ℕ) : ((p : ℤ_[p]) ^ k) ≠ 0 :=
  pow_ne_zero k (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

/-- In `ℤ_p`, a nonzero element is not divisible by every power of `p`. -/
theorem exists_not_pow_dvd {a : ℤ_[p]} (ha : a ≠ 0) : ∃ k : ℕ, ¬ (p : ℤ_[p]) ^ k ∣ a := by
  obtain ⟨n, u, rfl⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha (PadicInt.irreducible_p (p := p))
  refine ⟨n + 1, fun h => ?_⟩
  rw [pow_succ, mul_comm (u : ℤ_[p])] at h
  have hd : (p : ℤ_[p]) ∣ u := (mul_dvd_mul_iff_left (p_pow_ne_zero n)).1 h
  exact (PadicInt.irreducible_p (p := p)).not_isUnit (isUnit_of_dvd_unit hd u.isUnit)

/-- **The `μ`-part.** A nonzero `f ∈ ℤ_p⟦T⟧` is `p^μ · f'` with `f' mod p ≠ 0`. -/
theorem exists_C_pow_mul_map_ne_zero {f : PowerSeries ℤ_[p]} (hf : f ≠ 0) :
    ∃ (μ : ℕ) (f' : PowerSeries ℤ_[p]), f = PowerSeries.C ((p : ℤ_[p]) ^ μ) * f' ∧
      f'.map (IsLocalRing.residue ℤ_[p]) ≠ 0 := by
  classical
  have hex : ∃ k : ℕ, ∃ n, ¬ (p : ℤ_[p]) ^ (k + 1) ∣ PowerSeries.coeff n f := by
    obtain ⟨n, hn⟩ : ∃ n, PowerSeries.coeff n f ≠ 0 := by
      by_contra h
      exact hf (PowerSeries.ext fun n => by
        rw [map_zero]
        exact not_not.1 fun hn => h ⟨n, hn⟩)
    obtain ⟨k, hk⟩ := exists_not_pow_dvd hn
    exact ⟨k, n, fun h => hk ((pow_dvd_pow _ (Nat.le_succ k)).trans h)⟩
  set μ := Nat.find hex with hμ
  have hdiv : ∀ n, (p : ℤ_[p]) ^ μ ∣ PowerSeries.coeff n f := by
    intro n
    rcases Nat.eq_zero_or_pos μ with h0 | hpos
    · rw [h0, pow_zero]
      exact one_dvd _
    · have hlt : μ - 1 < μ := Nat.sub_lt hpos one_pos
      have hmin := Nat.find_min hex hlt
      have h' : (p : ℤ_[p]) ^ (μ - 1 + 1) ∣ PowerSeries.coeff n f :=
        not_not.1 fun hn => hmin ⟨n, hn⟩
      rwa [Nat.sub_add_cancel hpos] at h'
  obtain ⟨n0, hn0⟩ := Nat.find_spec hex
  refine ⟨μ, PowerSeries.mk fun n => (hdiv n).choose, ?_, ?_⟩
  · refine PowerSeries.ext fun n => ?_
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    exact (hdiv n).choose_spec
  · intro h0
    apply hn0
    have hc := congrArg (PowerSeries.coeff n0) h0
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, map_zero,
      IsLocalRing.residue_eq_zero_iff, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton] at hc
    refine (?_ : (p : ℤ_[p]) ^ (μ + 1) ∣ (p : ℤ_[p]) ^ μ * (hdiv n0).choose).trans
      (dvd_of_eq (hdiv n0).choose_spec.symm)
    rw [pow_succ]
    exact mul_dvd_mul_left _ hc

/-- **The algebraic half of the structure theorem**, from Mathlib's Weierstrass preparation
theorem (`PowerSeries.exists_isWeierstrassFactorization`): every nonzero `f ∈ Λ = ℤ_p⟦T⟧` is
`u · p^μ · g` with `u ∈ Λ^×` and `g` a distinguished polynomial. -/
theorem exists_unit_C_distinguished {f : PowerSeries ℤ_[p]} (hf : f ≠ 0) :
    ∃ (c : ℤ_[p]) (u : (PowerSeries ℤ_[p])ˣ) (g : Polynomial ℤ_[p]), c ≠ 0 ∧
      g.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) ∧
      f = (u : PowerSeries ℤ_[p]) * PowerSeries.C c * (g : PowerSeries ℤ_[p]) := by
  obtain ⟨μ, f', rfl, hf'⟩ := exists_C_pow_mul_map_ne_zero hf
  obtain ⟨g, h, H⟩ := PowerSeries.exists_isWeierstrassFactorization hf'
  obtain ⟨u, hu⟩ := H.isUnit
  refine ⟨_, u, g, p_pow_ne_zero μ, H.isDistinguishedAt, ?_⟩
  rw [hu, H.eq_mul]
  ring

omit [FiniteDimensional ℚ_[p] Sel] in
/-- The structure theorem in the form used below (X-08's former field `structure_thm`): proved
from `char_ne_zero`, `charpoly_eq` and Weierstrass preparation. -/
theorem IwasawaInputs.structure_thm (hI : IwasawaInputs W p T charSeries kummer height) :
    ∃ (c : ℤ_[p]) (u : (PowerSeries ℤ_[p])ˣ) (g : Polynomial ℤ_[p]),
      c ≠ 0 ∧ charSeries = (u : PowerSeries ℤ_[p]) * PowerSeries.C c * (g : PowerSeries ℤ_[p]) ∧
        g.map (algebraMap ℤ_[p] ℚ_[p]) = T.charpoly := by
  obtain ⟨c, u, g, hc, hd, he⟩ := exists_unit_C_distinguished hI.char_ne_zero
  exact ⟨c, u, g, hc, he, hI.charpoly_eq c u g hc hd he⟩

omit [FiniteDimensional ℚ_[p] Sel] in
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

/-- `[AS-12]` in its `Λ[1/p]` form is, by definition, Kato's divisibility `[AS-11]` together with
the Skinner–Urban divisibility `[AS-27]` (L-20). -/
theorem imc_iff_kato_su :
    Conj.IMC charSeries Lp ↔
      Conj.KatoDivisibility charSeries Lp ∧ Conj.SUDivisibility charSeries Lp :=
  Iff.rfl

/-- The integral form of the main conjecture (equality of ideals of `Λ`, the form of `[AS-12]`
before L-20) implies the `Λ[1/p]` form. -/
theorem imc_of_span_eq (h : Ideal.span {Lp} = Ideal.span {charSeries}) :
    Conj.IMC charSeries Lp := by
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.1 h
  obtain ⟨v, hv⟩ := (Ideal.span_singleton_eq_span_singleton.1 h).symm
  exact ⟨⟨0, v, by rw [pow_zero, map_one, one_mul, ← hv]⟩,
    ⟨0, u, by rw [pow_zero, map_one, one_mul, ← hu]⟩⟩

/-- **The `Λ[1/p]` form is strictly weaker than the integral form** (L-20): `char = p`, `L_p = 1`
satisfy `[AS-12]` but `(1) ≠ (p)` in `Λ`. -/
theorem imc_not_integral :
    Conj.IMC (PowerSeries.C (p : ℤ_[p])) (1 : PowerSeries ℤ_[p]) ∧
      Ideal.span {(1 : PowerSeries ℤ_[p])} ≠ Ideal.span {PowerSeries.C (p : ℤ_[p])} := by
  refine ⟨⟨⟨1, 1, by rw [pow_one]⟩, ⟨0, PowerSeries.C (p : ℤ_[p]), by rw [pow_zero, map_one]⟩⟩,
    fun h => ?_⟩
  rw [Ideal.span_singleton_one, eq_comm, Ideal.span_singleton_eq_top] at h
  have h' : IsUnit (PowerSeries.constantCoeff (PowerSeries.C (p : ℤ_[p]))) :=
    h.map PowerSeries.constantCoeff
  rw [PowerSeries.constantCoeff_C] at h'
  exact PadicInt.p_nonunit h'

/-- **`[AS-12]` read on orders** (L-20: from the two divisibilities in `Λ[1/p]`; the factors
`p^k` do not change `ord_{T=0}`). -/
theorem order_eq_of_imc (h : Conj.IMC charSeries Lp) : Lp.order = charSeries.order := by
  obtain ⟨⟨k, q, hq⟩, ⟨k', q', hq'⟩⟩ := h
  apply le_antisymm
  · rw [← order_C_mul (p_pow_ne_zero k') charSeries, hq', PowerSeries.order_mul]
    exact le_self_add
  · rw [← order_C_mul (p_pow_ne_zero k) Lp, hq, PowerSeries.order_mul]
    exact le_self_add

/-- The main conjecture `[AS-12]` implies Kato's divisibility `[AS-11]`. -/
theorem katoDivisibility_of_imc (h : Conj.IMC charSeries Lp) :
    Conj.KatoDivisibility charSeries Lp :=
  h.1

/-- The integral divisibility `char_Λ(X_∞) ∣ L_p` implies the `Λ[1/p]` form `[AS-11]` (take
`k = 0`). So the L-08 form of `KatoDivisibility` is weaker than the X-08 form. -/
theorem katoDivisibility_of_dvd (h : charSeries ∣ Lp) : Conj.KatoDivisibility charSeries Lp := by
  obtain ⟨q, hq⟩ := h
  exact ⟨0, q, by rw [pow_zero, map_one, one_mul, hq]⟩

/-- Kato's divisibility in `Λ[1/p]` read on orders: `ord L_p = ord char + ord q` for some `q ∈ Λ`
(the factor `p^k` does not change the order). -/
theorem order_eq_of_kato (hK : Conj.KatoDivisibility charSeries Lp) :
    ∃ q : PowerSeries ℤ_[p], Lp.order = charSeries.order + q.order := by
  obtain ⟨k, q, h⟩ := hK
  exact ⟨q, by rw [← order_C_mul (p_pow_ne_zero k) Lp, h, PowerSeries.order_mul]⟩

/-- **Kato ⇒ `rank ≤ ord_{T=0} L_p`** (a known theorem; sanity check of the data). -/
theorem mwRank_le_order_of_kato (hI : IwasawaInputs W p T charSeries kummer height)
    (hK : Conj.KatoDivisibility charSeries Lp) :
    (BSDTrackA.mwRank W : ℕ∞) ≤ Lp.order := by
  obtain ⟨h1, h2⟩ := mwRank_le_finrank_quot_le hI
  obtain ⟨q, hq⟩ := order_eq_of_kato hK
  rw [hq, order_charSeries hI]
  exact le_trans (by exact_mod_cast h1.trans h2) le_self_add

omit [FiniteDimensional ℚ_[p] Sel] in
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

omit [FiniteDimensional ℚ_[p] Sel] in
/-- **Main theorem (X-08).** If the Iwasawa main conjecture `[AS-12]`, Schneider's conjecture
`[AS-13]`, finiteness of `Ш[p^∞]` `[AS-14]` and `W2-ord` `[AS-15]` hold for `(W, p)` (with the known
inputs `IwasawaInputs`), then the rank part of BSD holds for `W`, for any rank. -/
theorem bsdRank_of_padic (hI : IwasawaInputs W p T charSeries kummer height)
    (hIMC : Conj.IMC charSeries Lp) (hSch : Conj.Schneider W height)
    (hSha : Conj.ShaPrimaryFinite W kummer) (hW2 : Conj.W2Ord W Lp) :
    BSDTrackA.BSDRank W := by
  obtain ⟨f, hf, hL, hord⟩ := hW2
  exact ⟨f, hf, hL, by rw [hord, padicBSD_of_imc_schneider_sha hI hIMC hSch hSha]⟩

omit [FiniteDimensional ℚ_[p] Sel] in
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
  obtain ⟨q, hmul⟩ := order_eq_of_kato hK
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

/-- **The `(Σ)` half of `W2-ord` is as strong as the BSD-hard half `rank ≤ ord`.** With Kato's
divisibility (known), `ord_{T=0} L_p ≤ ord_{s=1} L(W,s)` gives `rank ≤ ord_{s=1} L(W,s)`.
(Name from X-08, where "Ge" read `ord_∞ ≥ ord_p`; since L-08 this half is `Conj.W2OrdLe`, and the
same statement for it is `rankLeOrd_of_kato_of_w2OrdLe`.) -/
theorem rankLeOrd_of_kato_of_w2OrdGe (hI : IwasawaInputs W p T charSeries kummer height)
    (hK : Conj.KatoDivisibility charSeries Lp) (f : ℂ → ℂ)
    (hge : Lp.order ≤ analyticOrderAt f 1) :
    (BSDTrackA.mwRank W : ℕ∞) ≤ analyticOrderAt f 1 :=
  (mwRank_le_order_of_kato hI hK).trans hge

/-! ### The two halves of `W2-ord` and their known range (L-08)

Procedure 22 of the walls map asks, for a new `W2` idea, which half of `W2-ord` it would give.
The halves are `Conj.W2OrdLe` (`ord_p ≤ ord_∞`, `(Σ)` side) and `Conj.W2OrdGe`
(`ord_∞ ≤ ord_p`, `(T)` side), with `W2-ord ⇔ both` (`w2Ord_iff_w2OrdLe_and_w2OrdGe`).
* `(Σ)` side: with Kato, `W2OrdLe` gives `rank ≤ ord_∞` (`rankLeOrd_of_kato_of_w2OrdLe`). Known
  only for `ord_∞ = 0` (`w2OrdLe_of_order_zero`). The first open case beyond Heegner points,
  `[AS-22]`, already gives `rank ≤ 2` in analytic rank `2` (`mwRank_le_two_of_kato_of_leFirstOpen`).
* `(T)` side: with `[AS-16]`, `W2OrdGe` gives `ord_∞ ≤ rank`
  (`ordLeRank_of_w2OrdGe_of_padicRankUpper`). Known for `ord_∞ ≤ 3` from the known theorems
  `[AS-19]`–`[AS-21]` (`w2OrdGe_of_order_le_three`): `ord_p ≥ min(ord_∞, 2)` in general and
  `ord_p ≥ min(ord_∞, 3)` for odd `ord_∞` (`enat_min_two_le`, `enat_min_three_le_of_odd`). The
  first open case `[AS-23]` extends it to `ord_∞ ≤ 4` and gives `4 ≤ rank` in analytic rank `4`
  with `[AS-16]` (`four_le_mwRank_of_geFirstOpen_of_padicRankUpper`).
-/

/-- An entire continuation of `L(W,s)` from `Re s > 3/2` is unique (identity theorem). -/
theorem continuation_unique {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hfL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) (hg : Differentiable ℂ g)
    (hgL : ∀ s : ℂ, 3 / 2 < s.re → g s = W.LSeries s) : f = g := by
  have hfa : AnalyticOnNhd ℂ f Set.univ := fun s _ => hf.analyticAt s
  have hga : AnalyticOnNhd ℂ g Set.univ := fun s _ => hg.analyticAt s
  have hopen : IsOpen {s : ℂ | 3 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {s : ℂ | 3 / 2 < s.re} := by
    show (3 : ℝ) / 2 < (2 : ℂ).re
    norm_num
  refine hfa.eq_of_eventuallyEq hga (z₀ := 2) ?_
  filter_upwards [hopen.mem_nhds h2] with s hs
  rw [hfL s hs, hgL s hs]

/-- **`W2-ord` is the conjunction of its two halves** (the continuation is unique). -/
theorem w2Ord_iff_w2OrdLe_and_w2OrdGe :
    Conj.W2Ord W Lp ↔ Conj.W2OrdLe W Lp ∧ Conj.W2OrdGe W Lp := by
  constructor
  · rintro ⟨f, hf, hL, h⟩
    exact ⟨⟨f, hf, hL, h.ge⟩, ⟨f, hf, hL, h.le⟩⟩
  · rintro ⟨⟨f, hf, hL, h1⟩, ⟨g, hg, hgL, h2⟩⟩
    obtain rfl := continuation_unique hf hL hg hgL
    exact ⟨f, hf, hL, le_antisymm h2 h1⟩

/-- The two halves give `W2-ord`. -/
theorem w2Ord_of_w2OrdLe_of_w2OrdGe (hLe : Conj.W2OrdLe W Lp) (hGe : Conj.W2OrdGe W Lp) :
    Conj.W2Ord W Lp :=
  w2Ord_iff_w2OrdLe_and_w2OrdGe.2 ⟨hLe, hGe⟩

/-- **Procedure 22 (i), `(Σ)` side.** Kato and the half `ord_p ≤ ord_∞` give `rank ≤ ord_∞`
(the BSD-hard half `[AS-06]` for `W`). -/
theorem rankLeOrd_of_kato_of_w2OrdLe (hI : IwasawaInputs W p T charSeries kummer height)
    (hK : Conj.KatoDivisibility charSeries Lp) (hLe : Conj.W2OrdLe W Lp) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) ∧
      (BSDTrackA.mwRank W : ℕ∞) ≤ analyticOrderAt f 1 := by
  obtain ⟨f, hf, hL, h⟩ := hLe
  exact ⟨f, hf, hL, rankLeOrd_of_kato_of_w2OrdGe hI hK f h⟩

/-- **Procedure 22 (ii), `(T)` side.** The half `ord_∞ ≤ ord_p` and `[AS-16]` give
`ord_∞ ≤ rank`. -/
theorem ordLeRank_of_w2OrdGe_of_padicRankUpper (hGe : Conj.W2OrdGe W Lp)
    (hU : Conj.PadicRankUpper W Lp) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) ∧
      analyticOrderAt f 1 ≤ (BSDTrackA.mwRank W : ℕ∞) := by
  obtain ⟨f, hf, hL, h⟩ := hGe
  exact ⟨f, hf, hL, h.trans hU⟩

/-- Both halves, Kato and `[AS-16]` give `BSDRank W`. -/
theorem bsdRank_of_halves (hI : IwasawaInputs W p T charSeries kummer height)
    (hK : Conj.KatoDivisibility charSeries Lp) (hU : Conj.PadicRankUpper W Lp)
    (hLe : Conj.W2OrdLe W Lp) (hGe : Conj.W2OrdGe W Lp) : BSDTrackA.BSDRank W :=
  bsdRank_of_kato_padicRankUpper_w2Ord hI hK hU (w2Ord_of_w2OrdLe_of_w2OrdGe hLe hGe)

/-- Order arithmetic: `ord_∞ = 0 ↔ ord_p = 0` and `2 ≤ ord_∞ → 2 ≤ ord_p` give
`min(ord_∞, 2) ≤ ord_p`. -/
theorem enat_min_two_le {a b : ℕ∞} (h0 : a = 0 ↔ b = 0) (h2 : 2 ≤ a → 2 ≤ b) :
    min a 2 ≤ b := by
  induction a using ENat.recTopCoe with
  | top =>
    rw [min_eq_right le_top]
    exact h2 le_top
  | coe m =>
    induction b using ENat.recTopCoe with
    | top => exact le_top
    | coe n =>
      have h0' : n = 0 → m = 0 := fun hn => by exact_mod_cast h0.2 (by exact_mod_cast hn)
      have h2' : 2 ≤ m → 2 ≤ n := fun hm => by exact_mod_cast h2 (by exact_mod_cast hm)
      rcases le_total m 2 with hm | hm
      · have hle : (m : ℕ∞) ≤ 2 := by exact_mod_cast hm
        rw [min_eq_left hle]
        have : m ≤ n := by
          rcases Nat.lt_or_ge m 2 with hm2 | hm2
          · rcases Nat.eq_zero_or_pos n with hn | hn
            · have := h0' hn
              omega
            · omega
          · have := h2' hm2
            omega
        exact_mod_cast this
      · have hle : (2 : ℕ∞) ≤ m := by exact_mod_cast hm
        rw [min_eq_right hle]
        exact_mod_cast h2' hm

/-- Order arithmetic with parity: for odd `ord_∞ = m`, `2 ≤ m → 2 ≤ ord_p` and
`ord_p ≡ m mod 2` give `min(m, 3) ≤ ord_p`. -/
theorem enat_min_three_le_of_odd {m : ℕ} {b : ℕ∞} (hodd : m % 2 = 1)
    (hpar : ∀ n : ℕ, b = n → m % 2 = n % 2) (h2 : 2 ≤ (m : ℕ∞) → 2 ≤ b) :
    min (m : ℕ∞) 3 ≤ b := by
  induction b using ENat.recTopCoe with
  | top => exact le_top
  | coe n =>
    have hp := hpar n rfl
    have h2' : 2 ≤ m → 2 ≤ n := fun hm => by exact_mod_cast h2 (by exact_mod_cast hm)
    rcases le_total m 3 with hm | hm
    · have hle : (m : ℕ∞) ≤ 3 := by exact_mod_cast hm
      rw [min_eq_left hle]
      have : m ≤ n := by
        rcases Nat.lt_or_ge m 2 with hm2 | hm2
        · omega
        · have := h2' hm2
          omega
      exact_mod_cast this
    · have hle : (3 : ℕ∞) ≤ m := by exact_mod_cast hm
      rw [min_eq_right hle]
      have h2n := h2' (by omega)
      have : 3 ≤ n := by omega
      exact_mod_cast this

/-- **Known range of the `(T)` half** (from the known theorems `[AS-19]`–`[AS-21]`):
`ord_∞ ≤ ord_p` whenever `ord_∞ ≤ 3`. `[AS-20]` is known for odd `p` only (Perrin-Riou 1987;
F-17), so this range is known for odd good ordinary `p`. -/
theorem w2OrdGe_of_order_le_three (hInt : Conj.W2OrdInterp W Lp)
    (hHeeg : Conj.W2OrdHeegner W Lp) (hPar : Conj.W2OrdParity W Lp) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) {m : ℕ}
    (hm : analyticOrderAt f 1 = m) (hm3 : m ≤ 3) : Conj.W2OrdGe W Lp := by
  refine ⟨f, hf, hL, ?_⟩
  rw [hm]
  rcases Nat.even_or_odd m with he | ho
  · have h := enat_min_two_le (a := (m : ℕ∞)) (b := Lp.order)
      (by rw [← hm]; exact hInt f hf hL) (by rw [← hm]; exact hHeeg f hf hL)
    have hm2 : m ≤ 2 := by
      obtain ⟨k, hk⟩ := he
      omega
    have hle : (m : ℕ∞) ≤ 2 := by exact_mod_cast hm2
    rwa [min_eq_left hle] at h
  · have h := enat_min_three_le_of_odd (b := Lp.order) (Nat.odd_iff.1 ho)
      (fun n hn => hPar f hf hL m n hm hn) (by rw [← hm]; exact hHeeg f hf hL)
    have hle : (m : ℕ∞) ≤ 3 := by exact_mod_cast hm3
    rwa [min_eq_left hle] at h

/-- **Known range of the `(Σ)` half**: `ord_∞ = 0 ⇒ ord_p ≤ ord_∞` (interpolation `[AS-19]`). -/
theorem w2OrdLe_of_order_zero (hInt : Conj.W2OrdInterp W Lp) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    (h0 : analyticOrderAt f 1 = 0) : Conj.W2OrdLe W Lp :=
  ⟨f, hf, hL, le_of_eq (by rw [h0, (hInt f hf hL).1 h0])⟩

/-- `W2-ord` holds in analytic rank `0` (interpolation `[AS-19]`, a known theorem). -/
theorem w2Ord_of_order_zero (hInt : Conj.W2OrdInterp W Lp) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    (h0 : analyticOrderAt f 1 = 0) : Conj.W2Ord W Lp :=
  ⟨f, hf, hL, by rw [h0, (hInt f hf hL).1 h0]⟩

/-- **The `p`-adic side at depth `≤ 1`** (X-13 §3, auxiliary row; L-11): if `ord_{T=0} L_p ≤ 1`
then `ord_{s=1} L(W,s) = ord_{T=0} L_p`. Uses only `[AS-20]` (`ord_∞ ≥ 2 ⇒ ord_p ≥ 2`, known for
odd `p`) and the parity `[AS-21]`; interpolation `[AS-19]` is not needed. In the integer model
this is `BsdExp.KnownClosure.aux_op_le_one`. -/
theorem order_eq_of_order_padic_le_one (hHeeg : Conj.W2OrdHeegner W Lp)
    (hPar : Conj.W2OrdParity W Lp) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) (h1 : Lp.order ≤ 1) :
    analyticOrderAt f 1 = Lp.order := by
  have h2 := hHeeg f hf hL
  have hp := hPar f hf hL
  generalize Lp.order = b at h1 h2 hp ⊢
  generalize analyticOrderAt f 1 = a at h2 hp ⊢
  induction b using ENat.recTopCoe with
  | top => simp at h1
  | coe n =>
    have hn : n ≤ 1 := by exact_mod_cast h1
    induction a using ENat.recTopCoe with
    | top =>
      have h2n : (2 : ℕ∞) ≤ n := h2 le_top
      have : 2 ≤ n := by exact_mod_cast h2n
      omega
    | coe m =>
      have h2' : 2 ≤ m → 2 ≤ n := fun hm => by exact_mod_cast h2 (by exact_mod_cast hm)
      have hpar := hp m n rfl rfl
      have hm : m < 2 := by
        by_contra h
        have := h2' (by omega)
        omega
      have : m = n := by omega
      rw [this]

/-- The first open case `[AS-23]` extends the known range of the `(T)` half to `ord_∞ ≤ 4`.
(`[AS-20]` is known for odd `p` only.) -/
theorem w2OrdGe_of_order_le_four (hInt : Conj.W2OrdInterp W Lp)
    (hHeeg : Conj.W2OrdHeegner W Lp) (hPar : Conj.W2OrdParity W Lp)
    (hGe4 : Conj.W2OrdGeFirstOpen W Lp) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) {m : ℕ} (hm : analyticOrderAt f 1 = m)
    (hm4 : m ≤ 4) : Conj.W2OrdGe W Lp := by
  rcases Nat.lt_or_ge m 4 with h3 | h4
  · exact w2OrdGe_of_order_le_three hInt hHeeg hPar hf hL hm (by omega)
  · have hm4' : m = 4 := by omega
    have h := hGe4 f hf hL m hm (by omega) h4
    refine ⟨f, hf, hL, ?_⟩
    rw [hm, hm4']
    exact_mod_cast h

/-- `[AS-19]`, `[AS-24]` and the first open case `[AS-22]` give the `(Σ)` half for
`ord_∞ ≤ 2`. -/
theorem w2OrdLe_of_order_le_two (hInt : Conj.W2OrdInterp W Lp)
    (hR1 : Conj.W2OrdLeRankOne W Lp) (hLe2 : Conj.W2OrdLeFirstOpen W Lp) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) {m : ℕ}
    (hm : analyticOrderAt f 1 = m) (hm2 : m ≤ 2) : Conj.W2OrdLe W Lp := by
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with h | h | h <;> subst h
  · exact w2OrdLe_of_order_zero hInt hf hL (by exact_mod_cast hm)
  · refine ⟨f, hf, hL, ?_⟩
    rw [hm]
    exact_mod_cast hR1 f hf hL (by exact_mod_cast hm)
  · refine ⟨f, hf, hL, ?_⟩
    rw [hm]
    exact_mod_cast hLe2 f hf hL (by exact_mod_cast hm)

/-- **What the first open `(Σ)` case buys** (procedure 22 (i)): Kato and `[AS-22]` give
`rank ≤ 2` for a curve of analytic rank `2`, which is open. -/
theorem mwRank_le_two_of_kato_of_leFirstOpen (hI : IwasawaInputs W p T charSeries kummer height)
    (hK : Conj.KatoDivisibility charSeries Lp) (hLe2 : Conj.W2OrdLeFirstOpen W Lp) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    (h2 : analyticOrderAt f 1 = 2) : BSDTrackA.mwRank W ≤ 2 := by
  have h := (mwRank_le_order_of_kato hI hK).trans (hLe2 f hf hL h2)
  exact_mod_cast h

/-- **What the first open `(T)` case buys** (procedure 22 (ii)): `[AS-23]` and `[AS-16]` give
`4 ≤ rank` for a curve of analytic rank `4`. -/
theorem four_le_mwRank_of_geFirstOpen_of_padicRankUpper (hGe4 : Conj.W2OrdGeFirstOpen W Lp)
    (hU : Conj.PadicRankUpper W Lp) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) (h4 : analyticOrderAt f 1 = 4) :
    4 ≤ BSDTrackA.mwRank W := by
  have h := (hGe4 f hf hL 4 (by exact_mod_cast h4) (by norm_num) le_rfl).trans hU
  exact_mod_cast h

/-- **The known `(T)` range with `[AS-16]`** (procedure 22 (iii): a `p`-adic-only input, checkable
for a given `(W, p)`): `ord_∞ ≤ 3` and `ord_p ≤ rank` give `ord_∞ ≤ rank`. `[AS-20]` is known for
odd `p` only. -/
theorem order_le_mwRank_of_order_le_three (hInt : Conj.W2OrdInterp W Lp)
    (hHeeg : Conj.W2OrdHeegner W Lp) (hPar : Conj.W2OrdParity W Lp)
    (hU : Conj.PadicRankUpper W Lp) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) {m : ℕ} (hm : analyticOrderAt f 1 = m)
    (hm3 : m ≤ 3) : analyticOrderAt f 1 ≤ (BSDTrackA.mwRank W : ℕ∞) := by
  obtain ⟨g, hg, hgL, h⟩ := w2OrdGe_of_order_le_three hInt hHeeg hPar hf hL hm hm3
  obtain rfl := continuation_unique hf hL hg hgL
  exact h.trans hU

/-! ### The Selmer side of the `(T)` half: `X₃⁻` (L-09, from I-09)

I-09 (table row 12) found that `X₃⁻` (`ord_∞ = 3 ⇒ r_p ≥ 3`, `r_p = dim V_p Sel_{p^∞}(W/ℚ)`, the
`ε = -1` half of problem-map P2-b) does not go through `W2-ord` but through `p`-adic inputs only:
the known `(T)` range gives `ord_p ≥ 3`; the Skinner–Urban divisibility `[AS-27]` gives
`ord char ≥ ord_p`; no Jordan block at `T = 0` `[AS-28]` gives `r_p = ord char`. -/

/-- The main conjecture `[AS-12]` implies the Skinner–Urban divisibility `[AS-27]`. -/
theorem suDivisibility_of_imc (h : Conj.IMC charSeries Lp) : Conj.SUDivisibility charSeries Lp :=
  h.2

/-- `[AS-27]` read on orders: `ord_{T=0} L_p ≤ ord_{T=0} char_Λ(X_∞)`. -/
theorem order_le_order_char_of_su (h : Conj.SUDivisibility charSeries Lp) :
    Lp.order ≤ charSeries.order := by
  obtain ⟨k, q, hq⟩ := h
  rw [← order_C_mul (p_pow_ne_zero k) charSeries, hq, PowerSeries.order_mul]
  exact le_self_add

omit [FiniteDimensional ℚ_[p] V] [FiniteDimensional ℚ_[p] Sel] in
/-- `[AS-28]` is the non-degeneracy (trivial left kernel) of the Bockstein pairing on the Selmer
group, for any identification `(ctrl, ι, hSel)` as in `IwasawaInputs.bockstein`. -/
theorem selmerNoJordan_iff_sepLeft (ctrl : (V ⧸ LinearMap.range T) ≃ₗ[ℚ_[p]] Module.Dual ℚ_[p] Sel)
    (ι : Sel ≃ₗ[ℚ_[p]] LinearMap.ker T) (hSel : LinearMap.BilinForm ℚ_[p] Sel)
    (hb : ∀ x y, ctrl (Submodule.Quotient.mk (ι x : V)) y = hSel x y) :
    Conj.SelmerNoJordan T ↔ LinearMap.SeparatingLeft hSel :=
  ⟨sepLeft_of_noJordan T ctrl ι hSel hb, noJordan_of_sepLeft T ctrl ι hSel hb⟩

omit [FiniteDimensional ℚ_[p] Sel] in
/-- Schneider `[AS-13]` and `Ш[p^∞]` finite `[AS-14]` imply `[AS-28]`. -/
theorem selmerNoJordan_of_schneider_sha (hI : IwasawaInputs W p T charSeries kummer height)
    (hSch : Conj.Schneider W height) (hSha : Conj.ShaPrimaryFinite W kummer) :
    Conj.SelmerNoJordan T := by
  obtain ⟨ctrl, ι, hSel, hb, hc⟩ := hI.bockstein
  have hSch' : LinearMap.SeparatingLeft height :=
    (show LinearMap.SeparatingLeft height ∧ LinearMap.SeparatingRight height from hSch).1
  exact noJordan_of_sepLeft T ctrl ι hSel hb (sepLeft_of_height kummer hSha hSel height hc hSch')

omit [FiniteDimensional ℚ_[p] Sel] in
/-- **`[AS-28] ∧ [AS-14] ⇒ [AS-13]`** (A-32 §4 (2), L-11): no Jordan block at `T = 0` (the
Selmer-form Schneider conjecture) and `Ш[p^∞]` finite give the classical Schneider conjecture. -/
theorem schneider_of_selmerNoJordan_sha (hI : IwasawaInputs W p T charSeries kummer height)
    (hJ : Conj.SelmerNoJordan T) (hSha : Conj.ShaPrimaryFinite W kummer) :
    Conj.Schneider W height := by
  obtain ⟨ctrl, ι, hSel, hb, hc⟩ := hI.bockstein
  exact nondegenerate_of_sepLeft kummer hI.kummer_injective hSel height hc hI.height_symm hSha
    (sepLeft_of_noJordan T ctrl ι hSel hb hJ)

omit [FiniteDimensional ℚ_[p] Sel] in
/-- Modulo `Ш[p^∞]` finite `[AS-14]`, the Selmer-form Schneider conjecture `[AS-28]` and the
classical one `[AS-13]` are equivalent. Without `[AS-14]` they are independent
(`schneider_selmer_independent`). -/
theorem selmerNoJordan_iff_schneider_of_sha (hI : IwasawaInputs W p T charSeries kummer height)
    (hSha : Conj.ShaPrimaryFinite W kummer) :
    Conj.SelmerNoJordan T ↔ Conj.Schneider W height :=
  ⟨fun hJ => schneider_of_selmerNoJordan_sha hI hJ hSha,
    fun hSch => selmerNoJordan_of_schneider_sha hI hSch hSha⟩

omit [FiniteDimensional ℚ_[p] Sel] in
/-- Under `[AS-28]`, `r_p = dim V_p Sel = ord_{T=0} char_Λ(X_∞)`. -/
theorem finrank_sel_eq_order_char (hI : IwasawaInputs W p T charSeries kummer height)
    (hJ : Conj.SelmerNoJordan T) :
    (finrank ℚ_[p] Sel : ℕ∞) = charSeries.order := by
  obtain ⟨ctrl, _, _, _, _⟩ := hI.bockstein
  have heq := (finrank_quot_eq_iff_noJordan T).2 hJ
  rw [order_charSeries hI, ← heq, ctrl.finrank_eq, Subspace.dual_finrank_eq]

omit [FiniteDimensional ℚ_[p] Sel] in
/-- `[AS-27] ∧ [AS-28] ⇒ ord_{T=0} L_p ≤ r_p`. -/
theorem order_le_finrank_sel (hI : IwasawaInputs W p T charSeries kummer height)
    (hSU : Conj.SUDivisibility charSeries Lp) (hJ : Conj.SelmerNoJordan T) :
    Lp.order ≤ (finrank ℚ_[p] Sel : ℕ∞) := by
  rw [finrank_sel_eq_order_char hI hJ]
  exact order_le_order_char_of_su hSU

omit [FiniteDimensional ℚ_[p] Sel] in
/-- **The Selmer form of the known `(T)` range.** `ord_∞ = m ≤ 3` gives `m ≤ r_p` from the known
theorems `[AS-19]`–`[AS-21]` (`[AS-20]` for odd `p`), the Skinner–Urban divisibility `[AS-27]`
and no Jordan block at `T = 0` `[AS-28]`. -/
theorem order_le_finrank_sel_of_order_le_three (hI : IwasawaInputs W p T charSeries kummer height)
    (hSU : Conj.SUDivisibility charSeries Lp) (hJ : Conj.SelmerNoJordan T)
    (hInt : Conj.W2OrdInterp W Lp) (hHeeg : Conj.W2OrdHeegner W Lp)
    (hPar : Conj.W2OrdParity W Lp) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) {m : ℕ} (hm : analyticOrderAt f 1 = m)
    (hm3 : m ≤ 3) : m ≤ finrank ℚ_[p] Sel := by
  obtain ⟨g, hg, hgL, h⟩ := w2OrdGe_of_order_le_three hInt hHeeg hPar hf hL hm hm3
  obtain rfl := continuation_unique hf hL hg hgL
  rw [hm] at h
  have h' := h.trans (order_le_finrank_sel hI hSU hJ)
  exact_mod_cast h'

omit [FiniteDimensional ℚ_[p] Sel] in
/-- **`X₃⁻`** (I-09 table row 12, the `ε = -1` half of problem-map P2-b): if `ord_{s=1} L(W,s) = 3`
then the `p^∞`-Selmer corank `r_p = dim V_p Sel_{p^∞}(W/ℚ)` is at least `3`. Assumes the known
theorems `[AS-19]`–`[AS-21]`, `[AS-27]` (known under Skinner–Urban's hypotheses) and the open
`p`-adic-only input `[AS-28]`; it does not use `W2-ord` or `Ш[p^∞]` finite. -/
theorem three_le_finrank_sel_of_order_three (hI : IwasawaInputs W p T charSeries kummer height)
    (hSU : Conj.SUDivisibility charSeries Lp) (hJ : Conj.SelmerNoJordan T)
    (hInt : Conj.W2OrdInterp W Lp) (hHeeg : Conj.W2OrdHeegner W Lp)
    (hPar : Conj.W2OrdParity W Lp) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) (h3 : analyticOrderAt f 1 = 3) :
    3 ≤ finrank ℚ_[p] Sel :=
  order_le_finrank_sel_of_order_le_three hI hSU hJ hInt hHeeg hPar hf hL h3 le_rfl

end BsdExp.PadicRoute
