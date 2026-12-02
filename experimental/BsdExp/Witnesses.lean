import BsdExp.HigherGZRoute
import BsdExp.SelmerConverse
import BsdExp.RemainingForm

/-!
# L-19: satisfiability and anti-vacuity witnesses for the Selmer / Iwasawa hypotheses

The experimental zone states the `p`-adic and Selmer-side conjectures on **abstract data**
(`Sel`, `kummer`, `height`, `V`, `T`, `charSeries`, `Lp`, the class `z`), because Mathlib has no
Selmer group, Iwasawa module or `p`-adic L-function (`BsdExp.PadicRoute`, module docstring). Lean
then checks the deductions, but not that the data are the true objects. Two things can still go
wrong, and this file checks both in Lean, following the design of Banwait's `rank2sha`
formalisation (arXiv:2609.08431 §9–12, `formalisation/FinShaRank2/Toy/Trivial.lean` and
`Toy/ShaTrivial.lean`): there the assumption surface is one structure `ClassicalInputs`, and two
proved values of it show (1) that it is satisfiable and (2) that it does not contain the
conclusion.

1. **Vacuity.** If a bundle of hypotheses is contradictory, every theorem that assumes it is
   empty (the `Gamma` leaf of lefttosolve was of this kind). The known-theorem bundle
   `PadicRoute.IwasawaInputs` is assumed by about 30 experimental theorems, and its field
   `charpoly_eq` quantifies over *every* factorisation of `charSeries`, so a mistake there would
   make all of them vacuous.
2. **Leakage.** A bundle may secretly imply the conclusion (then the named open hypothesis is not
   really used).

**The worlds.** For an elliptic curve `W/ℚ` with `R = rank W(ℚ)`, an odd prime `p` and `k : ℕ`,
the *world of excess `k`* is the following data:
* `Sel = ℚ_p^(R + k)` (indexed by `Fin R ⊕ Fin k`), `V = Sel`, `T = 0`;
* `kummer : ℚ_p ⊗ W(ℚ) → Sel`, coordinates in a basis on the first `R` coordinates, `0` on the
  last `k` (so `V_p Ш[p^∞]` has dimension `k`);
* the Bockstein form is the dot product on `Sel`, `height` its restriction to `ℚ_p ⊗ W(ℚ)`;
* `charSeries = L_p = T^(R+k)`, and the class `z d := (d = R + k)`.
All of it is built from Mathlib's `W(ℚ)` (through the main-line `mwRank` and Mordell–Weil),
not from free parameters.

Main results:
* `iwasawaInputs_world` — **unconditional**: for every elliptic `W/ℚ`, every odd `p` and every
  `k`, the world satisfies `IwasawaInputs` together with `[AS-11]` Kato, `[AS-12]` IMC, `[AS-27]`
  Skinner–Urban, `[AS-13]` Schneider and `[AS-28]` (no Jordan block). So `IwasawaInputs` is not
  contradictory, and neither is any bundle of these `p`-adic statements.
* `world_satisfies` — if `L(W,s)` has an entire continuation of order `R + k`, the world also
  satisfies every analytic and Selmer-side statement of the zone: `[AS-15]`–`[AS-24]`, every rung
  `[AS-31]`, `[AS-29]`, `[AS-30]` and the higher Gross–Zagier package `[AS-38]`–`[AS-42]`.
* `bsdWorld_satisfiable` (`k = 0`): **`BSDRank W` implies that every hypothesis bundle of
  `PadicRoute`, `DepthLadder`, `SelmerConverse` and `HigherGZRoute` is satisfiable for `W`**,
  including `[AS-14]` and `[AS-16]`. So none of these bundles contradicts BSD.
* `sha_world` (`k ≥ 1`, the analogue of `rank2sha`'s `ToySha`): all of the above hold, while
  `[AS-14]` (`Ш[p^∞]` finite), `[AS-16]` and `BSDRank W` fail. Hence `[AS-14]` is used in
  `PadicRoute.bsdRank_of_padic` and `HigherGZRoute.bsdRank_of_hgz_sha`, and `[AS-16]` in
  `PadicRoute.bsdRank_of_kato_padicRankUpper_w2Ord`: without them the remaining hypotheses are
  compatible with a failure of BSD of any excess `k`.
* `selmerConverse_needs_*` — each of `[AS-29]`, `[AS-30]` is used in
  `SelmerConverse.three_le_finrank_sel_of_order_three`.
* `higherGZ_each_relation_satisfiable` — each relation `[AS-38]`–`[AS-42]` alone is satisfied by
  a constant class, for every `Sel` (the precise form of "only couplings carry content").

**What this does not show.** The worlds are not claimed to be the true Iwasawa data of `W` (that
identification remains a citation, as in `rank2sha`). The anti-vacuity results are conditional
on a continuation of order `R + k`, `k ≥ 1`, which BSD predicts does not exist: they say that the
hypotheses *other than* `[AS-14]` / `[AS-16]` are compatible with such a failure, i.e. they do not
contain the conclusion. They do not say BSD fails anywhere. The type-level loophole that the
abstract `Sel` leaves open (another module could be substituted) is discussed, with a migration
plan to `rank2sha`-style bundled structures, in `bsd-research/review/L-19-hypothesis-audit.md`
(project files).
-/

open Module TensorProduct Matrix

namespace BsdExp.Witnesses

/-! ### The dot product -/

section Dot

variable (K : Type*) [Field K] (ι : Type*) [Fintype ι]

/-- The dot product on `ι → K` as a bilinear form. -/
noncomputable def dot : LinearMap.BilinForm K (ι → K) :=
  LinearMap.mk₂ K (fun v w => v ⬝ᵥ w) (fun _ _ _ => add_dotProduct _ _ _)
    (fun _ _ _ => smul_dotProduct _ _ _) (fun _ _ _ => dotProduct_add _ _ _)
    (fun _ _ _ => dotProduct_smul _ _ _)

theorem dot_apply (v w : ι → K) : dot K ι v w = v ⬝ᵥ w := rfl

theorem dot_symm (v w : ι → K) : dot K ι v w = dot K ι w v := dotProduct_comm v w

theorem dot_sepLeft [DecidableEq ι] : LinearMap.SeparatingLeft (dot K ι) := by
  intro v hv
  funext i
  have h := hv (Pi.single i 1)
  rw [dot_apply, dotProduct_single, mul_one] at h
  exact h

theorem dot_nondegenerate [DecidableEq ι] : (dot K ι).Nondegenerate := by
  show LinearMap.SeparatingLeft _ ∧ LinearMap.SeparatingRight _
  exact ⟨dot_sepLeft K ι, fun w hw => dot_sepLeft K ι w fun v => by rw [dot_symm]; exact hw v⟩

end Dot

/-! ### `T^r` has a unique Weierstrass factorisation -/

section Weierstrass

variable {p : ℕ} [Fact p.Prime]

theorem isDistinguishedAt_X_pow (r : ℕ) :
    (Polynomial.X ^ r : Polynomial ℤ_[p]).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) :=
  ⟨⟨fun {n} hn => by
      rw [Polynomial.natDegree_X_pow] at hn
      simp [Polynomial.coeff_X_pow, hn.ne]⟩, Polynomial.monic_X_pow r⟩

/-- If `T^r = u · c · g` with `u` a unit, `c ≠ 0` a constant and `g` distinguished, then
`g = X^r` (uniqueness in the Weierstrass preparation theorem; `c` is forced to be a unit by the
coefficient of `T^r`). -/
theorem eq_X_pow_of_factorization (r : ℕ) (c : ℤ_[p]) (u : (PowerSeries ℤ_[p])ˣ)
    (g : Polynomial ℤ_[p]) (hg : g.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    (h : (PowerSeries.X : PowerSeries ℤ_[p]) ^ r =
      (u : PowerSeries ℤ_[p]) * PowerSeries.C c * (g : PowerSeries ℤ_[p])) :
    g = Polynomial.X ^ r := by
  have hc : IsUnit c := by
    have h1 := congrArg (PowerSeries.coeff r) h
    rw [PowerSeries.coeff_X_pow_self,
      show (u : PowerSeries ℤ_[p]) * PowerSeries.C c * (g : PowerSeries ℤ_[p]) =
        PowerSeries.C c * ((u : PowerSeries ℤ_[p]) * (g : PowerSeries ℤ_[p])) by ring,
      PowerSeries.coeff_C_mul] at h1
    exact IsUnit.of_mul_eq_one _ h1.symm
  have H1 : ((PowerSeries.X : PowerSeries ℤ_[p]) ^ r).IsWeierstrassFactorization g
      ((u : PowerSeries ℤ_[p]) * PowerSeries.C c) :=
    ⟨hg, u.isUnit.mul (hc.map PowerSeries.C), by rw [h]; ring⟩
  have H2 : ((PowerSeries.X : PowerSeries ℤ_[p]) ^ r).IsWeierstrassFactorization
      (Polynomial.X ^ r) 1 :=
    ⟨isDistinguishedAt_X_pow r, isUnit_one, by rw [mul_one, Polynomial.coe_pow, Polynomial.coe_X]⟩
  exact (H1.elim H2).1

end Weierstrass

/-! ### The world of excess `k` -/

section World

variable (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℚ)

attribute [local instance] BSDTrackA.moduleFinite_point

/-- The Selmer space of the world of excess `k`: `ℚ_p^(R + k)`. -/
abbrev SelW (k : ℕ) : Type := Fin (BSDTrackA.mwRank W) ⊕ Fin k → ℚ_[p]

/-- A basis of `ℚ_p ⊗ W(ℚ)` indexed by `Fin (rank W(ℚ))` (Mordell–Weil). -/
noncomputable def basisP [W.IsElliptic] :
    Basis (Fin (BSDTrackA.mwRank W)) ℚ_[p] (ℚ_[p] ⊗[ℤ] W.toAffine.Point) :=
  Module.finBasisOfFinrankEq ℚ_[p] _ (PadicRoute.finrank_tensor_point W ℚ_[p])

/-- The Kummer map of the world: coordinates on the first `R` coordinates, `0` on the last `k`. -/
noncomputable def kummerW [W.IsElliptic] (k : ℕ) :
    ℚ_[p] ⊗[ℤ] W.toAffine.Point →ₗ[ℚ_[p]] SelW p W k :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin (BSDTrackA.mwRank W)) (Fin k) ℚ_[p]
      ℚ_[p]).symm.toLinearMap ∘ₗ
    (LinearMap.inl ℚ_[p] (Fin (BSDTrackA.mwRank W) → ℚ_[p]) (Fin k → ℚ_[p]) ∘ₗ
      (basisP p W).equivFun.toLinearMap)

theorem kummerW_apply [W.IsElliptic] (k : ℕ) (x : ℚ_[p] ⊗[ℤ] W.toAffine.Point) :
    kummerW p W k x = Sum.elim ((basisP p W).equivFun x) 0 := rfl

theorem kummerW_injective [W.IsElliptic] (k : ℕ) : Function.Injective (kummerW p W k) := by
  intro x y h
  rw [kummerW_apply, kummerW_apply] at h
  apply (basisP p W).equivFun.injective
  funext i
  exact congrFun h (Sum.inl i)

/-- The cyclotomic height of the world: the dot product read through `kummerW`. -/
noncomputable def heightW [W.IsElliptic] (k : ℕ) :
    LinearMap.BilinForm ℚ_[p] (ℚ_[p] ⊗[ℤ] W.toAffine.Point) :=
  (dot ℚ_[p] (Fin (BSDTrackA.mwRank W) ⊕ Fin k)).compl₁₂ (kummerW p W k) (kummerW p W k)

theorem heightW_apply [W.IsElliptic] (k : ℕ) (x y : ℚ_[p] ⊗[ℤ] W.toAffine.Point) :
    heightW p W k x y = kummerW p W k x ⬝ᵥ kummerW p W k y := rfl

theorem heightW_symm [W.IsElliptic] (k : ℕ) (x y : ℚ_[p] ⊗[ℤ] W.toAffine.Point) :
    heightW p W k x y = heightW p W k y x := by
  rw [heightW_apply, heightW_apply]
  exact dotProduct_comm _ _

theorem heightW_basis [W.IsElliptic] (k : ℕ) (x : ℚ_[p] ⊗[ℤ] W.toAffine.Point)
    (i : Fin (BSDTrackA.mwRank W)) :
    heightW p W k x (basisP p W i) = (basisP p W).equivFun x i := by
  classical
  rw [heightW_apply, kummerW_apply, kummerW_apply, dotProduct, Fintype.sum_sum_type]
  simp [Finsupp.single_apply]

/-- `T^(R+k)`: the characteristic series and the `p`-adic L-function of the world. -/
noncomputable def charW (k : ℕ) : PowerSeries ℤ_[p] :=
  PowerSeries.X ^ (BSDTrackA.mwRank W + k)

theorem order_charW (k : ℕ) :
    (charW p W k).order = ((BSDTrackA.mwRank W + k : ℕ) : ℕ∞) :=
  PowerSeries.order_X_pow _

theorem finrank_selW (k : ℕ) : finrank ℚ_[p] (SelW p W k) = BSDTrackA.mwRank W + k := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

/-- **`IwasawaInputs` is satisfiable** for every elliptic `W/ℚ`, every odd `p` and every excess
`k`: the world of excess `k` satisfies every field (control theorem, Weierstrass preparation,
Bockstein). -/
theorem iwasawaInputs_world [W.IsElliptic] (hp : p ≠ 2) (k : ℕ) :
    PadicRoute.IwasawaInputs W p (0 : Module.End ℚ_[p] (SelW p W k)) (charW p W k)
      (kummerW p W k) (heightW p W k) where
  p_ne_two := hp
  char_ne_zero := pow_ne_zero _ PowerSeries.X_ne_zero
  charpoly_eq := fun c u g _ hg h => by
    rw [eq_X_pow_of_factorization _ c u g hg h, Polynomial.map_pow, Polynomial.map_X,
      LinearMap.charpoly_zero, finrank_selW]
  kummer_injective := kummerW_injective p W k
  bockstein := by
    classical
    refine ⟨(Submodule.quotEquivOfEqBot _ LinearMap.range_zero).trans
        ((dot ℚ_[p] (Fin (BSDTrackA.mwRank W) ⊕ Fin k)).toDual (dot_nondegenerate _ _)),
      (LinearEquiv.ofTop _ LinearMap.ker_zero).symm, dot ℚ_[p] _, fun x y => rfl,
      fun a b => rfl⟩
  height_symm := heightW_symm p W k

/-- `[AS-13]` holds in every world: the height restricted to `ℚ_p ⊗ W(ℚ)` is the dot product
in a basis. -/
theorem schneider_world [W.IsElliptic] (k : ℕ) : Conj.Schneider W (heightW p W k) := by
  have hl : LinearMap.SeparatingLeft (heightW p W k) := by
    intro x hx
    apply (basisP p W).equivFun.injective
    funext i
    have h := hx (basisP p W i)
    rw [heightW_basis] at h
    rw [h, map_zero, Pi.zero_apply]
  show LinearMap.SeparatingLeft _ ∧ LinearMap.SeparatingRight _
  exact ⟨hl, fun y hy => hl y fun x => by rw [heightW_symm]; exact hy x⟩

/-- The algebraic `p`-adic statements in the world of excess `k` (with `L_p = charSeries`):
`[AS-11]`, `[AS-12]`, `[AS-27]`, `[AS-13]`, `[AS-28]` all hold. -/
theorem padic_world [W.IsElliptic] (k : ℕ) :
    Conj.KatoDivisibility (charW p W k) (charW p W k) ∧ Conj.IMC (charW p W k) (charW p W k) ∧
      Conj.SUDivisibility (charW p W k) (charW p W k) ∧ Conj.Schneider W (heightW p W k) ∧
      Conj.SelmerNoJordan (0 : Module.End ℚ_[p] (SelW p W k)) :=
  ⟨⟨0, 1, by rw [pow_zero, map_one, one_mul, mul_one]⟩,
    ⟨⟨0, 1, by rw [pow_zero, map_one, one_mul, mul_one]⟩,
      ⟨0, 1, by rw [pow_zero, map_one, one_mul, mul_one]⟩⟩,
    ⟨0, 1, by rw [pow_zero, map_one, one_mul, mul_one]⟩, schneider_world p W k,
    fun _ _ => rfl⟩

/-- `[AS-14]` in the world of excess `k`: `Ш[p^∞]` is finite iff `k = 0`. -/
theorem sha_world_iff [W.IsElliptic] (k : ℕ) :
    Conj.ShaPrimaryFinite W (kummerW p W k) ↔ k = 0 := by
  constructor
  · intro hs
    have e := LinearEquiv.ofBijective (kummerW p W k) ⟨kummerW_injective p W k, hs⟩
    have h := e.finrank_eq
    rw [PadicRoute.finrank_tensor_point, finrank_selW] at h
    omega
  · rintro rfl y
    refine ⟨(basisP p W).equivFun.symm (fun i => y (Sum.inl i)), ?_⟩
    rw [kummerW_apply, LinearEquiv.apply_symm_apply]
    funext j
    rcases j with i | i
    · rfl
    · exact i.elim0

/-! ### The analytic side of the world -/

variable {p W}

/-- All entire continuations have the order of a given one. -/
theorem order_eq_of_continuation {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) (hg : Differentiable ℂ g)
    (hgL : ∀ s : ℂ, 3 / 2 < s.re → g s = W.LSeries s) :
    analyticOrderAt g 1 = analyticOrderAt f 1 := by
  rw [PadicRoute.continuation_unique hg hgL hf hL]

/-- The class of the world: `z d := (d = n)`. -/
def zW (n : ℕ) : ℕ → Prop := fun d => d = n

/-- **The world of excess `k` satisfies every analytic and Selmer-side statement** of the zone,
if `L(W,s)` has an entire continuation of order `R + k`: `[AS-15]`–`[AS-24]`, every rung
`[AS-31]`, `[AS-29]`, `[AS-30]` and the higher Gross–Zagier relations `[AS-38]`–`[AS-42]`. -/
theorem world_satisfies (k : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    (hm : analyticOrderAt f 1 = ((BSDTrackA.mwRank W + k : ℕ) : ℕ∞)) :
    Conj.W2Ord W (charW p W k) ∧ Conj.W2OrdLe W (charW p W k) ∧ Conj.W2OrdGe W (charW p W k) ∧
      Conj.W2OrdInterp W (charW p W k) ∧ Conj.W2OrdHeegner W (charW p W k) ∧
      Conj.W2OrdParity W (charW p W k) ∧ Conj.W2OrdLeFirstOpen W (charW p W k) ∧
      Conj.W2OrdGeFirstOpen W (charW p W k) ∧ Conj.W2OrdLeRankOne W (charW p W k) ∧
      (∀ d, Conj.W2OrdDepth d W (charW p W k)) ∧
      Conj.PConverseSelmer p W (SelW p W k) ∧ Conj.SelmerParity p W (SelW p W k) ∧
      Conj.NumberFieldHigherGZ p W (SelW p W k) (zW (BSDTrackA.mwRank W + k)) ∧
      Conj.HigherGZNonIsotropy W (zW (BSDTrackA.mwRank W + k)) ∧
      Conj.HigherKolyvaginConverse p W (SelW p W k) (zW (BSDTrackA.mwRank W + k)) := by
  set n := BSDTrackA.mwRank W + k with hn
  have ho : (charW p W k).order = (n : ℕ∞) := order_charW p W k
  have hr : finrank ℚ_[p] (SelW p W k) = n := finrank_selW p W k
  -- every continuation has order `n`
  have hall : ∀ g : ℂ → ℂ, Differentiable ℂ g → (∀ s : ℂ, 3 / 2 < s.re → g s = W.LSeries s) →
      analyticOrderAt g 1 = (n : ℕ∞) := fun g hg hgL => by
    rw [order_eq_of_continuation hf hL hg hgL, hm]
  -- an order equal to `n` as a natural number
  have hnat : ∀ g : ℂ → ℂ, Differentiable ℂ g → (∀ s : ℂ, 3 / 2 < s.re → g s = W.LSeries s) →
      ∀ m : ℕ, analyticOrderAt g 1 = m → m = n := fun g hg hgL m hgm => by
    rw [hall g hg hgL] at hgm
    exact_mod_cast hgm.symm
  have hGe : Conj.W2OrdGe W (charW p W k) := ⟨f, hf, hL, (hm.trans ho.symm).le⟩
  refine ⟨⟨f, hf, hL, hm.trans ho.symm⟩, ⟨f, hf, hL, (ho.trans hm.symm).le⟩, hGe, ?_, ?_, ?_, ?_,
    ?_, ?_,
    fun d => PadicRoute.w2OrdDepth_of_w2OrdGe hGe d, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro g hg hgL
    rw [hall g hg hgL, ho]
  · intro g hg hgL h2
    rwa [hall g hg hgL, ← ho] at h2
  · intro g hg hgL m o hgm hlo
    have h1 := hnat g hg hgL m hgm
    rw [ho] at hlo
    have h2 : n = o := by exact_mod_cast hlo
    omega
  · intro g hg hgL h2
    rw [hall g hg hgL] at h2
    exact (ho.trans h2).le
  · intro g hg hgL m hgm _ h4
    rw [hall g hg hgL] at hgm
    rw [ho, hgm]
    exact_mod_cast h4
  · intro g hg hgL h1
    rw [hall g hg hgL] at h1
    exact (ho.trans h1).le
  · intro _ g hg hgL
    rw [hall g hg hgL, hr]
  · intro g hg hgL m hgm
    rw [hr, hnat g hg hgL m hgm]
  · intro g hg hgL d hgd
    rw [hall g hg hgL] at hgd
    show d = n
    exact_mod_cast hgd.symm
  · intro g hg hgL d m _ _ _ hz
    have hz' : d = n := hz
    rw [hr]
    exact le_of_eq hz'.symm
  · intro g hg hgL d m _ _ _ hz
    have hz' : d = n := hz
    rw [hr]
    exact le_of_eq hz'
  · intro g hg hgL d m hgm _ _ hz
    have hz' : d = n := hz
    rw [hnat g hg hgL m hgm]
    exact hz'.symm
  · intro g hg hgL d m _ _ _ hd
    rw [hr] at hd
    exact hd.symm

/-! ### Satisfiability in the BSD world, and the `ToySha` analogue -/

variable (p W)

/-- **Satisfiability of every hypothesis bundle of the `p`-adic route under BSD.** If
`BSDRank W` holds, the world of excess `0` satisfies, for any odd `p`, the known inputs
`IwasawaInputs`, the conjectures `[AS-11]`–`[AS-24]`, `[AS-27]`–`[AS-31]` and the higher
Gross–Zagier package `[AS-38]`–`[AS-42]`. So no hypothesis bundle of `BsdExp.PadicRoute`,
`BsdExp.DepthLadder`, `BsdExp.SelmerConverse`, `BsdExp.HigherGZRoute` is contradictory unless BSD
fails for `W`. -/
theorem bsdWorld_satisfiable [W.IsElliptic] (hp : p ≠ 2) (hB : BSDTrackA.BSDRank W) :
    PadicRoute.IwasawaInputs W p (0 : Module.End ℚ_[p] (SelW p W 0)) (charW p W 0)
        (kummerW p W 0) (heightW p W 0) ∧
      Conj.KatoDivisibility (charW p W 0) (charW p W 0) ∧ Conj.IMC (charW p W 0) (charW p W 0) ∧
      Conj.SUDivisibility (charW p W 0) (charW p W 0) ∧ Conj.Schneider W (heightW p W 0) ∧
      Conj.SelmerNoJordan (0 : Module.End ℚ_[p] (SelW p W 0)) ∧
      Conj.ShaPrimaryFinite W (kummerW p W 0) ∧ Conj.PadicRankUpper W (charW p W 0) ∧
      Conj.W2Ord W (charW p W 0) ∧ Conj.W2OrdInterp W (charW p W 0) ∧
      Conj.W2OrdHeegner W (charW p W 0) ∧ Conj.W2OrdParity W (charW p W 0) ∧
      Conj.W2OrdLeFirstOpen W (charW p W 0) ∧ Conj.W2OrdGeFirstOpen W (charW p W 0) ∧
      Conj.W2OrdLeRankOne W (charW p W 0) ∧ (∀ d, Conj.W2OrdDepth d W (charW p W 0)) ∧
      Conj.PConverseSelmer p W (SelW p W 0) ∧ Conj.SelmerParity p W (SelW p W 0) ∧
      Conj.NumberFieldHigherGZ p W (SelW p W 0) (zW (BSDTrackA.mwRank W + 0)) ∧
      Conj.HigherGZNonIsotropy W (zW (BSDTrackA.mwRank W + 0)) ∧
      Conj.HigherKolyvaginConverse p W (SelW p W 0) (zW (BSDTrackA.mwRank W + 0)) := by
  obtain ⟨f, hf, hL, hm⟩ := hB
  have hm' : analyticOrderAt f 1 = ((BSDTrackA.mwRank W + 0 : ℕ) : ℕ∞) := by
    rw [hm, add_zero]
  obtain ⟨h1, -, -, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    world_satisfies (p := p) 0 hf hL hm'
  obtain ⟨k1, k2, k3, k4, k5⟩ := padic_world p W 0
  refine ⟨iwasawaInputs_world p W hp 0, k1, k2, k3, k4, k5, (sha_world_iff p W 0).2 rfl, ?_,
    h1, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  show (charW p W 0).order ≤ _
  exact le_of_eq (by rw [order_charW, add_zero])

/-- **The analogue of `rank2sha`'s `ToySha`.** If `L(W,s)` had an entire continuation of order
`R + k` with `k ≥ 1`, the world of excess `k` would satisfy `IwasawaInputs`, `[AS-11]`–`[AS-13]`,
`[AS-15]`, `[AS-27]`, `[AS-28]` and the higher Gross–Zagier formula, Kolyvagin bound and class in
Selmer, while `[AS-14]` (`Ш[p^∞]` finite), `[AS-16]` and `BSDRank W` fail. So the hypotheses of
`PadicRoute.bsdRank_of_padic` other than `[AS-14]`, and those of
`HigherGZRoute.bsdRank_of_hgz_sha` other than `[AS-14]`, do not contain BSD: they are compatible
with a failure of BSD of excess `k`. -/
theorem sha_world [W.IsElliptic] (hp : p ≠ 2) {k : ℕ} (hk : 1 ≤ k) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    (hm : analyticOrderAt f 1 = ((BSDTrackA.mwRank W + k : ℕ) : ℕ∞)) :
    PadicRoute.IwasawaInputs W p (0 : Module.End ℚ_[p] (SelW p W k)) (charW p W k)
        (kummerW p W k) (heightW p W k) ∧
      Conj.KatoDivisibility (charW p W k) (charW p W k) ∧ Conj.IMC (charW p W k) (charW p W k) ∧
      Conj.Schneider W (heightW p W k) ∧ Conj.W2Ord W (charW p W k) ∧
      Conj.NumberFieldHigherGZ p W (SelW p W k) (zW (BSDTrackA.mwRank W + k)) ∧
      ¬ Conj.ShaPrimaryFinite W (kummerW p W k) ∧ ¬ Conj.PadicRankUpper W (charW p W k) ∧
      ¬ BSDTrackA.BSDRank W := by
  obtain ⟨h1, -, -, -, -, -, -, -, -, -, -, -, h13, -, -⟩ := world_satisfies (p := p) k hf hL hm
  obtain ⟨k1, k2, -, k4, -⟩ := padic_world p W k
  refine ⟨iwasawaInputs_world p W hp k, k1, k2, k4, h1, h13, fun h => ?_, fun h => ?_,
    fun hB => ?_⟩
  · have := (sha_world_iff p W k).1 h
    omega
  · have h' : (charW p W k).order ≤ (BSDTrackA.mwRank W : ℕ∞) := h
    rw [order_charW] at h'
    have : BSDTrackA.mwRank W + k ≤ BSDTrackA.mwRank W := by exact_mod_cast h'
    omega
  · obtain ⟨g, hg, hgL, hgm⟩ := hB
    rw [order_eq_of_continuation hf hL hg hgL, hm] at hgm
    have : BSDTrackA.mwRank W + k = BSDTrackA.mwRank W := by exact_mod_cast hgm
    omega

/-! ### L-21: `W2-ord ∧ Sch^Ш` does not give `BSDRank` (I-15's counterexample world)

I-15 (`bsd-research/review/I-15-first-open-v3.md` §2 (c), project files) found in the integer
closure the world `(R, m, g, a, o, η, n, j) = (0, 2, 2, 2, 2, 0, 0, 0)`: rank `0`, `ord_∞ = 2`,
`V_p Ш[p^∞]` of dimension `2` with non-degenerate Bockstein. In Lean it is the world of excess `k`
(here for every `k ≥ 1`, and for `R = 0`, `k = 2` in `i15_world`). -/

/-- The Selmer side of the world of excess `k`, bundled (`RemainingForm.SelmerSide`). -/
noncomputable abbrev selmerSideW [W.IsElliptic] (k : ℕ) : RemainingForm.SelmerSide W p where
  Sel := SelW p W k
  kummer := kummerW p W k
  kummer_injective := kummerW_injective p W k

/-- The world of excess `k` satisfies `[AS-17(3)]` if `L(W,s)` has an entire continuation of
order `R + k` (satisfiability of the new name, manual §5.5). -/
theorem w2OrdLeRankThree_world (k : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    (hm : analyticOrderAt f 1 = ((BSDTrackA.mwRank W + k : ℕ) : ℕ∞)) :
    Conj.W2OrdLeRankThree W (charW p W k) := fun g hg hgL h3 =>
  ((order_charW p W k).trans
    (hm.symm.trans ((order_eq_of_continuation hf hL hg hgL).symm.trans h3))).le

/-- The world of excess `k` satisfies the Selmer-corank form `[AS-46]` if `L(W,s)` has an entire
continuation of order `R + k` (satisfiability of `[AS-46]`, manual §5.5). -/
theorem selmerRankBSD_world (k : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    (hm : analyticOrderAt f 1 = ((BSDTrackA.mwRank W + k : ℕ) : ℕ∞)) :
    Conj.SelmerRankBSD p W (SelW p W k) :=
  ⟨f, hf, hL, by rw [hm, finrank_selW]⟩

/-- **`W2-ord ∧ Sch^Ш ⊬ BSDRank`** (L-21, the Lean form of I-15 §2 (c)). If `L(W,s)` had an entire
continuation of order `R + k` with `k ≥ 1`, the world of excess `k` would satisfy the known inputs
`IwasawaInputs`, the main conjecture `[AS-12]`, Schneider's conjecture `[AS-13]` on `W(ℚ)`, the
Selmer-form Schneider conjecture `[AS-28]` (the Bockstein form on `Sel` is the dot product, which is
non-degenerate), `W2-ord` `[AS-15]`, the row W3 `[AS-17(3)]` and the Selmer-corank form `[AS-46]`
of BSD (which `RemainingForm.selmerRankBSD_of_w2Ord_selmerNoJordan` derives), while `O1_p` `[AS-14]`
and `BSDRank W` fail. So `[AS-14]` is used in `RemainingForm.bsdRank_of_w2Ord_selmerNoJordan_sha`
and `PadicRoute.bsdRank_of_padic`, and `Sch^Ш = [AS-13] ∧ [AS-28]` cannot replace it.

**This is a world of abstract data, not a real curve.** The Selmer space, Kummer map, Bockstein
form and `L_p` are built from `W(ℚ)` by hand, and the hypothesis on the order of `L(W,s)` is one
that BSD predicts is never satisfied. The theorem says that the listed hypotheses do not contain
`[AS-14]`; it does not say BSD fails for any `W`. -/
theorem remaining_world [W.IsElliptic] (hp : p ≠ 2) {k : ℕ} (hk : 1 ≤ k) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    (hm : analyticOrderAt f 1 = ((BSDTrackA.mwRank W + k : ℕ) : ℕ∞)) :
    PadicRoute.IwasawaInputs W p (0 : Module.End ℚ_[p] (SelW p W k)) (charW p W k)
        (selmerSideW p W k).kummer (heightW p W k) ∧
      Conj.IMC (charW p W k) (charW p W k) ∧ Conj.Schneider W (heightW p W k) ∧
      Conj.SelmerNoJordan (0 : Module.End ℚ_[p] (SelW p W k)) ∧
      (dot ℚ_[p] (Fin (BSDTrackA.mwRank W) ⊕ Fin k)).Nondegenerate ∧
      Conj.W2Ord W (charW p W k) ∧ Conj.W2OrdLeRankThree W (charW p W k) ∧
      Conj.SelmerRankBSD p W (selmerSideW p W k).Sel ∧
      ¬ Conj.ShaPrimaryFinite W (selmerSideW p W k).kummer ∧ ¬ BSDTrackA.BSDRank W := by
  classical
  have hI : PadicRoute.IwasawaInputs W p (0 : Module.End ℚ_[p] (SelW p W k)) (charW p W k)
      (selmerSideW p W k).kummer (heightW p W k) := iwasawaInputs_world p W hp k
  obtain ⟨-, hIMC, -, hSch, hJ⟩ := padic_world p W k
  have hW2 : Conj.W2Ord W (charW p W k) := (world_satisfies (p := p) k hf hL hm).1
  refine ⟨hI, hIMC, hSch, hJ, dot_nondegenerate _ _, hW2, w2OrdLeRankThree_world p W k hf hL hm,
    RemainingForm.selmerRankBSD_of_w2Ord_selmerNoJordan (selmerSideW p W k) hI hIMC hJ hW2,
    fun h => ?_, fun hB => ?_⟩
  · have := (sha_world_iff p W k).1 h
    omega
  · obtain ⟨g, hg, hgL, hgm⟩ := hB
    rw [order_eq_of_continuation hf hL hg hgL, hm] at hgm
    have : BSDTrackA.mwRank W + k = BSDTrackA.mwRank W := by exact_mod_cast hgm
    omega

/-- **I-15's world exactly**: rank `0`, `ord_∞ = 2`, `r_p = 2` (so `V_p Ш[p^∞]` has dimension
`2`), non-degenerate Bockstein form; `W2-ord`, `[AS-12]`, `[AS-13]`, `[AS-28]` and `[AS-46]` hold,
`[AS-14]` and `BSDRank W` fail. Abstract data, conditional on a continuation of order `2` for a
curve of rank `0` (which BSD predicts does not exist); see `remaining_world`. -/
theorem i15_world [W.IsElliptic] (hp : p ≠ 2) (h0 : BSDTrackA.mwRank W = 0) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    (h2 : analyticOrderAt f 1 = 2) :
    finrank ℚ_[p] (SelW p W 2) = 2 ∧
      PadicRoute.IwasawaInputs W p (0 : Module.End ℚ_[p] (SelW p W 2)) (charW p W 2)
        (selmerSideW p W 2).kummer (heightW p W 2) ∧
      Conj.IMC (charW p W 2) (charW p W 2) ∧ Conj.Schneider W (heightW p W 2) ∧
      Conj.SelmerNoJordan (0 : Module.End ℚ_[p] (SelW p W 2)) ∧
      (dot ℚ_[p] (Fin (BSDTrackA.mwRank W) ⊕ Fin 2)).Nondegenerate ∧
      Conj.W2Ord W (charW p W 2) ∧ Conj.SelmerRankBSD p W (selmerSideW p W 2).Sel ∧
      ¬ Conj.ShaPrimaryFinite W (selmerSideW p W 2).kummer ∧ ¬ BSDTrackA.BSDRank W := by
  have hm : analyticOrderAt f 1 = ((BSDTrackA.mwRank W + 2 : ℕ) : ℕ∞) := by
    simp [h2, h0]
  obtain ⟨a1, a2, a3, a4, a5, a6, -, a8, a9, a10⟩ := remaining_world p W hp (k := 2) (by norm_num)
    hf hL hm
  exact ⟨by simp [finrank_selW, h0], a1, a2, a3, a4, a5, a6, a8, a9, a10⟩

end World

/-! ### `[AS-29]` and `[AS-30]` are both used in `X₃⁻` (`BsdExp.SelmerConverse`) -/

section SelmerConverse

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℚ}

/-- Without `[AS-29]`: `Sel = ℚ_p` satisfies `[AS-30]` when `ord_∞ = 3`, and `3 ≤ r_p` fails. -/
theorem selmerConverse_needs_pconverse {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) (h3 : analyticOrderAt f 1 = 3) :
    Conj.SelmerParity p W (Fin 1 → ℚ_[p]) ∧ ¬ 3 ≤ finrank ℚ_[p] (Fin 1 → ℚ_[p]) := by
  refine ⟨fun g hg hgL m hgm => ?_, by rw [Module.finrank_fin_fun]; omega⟩
  rw [order_eq_of_continuation hf hL hg hgL, h3] at hgm
  have : m = 3 := by exact_mod_cast hgm.symm
  rw [Module.finrank_fin_fun]
  omega

/-- Without `[AS-30]`: `Sel = ℚ_p²` satisfies `[AS-29]` (vacuously), and `3 ≤ r_p` fails. -/
theorem selmerConverse_needs_parity :
    Conj.PConverseSelmer p W (Fin 2 → ℚ_[p]) ∧ ¬ 3 ≤ finrank ℚ_[p] (Fin 2 → ℚ_[p]) := by
  refine ⟨fun h => absurd h (by rw [Module.finrank_fin_fun]; omega), by
    rw [Module.finrank_fin_fun]; omega⟩

end SelmerConverse

/-! ### Each higher Gross–Zagier relation alone is satisfiable -/

section HigherGZ

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℚ}

/-- Each relation `[AS-38]`–`[AS-42]` alone is satisfied by a constant class, for **every** `Sel`:
the formula `[AS-38]` and the Kolyvagin converse `[AS-41]` by `z ≡ True`, non-isotropy `[AS-39]`,
the Kolyvagin bound `[AS-40]` and the class in Selmer `[AS-42]` by `z ≡ False`. (The docstring of
`BsdExp/ConjecturesHigherGZ.lean` said "by `z d := (ord_∞ = d)`"; that class satisfies
`[AS-38]` and `[AS-39]` for every `Sel`, but `[AS-40]`–`[AS-42]` only when `r_p = ord_∞`.) -/
theorem higherGZ_each_relation_satisfiable (Sel : Type*) [AddCommGroup Sel] [Module ℚ_[p] Sel] :
    Conj.HigherGZFormula W (fun _ => True) ∧ Conj.HigherKolyvaginConverse p W Sel (fun _ => True) ∧
      Conj.HigherGZNonIsotropy W (fun _ => False) ∧
      Conj.HigherKolyvaginUpper p W Sel (fun _ => False) ∧
      Conj.HigherSelmerClass p W Sel (fun _ => False) :=
  ⟨fun _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ h => False.elim h,
    fun _ _ _ _ _ _ _ _ h => False.elim h, fun _ _ _ _ _ _ _ _ h => False.elim h⟩

/-- The class `z d := (ord_∞ = d)` of the docstring satisfies `[AS-38]` and `[AS-39]` for every
`Sel` (given a continuation `f`). -/
theorem higherGZ_formula_nonIso_of_order {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) :
    Conj.HigherGZFormula W (fun d => analyticOrderAt f 1 = d) ∧
      Conj.HigherGZNonIsotropy W (fun d => analyticOrderAt f 1 = d) := by
  refine ⟨fun g hg hgL d hgd => ?_, fun g hg hgL d m hgm _ _ hz => ?_⟩
  · rw [← order_eq_of_continuation hf hL hg hgL]
    exact hgd
  · rw [order_eq_of_continuation hf hL hg hgL] at hgm
    rw [hz] at hgm
    exact_mod_cast hgm.symm

end HigherGZ

end BsdExp.Witnesses
