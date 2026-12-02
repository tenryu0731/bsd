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
* `arrowA1_world`, `arrowA2_world`, `arrowA3_world` (L-22, A-54) — none of the three arrows
  among `W2-ord` `[AS-15]`, `Sch^Sel` `[AS-28]`, `O1_p` `[AS-14]` follows from the other two
  together with the known theorems stated in the zone; the A2 world (rank `2`, `ord_∞ = 4`,
  Jordan type `(3,1)`) shows that `RemainingForm.selmerNoJordan_of_w2Ord_of_order_le_three`
  (`ord_∞ ≤ 3`) is sharp.
* `pconverse_needed_world` (L-24, F-40) — the world `(1, 3, 1, 3)` (rank `1`, `ord_∞ = 3`, Jordan
  type `(3)`): every hypothesis of `selmerNoJordan_of_w2Ord_of_order_le_three` except `[AS-29]`
  holds and `[AS-28]` fails.
* `layer_world`, `exists_layer_world` (L-24, F-42 (e)) — at any odd prime, the uniform world
  `g = layerRank R m` satisfies every known statement of the zone that does not involve `W2-ord`
  there, for every `(R, m)` with `m ≤ 1 ⇒ R ≤ m`: a second prime does not remove the worlds above.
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
    Conj.W2OrdLeRankThree W (charW p W k) := fun _ hg hgL h3 =>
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
`[AS-14]` *relative to* that order hypothesis (F-40 M6): a proof of `[AS-14]` from them, uniform in
the data, would give `ord_∞ ≤ rank` for every `W/ℚ` with an entire continuation, a part of BSD.
It does not say BSD fails for any `W`. -/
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
  exact ⟨by simp [h0], a1, a2, a3, a4, a5, a6, a8, a9, a10⟩

/-! ### L-22: the three arrows among `W2-ord`, `Sch^Sel`, `O1_p` do not hold (A-54)

A-54 (`bsd-research/review/A-54-arrows.md`, project files) showed in the integer closure of I-15
that none of the three arrows among the remaining conditions `W2-ord` `[AS-15]`, `Sch^Sel`
`[AS-28]`, `O1_p` `[AS-14]` holds for every analytic rank. The minimal counterexample worlds
`(R, m, g, a) = (rank, ord_∞, r_p, ord_T L_p)` are:

* A1 `W2-ord ∧ [AS-28] ⊬ [AS-14]`: `(0, 2, 2, 2)` (the world of I-15), `arrowA1_world`;
* A2 `W2-ord ∧ [AS-14] ⊬ [AS-28]`: `(2, 4, 2, 4)` with Jordan type `(3,1)` at `T = 0`,
  `arrowA2_world` (for `m ≤ 3` the arrow holds: `RemainingForm.selmerNoJordan_of_w2Ord_of_order_le_three`);
* A3 `[AS-28] ∧ [AS-14] ⊬ W2-ord`: `(4, 2, 4, 4)`, `arrowA3_world` (every `m ≠ R` of the same
  parity, `m, R ≥ 2`) and `arrowA3_minimal`.

Each world also satisfies the known theorems in the closure that can be stated here: the
inputs `IwasawaInputs`, Kato `[AS-11]` (inside `[AS-12]`), `[AS-19]`–`[AS-21]` and `[AS-29]`,
`[AS-30]`. So the arrows need inputs beyond these (A-54 §0.3: A1 `[AS-16]`; A2 `U_a`, `[AS-13]`
or `[AS-16]`; A3 `W2-ord` itself or `BSDRank`).

**These are worlds of abstract data, not real curves.** The Selmer space, Kummer map, Iwasawa
module, Bockstein form and `L_p` are built by hand from `W(ℚ)`, and each world is conditional on
an entire continuation of `L(W,s)` of an order that BSD predicts does not occur for the given
rank. So these are **relative non-implications**, not independence in the model-theoretic sense
(F-40 M6): a proof of an arrow from the listed hypotheses, uniform in the data, would rule out the
order assumed in the corresponding world (A1: `ord_∞ = rank + k`, `k ≥ 1`; A2: `ord_∞ = 4` in rank
`2`; A3: `ord_∞ ≠ rank` with `ord_∞ ≡ rank mod 2`), which is itself a part of BSD and open. They do
not say that BSD or any of the named conjectures fails for any `W`. -/

/-- **Arrow A1: `W2-ord ∧ Sch^Sel ⊬ O1_p`** (A-54, minimal world `(0, 2, 2, 2)`, the world of I-15;
`i15_world` with the known theorems added). If `L(W,s)` had an entire continuation of order `2`
for a curve of rank `0`, the world of excess `2` would satisfy `IwasawaInputs`, `[AS-12]`,
`[AS-13]`, `[AS-28]`, `W2-ord`, `[AS-19]`–`[AS-21]`, `[AS-29]` and `[AS-30]`, while `[AS-14]` and
`BSDRank W` fail. Abstract data, not a real curve. -/
theorem arrowA1_world [W.IsElliptic] (hp : p ≠ 2) (h0 : BSDTrackA.mwRank W = 0) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    (h2 : analyticOrderAt f 1 = 2) :
    PadicRoute.IwasawaInputs W p (0 : Module.End ℚ_[p] (SelW p W 2)) (charW p W 2)
        (selmerSideW p W 2).kummer (heightW p W 2) ∧
      Conj.IMC (charW p W 2) (charW p W 2) ∧ Conj.Schneider W (heightW p W 2) ∧
      Conj.SelmerNoJordan (0 : Module.End ℚ_[p] (SelW p W 2)) ∧ Conj.W2Ord W (charW p W 2) ∧
      Conj.W2OrdInterp W (charW p W 2) ∧ Conj.W2OrdHeegner W (charW p W 2) ∧
      Conj.W2OrdParity W (charW p W 2) ∧ Conj.PConverseSelmer p W (SelW p W 2) ∧
      Conj.SelmerParity p W (SelW p W 2) ∧
      ¬ Conj.ShaPrimaryFinite W (selmerSideW p W 2).kummer ∧ ¬ BSDTrackA.BSDRank W := by
  have hm : analyticOrderAt f 1 = ((BSDTrackA.mwRank W + 2 : ℕ) : ℕ∞) := by
    simp [h2, h0]
  obtain ⟨-, a1, a2, a3, a4, -, a6, -, a9, a10⟩ := i15_world p W hp h0 hf hL h2
  obtain ⟨-, -, -, b4, b5, b6, -, -, -, -, b11, b12, -, -, -⟩ :=
    world_satisfies (p := p) 2 hf hL hm
  exact ⟨a1, a2, a3, a4, a6, b4, b5, b6, b11, b12, a9, a10⟩

/-! #### The world of arrow A2: rank `2`, `ord = 4`, Jordan type `(3,1)` -/

/-- The `i`-th coordinate on `ℚ_p^n`. -/
noncomputable abbrev coordW {n : ℕ} (i : Fin n) : (Fin n → ℚ_[p]) →ₗ[ℚ_[p]] ℚ_[p] :=
  LinearMap.proj i

/-- The nilpotent endomorphism of Jordan type `(3,1)` on `ℚ_p^4` (the Iwasawa module of the world
of arrow A2, with `T` the action of `γ - 1`): `e₂ ↦ e₁ ↦ e₀ ↦ 0`, `e₃ ↦ 0`. -/
noncomputable def jordan31 : Module.End ℚ_[p] (Fin 4 → ℚ_[p]) :=
  LinearMap.pi ![coordW p (1 : Fin 4), coordW p (2 : Fin 4), 0, 0]

theorem jordan31_apply (v : Fin 4 → ℚ_[p]) : jordan31 p v = ![v 1, v 2, 0, 0] := by
  funext i
  fin_cases i <;> simp [jordan31, coordW]

theorem jordan31_isNilpotent : IsNilpotent (jordan31 p) := by
  refine ⟨3, LinearMap.ext fun v => ?_⟩
  rw [pow_three]
  show jordan31 p (jordan31 p (jordan31 p v)) = 0
  rw [jordan31_apply, jordan31_apply, jordan31_apply]
  funext i
  fin_cases i <;> simp

theorem charpoly_jordan31 : (jordan31 p).charpoly = Polynomial.X ^ 4 := by
  rw [(jordan31_isNilpotent p).charpoly_eq_X_pow_finrank, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin]

/-- `ℚ_p^2 → ker T`, `(x₀, x₁) ↦ (x₀, 0, 0, x₁)`. -/
noncomputable def iota31 : (Fin 2 → ℚ_[p]) →ₗ[ℚ_[p]] (Fin 4 → ℚ_[p]) :=
  LinearMap.pi ![coordW p (0 : Fin 2), 0, 0, coordW p (1 : Fin 2)]

theorem iota31_apply (x : Fin 2 → ℚ_[p]) : iota31 p x = ![x 0, 0, 0, x 1] := by
  funext i
  fin_cases i <;> simp [iota31, coordW]

/-- `ℚ_p^4 → ℚ_p^2`, `v ↦ (v₂, v₃)`, whose kernel is `range T`. -/
noncomputable def pi31 : (Fin 4 → ℚ_[p]) →ₗ[ℚ_[p]] (Fin 2 → ℚ_[p]) :=
  LinearMap.pi ![coordW p (2 : Fin 4), coordW p (3 : Fin 4)]

theorem pi31_apply (v : Fin 4 → ℚ_[p]) : pi31 p v = ![v 2, v 3] := by
  funext i
  fin_cases i <;> simp [pi31, coordW]

theorem jordan31_iota31 (x : Fin 2 → ℚ_[p]) : jordan31 p (iota31 p x) = 0 := by
  rw [jordan31_apply, iota31_apply]
  funext i
  fin_cases i <;> simp

/-- `ker T ≅ ℚ_p^2` (the Selmer space of the world). -/
noncomputable def iotaEquiv31 : (Fin 2 → ℚ_[p]) ≃ₗ[ℚ_[p]] LinearMap.ker (jordan31 p) :=
  LinearEquiv.ofBijective
    ((iota31 p).codRestrict (LinearMap.ker (jordan31 p))
      fun x => LinearMap.mem_ker.2 (jordan31_iota31 p x))
    ⟨fun x y h => by
      have h' : iota31 p x = iota31 p y := congrArg Subtype.val h
      rw [iota31_apply, iota31_apply] at h'
      funext i
      fin_cases i
      · simpa using congrFun h' 0
      · simpa using congrFun h' 3,
     fun ⟨v, hv⟩ => by
      have hv' := LinearMap.mem_ker.1 hv
      rw [jordan31_apply] at hv'
      have h1 : v 1 = 0 := by simpa using congrFun hv' 0
      have h2 : v 2 = 0 := by simpa using congrFun hv' 1
      refine ⟨![v 0, v 3], Subtype.ext ?_⟩
      show iota31 p ![v 0, v 3] = v
      rw [iota31_apply]
      funext i
      fin_cases i <;> simp [h1, h2]⟩

theorem range_jordan31_eq_ker_pi31 :
    LinearMap.range (jordan31 p) = LinearMap.ker (pi31 p) := by
  ext v
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨w, rfl⟩
    rw [pi31_apply, jordan31_apply]
    funext i
    fin_cases i <;> simp
  · intro hv
    rw [pi31_apply] at hv
    have h2 : v 2 = 0 := by simpa using congrFun hv 0
    have h3 : v 3 = 0 := by simpa using congrFun hv 1
    refine ⟨![0, v 0, v 1, 0], ?_⟩
    rw [jordan31_apply]
    funext i
    fin_cases i <;> simp [h2, h3]

theorem pi31_surjective : Function.Surjective (pi31 p) := fun y =>
  ⟨![0, 0, y 0, y 1], by
    rw [pi31_apply]
    funext i
    fin_cases i <;> simp⟩

/-- The control isomorphism `coker T ≅ (ℚ_p^2)^*` of the world: `v ↦ ⟨(v₂, v₃), ·⟩`. -/
noncomputable def ctrl31 :
    ((Fin 4 → ℚ_[p]) ⧸ LinearMap.range (jordan31 p)) ≃ₗ[ℚ_[p]]
      Module.Dual ℚ_[p] (Fin 2 → ℚ_[p]) :=
  (Submodule.quotEquivOfEq _ _ (range_jordan31_eq_ker_pi31 p)).trans
    (((pi31 p).quotKerEquivOfSurjective (pi31_surjective p)).trans
      ((dot ℚ_[p] (Fin 2)).toDual (dot_nondegenerate _ _)))

/-- The Bockstein form of the world on `ℚ_p^2`: `(x, y) ↦ x₁ y₁` (rank `1`). -/
noncomputable def bock31 : LinearMap.BilinForm ℚ_[p] (Fin 2 → ℚ_[p]) :=
  (dot ℚ_[p] (Fin 2)).compl₁₂ (pi31 p ∘ₗ iota31 p) LinearMap.id

theorem bock31_apply (x y : Fin 2 → ℚ_[p]) : bock31 p x y = x 1 * y 1 := by
  simp [bock31, dot_apply, pi31_apply, iota31_apply, dotProduct, Fin.sum_univ_two]

/-- A basis of `ℚ_p ⊗ W(ℚ)` indexed by `Fin 2`, for a curve of rank `2`. -/
noncomputable def basis2 [W.IsElliptic] (h2 : BSDTrackA.mwRank W = 2) :
    Basis (Fin 2) ℚ_[p] (ℚ_[p] ⊗[ℤ] W.toAffine.Point) :=
  Module.finBasisOfFinrankEq ℚ_[p] _ (by rw [PadicRoute.finrank_tensor_point W ℚ_[p], h2])

/-- The Kummer map of the world of arrow A2: coordinates in `basis2` (an isomorphism, so
`Ш[p^∞]` is finite in this world). -/
noncomputable def kummer2 [W.IsElliptic] (h2 : BSDTrackA.mwRank W = 2) :
    ℚ_[p] ⊗[ℤ] W.toAffine.Point →ₗ[ℚ_[p]] (Fin 2 → ℚ_[p]) :=
  (basis2 p W h2).equivFun.toLinearMap

theorem kummer2_basis [W.IsElliptic] (h2 : BSDTrackA.mwRank W = 2) (i j : Fin 2) :
    kummer2 p W h2 (basis2 p W h2 i) j = if i = j then 1 else 0 :=
  (basis2 p W h2).equivFun_self i j

/-- The cyclotomic height of the world: the Bockstein form read through `kummer2`. -/
noncomputable def height31 [W.IsElliptic] (h2 : BSDTrackA.mwRank W = 2) :
    LinearMap.BilinForm ℚ_[p] (ℚ_[p] ⊗[ℤ] W.toAffine.Point) :=
  (bock31 p).compl₁₂ (kummer2 p W h2) (kummer2 p W h2)

theorem height31_apply [W.IsElliptic] (h2 : BSDTrackA.mwRank W = 2)
    (a b : ℚ_[p] ⊗[ℤ] W.toAffine.Point) :
    height31 p W h2 a b = kummer2 p W h2 a 1 * kummer2 p W h2 b 1 :=
  bock31_apply p _ _

theorem finrank_fin2 : finrank ℚ_[p] (Fin 2 → ℚ_[p]) = 2 := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- `IwasawaInputs` holds in the world of arrow A2 (`charSeries = T^4`, `T` of Jordan type
`(3,1)`, `Sel = ℚ_p^2`, Bockstein form `x₁ y₁`). -/
theorem iwasawaInputs_world31 [W.IsElliptic] (hp : p ≠ 2) (h2 : BSDTrackA.mwRank W = 2) :
    PadicRoute.IwasawaInputs W p (jordan31 p) (PowerSeries.X ^ 4 : PowerSeries ℤ_[p])
      (kummer2 p W h2) (height31 p W h2) where
  p_ne_two := hp
  char_ne_zero := pow_ne_zero _ PowerSeries.X_ne_zero
  charpoly_eq := fun c u g _ hg h => by
    rw [eq_X_pow_of_factorization _ c u g hg h, Polynomial.map_pow, Polynomial.map_X,
      charpoly_jordan31]
  kummer_injective := fun x y h => (basis2 p W h2).equivFun.injective h
  bockstein := ⟨ctrl31 p, iotaEquiv31 p, bock31 p, fun _ _ => rfl, fun _ _ => rfl⟩
  height_symm := fun a b => by rw [height31_apply, height31_apply, mul_comm]

/-- **Arrow A2: `W2-ord ∧ O1_p ⊬ Sch^Sel`** (A-54, minimal world `(2, 4, 2, 4)`, Jordan type
`(3,1)`). If `L(W,s)` had an entire continuation of order `4` for a curve of rank `2`, the
world (`V = ℚ_p^4` with `T` of Jordan type `(3,1)`, `charSeries = L_p = T^4`, `Sel = ℚ_p^2 ≅
ℚ_p ⊗ W(ℚ)`, Bockstein form `x₁ y₁`) would satisfy `IwasawaInputs`, `[AS-12]`, `W2-ord`,
`[AS-19]`–`[AS-21]`, `[AS-29]`, `[AS-30]` and `O1_p` `[AS-14]`, and its cyclotomic height would
be nonzero, while `[AS-28]`, `[AS-13]`, the Selmer form `[AS-46]` and `BSDRank W` fail. With
`RemainingForm.selmerNoJordan_of_w2Ord_of_order_le_three`, the order `4` is the first one at
which the arrow fails. Abstract data, not a real curve. -/
theorem arrowA2_world [W.IsElliptic] (hp : p ≠ 2) (h2 : BSDTrackA.mwRank W = 2) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    (h4 : analyticOrderAt f 1 = 4) :
    PadicRoute.IwasawaInputs W p (jordan31 p) (PowerSeries.X ^ 4 : PowerSeries ℤ_[p])
        (kummer2 p W h2) (height31 p W h2) ∧
      Conj.IMC (PowerSeries.X ^ 4 : PowerSeries ℤ_[p]) (PowerSeries.X ^ 4) ∧
      Conj.W2Ord W (PowerSeries.X ^ 4 : PowerSeries ℤ_[p]) ∧
      Conj.W2OrdInterp W (PowerSeries.X ^ 4 : PowerSeries ℤ_[p]) ∧
      Conj.W2OrdHeegner W (PowerSeries.X ^ 4 : PowerSeries ℤ_[p]) ∧
      Conj.W2OrdParity W (PowerSeries.X ^ 4 : PowerSeries ℤ_[p]) ∧
      Conj.PConverseSelmer p W (Fin 2 → ℚ_[p]) ∧ Conj.SelmerParity p W (Fin 2 → ℚ_[p]) ∧
      Conj.ShaPrimaryFinite W (kummer2 p W h2) ∧ height31 p W h2 ≠ 0 ∧
      ¬ Conj.SelmerNoJordan (jordan31 p) ∧ ¬ Conj.Schneider W (height31 p W h2) ∧
      ¬ Conj.SelmerRankBSD p W (Fin 2 → ℚ_[p]) ∧ ¬ BSDTrackA.BSDRank W := by
  have hall : ∀ g : ℂ → ℂ, Differentiable ℂ g → (∀ s : ℂ, 3 / 2 < s.re → g s = W.LSeries s) →
      analyticOrderAt g 1 = 4 := fun g hg hgL => by
    rw [order_eq_of_continuation hf hL hg hgL, h4]
  have hLp : (PowerSeries.X ^ 4 : PowerSeries ℤ_[p]).order = 4 := by
    rw [PowerSeries.order_X_pow, Nat.cast_ofNat]
  have hdiv : PowerSeries.C ((p : ℤ_[p]) ^ 0) * (PowerSeries.X ^ 4 : PowerSeries ℤ_[p]) =
      PowerSeries.X ^ 4 * 1 := by
    rw [pow_zero, map_one, one_mul, mul_one]
  refine ⟨iwasawaInputs_world31 p W hp h2, ⟨⟨0, 1, hdiv⟩, ⟨0, 1, hdiv⟩⟩,
    ⟨f, hf, hL, h4.trans hLp.symm⟩, fun g hg hgL => by rw [hall g hg hgL, hLp],
    fun _ _ _ _ => by
      rw [hLp]
      exact_mod_cast (show (2 : ℕ) ≤ 4 by norm_num),
    fun g hg hgL m n hm hn => by
      rw [hall g hg hgL] at hm
      rw [hLp] at hn
      have hm' : m = 4 := by exact_mod_cast hm.symm
      have hn' : n = 4 := by exact_mod_cast hn.symm
      omega,
    fun h => absurd h (by rw [finrank_fin2]; norm_num),
    fun g hg hgL m hm => by
      rw [hall g hg hgL] at hm
      have hm' : m = 4 := by exact_mod_cast hm.symm
      rw [finrank_fin2]
      omega,
    (basis2 p W h2).equivFun.surjective, fun h => ?_, fun hJ => ?_, fun hS => ?_,
    fun ⟨g, hg, hgL, hgm⟩ => ?_, fun ⟨g, hg, hgL, hgm⟩ => ?_⟩
  · have h1 := LinearMap.congr_fun₂ h (basis2 p W h2 1) (basis2 p W h2 1)
    rw [height31_apply, kummer2_basis] at h1
    simp at h1
  · have hv : jordan31 p (jordan31 p ![0, 1, 0, 0]) = 0 := by
      rw [jordan31_apply, jordan31_apply]
      funext i
      fin_cases i <;> simp
    have h0 := congrFun (hJ _ hv) 0
    rw [jordan31_apply] at h0
    simp at h0
  · obtain ⟨hl, -⟩ := hS
    exact (basis2 p W h2).ne_zero 0 (hl _ fun y => by
      rw [height31_apply, kummer2_basis]
      simp)
  · rw [hall g hg hgL, finrank_fin2] at hgm
    have : (4 : ℕ) = 2 := by exact_mod_cast hgm
    omega
  · rw [hall g hg hgL, h2] at hgm
    have : (4 : ℕ) = 2 := by exact_mod_cast hgm
    omega

/-! #### The world of arrow A3: `ord_∞ ≠ rank` with `Sch^Sel` and `O1_p` -/

/-- **Arrow A3: `Sch^Sel ∧ O1_p ⊬ W2-ord`** (A-54). If `L(W,s)` had an entire continuation of
order `m ≠ R = rank W(ℚ)` with `m ≡ R mod 2` and `m, R ≥ 2`, the world of excess `0`
(`Sel = ℚ_p ⊗ W(ℚ)`, `T = 0`, `charSeries = L_p = T^R`, Bockstein = dot product) would satisfy
`IwasawaInputs`, `[AS-12]`, `[AS-13]`, `[AS-28]`, `[AS-14]`, `[AS-19]`–`[AS-21]`, `[AS-29]` and
`[AS-30]`, while `W2-ord`, the Selmer form `[AS-46]` and `BSDRank W` fail. For `m < R` it is the
failure of the `(Σ)` half, for `m > R` of the `(T)` half. The minimal world of A-54 is
`arrowA3_minimal` (`R = 4`, `m = 2`). Abstract data, not a real curve. -/
theorem arrowA3_world [W.IsElliptic] (hp : p ≠ 2) {m : ℕ} (hmR : m ≠ BSDTrackA.mwRank W)
    (hR : 2 ≤ BSDTrackA.mwRank W) (hm2 : 2 ≤ m) (hpar : m % 2 = BSDTrackA.mwRank W % 2)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    (hm : analyticOrderAt f 1 = m) :
    PadicRoute.IwasawaInputs W p (0 : Module.End ℚ_[p] (SelW p W 0)) (charW p W 0)
        (kummerW p W 0) (heightW p W 0) ∧
      Conj.IMC (charW p W 0) (charW p W 0) ∧ Conj.Schneider W (heightW p W 0) ∧
      Conj.SelmerNoJordan (0 : Module.End ℚ_[p] (SelW p W 0)) ∧
      Conj.ShaPrimaryFinite W (kummerW p W 0) ∧
      Conj.W2OrdInterp W (charW p W 0) ∧ Conj.W2OrdHeegner W (charW p W 0) ∧
      Conj.W2OrdParity W (charW p W 0) ∧ Conj.PConverseSelmer p W (SelW p W 0) ∧
      Conj.SelmerParity p W (SelW p W 0) ∧
      ¬ Conj.W2Ord W (charW p W 0) ∧ ¬ Conj.SelmerRankBSD p W (SelW p W 0) ∧
      ¬ BSDTrackA.BSDRank W := by
  have hall : ∀ g : ℂ → ℂ, Differentiable ℂ g → (∀ s : ℂ, 3 / 2 < s.re → g s = W.LSeries s) →
      analyticOrderAt g 1 = m := fun g hg hgL => by
    rw [order_eq_of_continuation hf hL hg hgL, hm]
  have hLp : (charW p W 0).order = (BSDTrackA.mwRank W : ℕ∞) := by
    rw [order_charW, add_zero]
  have hr : finrank ℚ_[p] (SelW p W 0) = BSDTrackA.mwRank W := by
    rw [finrank_selW, add_zero]
  obtain ⟨-, k2, -, k4, k5⟩ := padic_world p W 0
  refine ⟨iwasawaInputs_world p W hp 0, k2, k4, k5, (sha_world_iff p W 0).2 rfl,
    fun g hg hgL => ?_, fun _ _ _ _ => ?_, fun g hg hgL m' n hm' hn => ?_,
    fun h => absurd h (by rw [hr]; omega), fun g hg hgL m' hm' => ?_,
    fun ⟨g, hg, hgL, hgm⟩ => ?_, fun ⟨g, hg, hgL, hgm⟩ => ?_, fun ⟨g, hg, hgL, hgm⟩ => ?_⟩
  · rw [hall g hg hgL, hLp]
    have h1 : ¬ ((m : ℕ∞) = 0) := by exact_mod_cast (show m ≠ 0 by omega)
    have h2 : ¬ ((BSDTrackA.mwRank W : ℕ∞) = 0) := by
      exact_mod_cast (show BSDTrackA.mwRank W ≠ 0 by omega)
    exact iff_of_false h1 h2
  · rw [hLp]
    exact_mod_cast hR
  · rw [hall g hg hgL] at hm'
    rw [hLp] at hn
    have h1 : m' = m := by exact_mod_cast hm'.symm
    have h2 : n = BSDTrackA.mwRank W := by exact_mod_cast hn.symm
    omega
  · rw [hall g hg hgL] at hm'
    have h1 : m' = m := by exact_mod_cast hm'.symm
    rw [hr]
    omega
  · rw [hall g hg hgL, hLp] at hgm
    exact hmR (by exact_mod_cast hgm)
  · rw [hall g hg hgL, hr] at hgm
    exact hmR (by exact_mod_cast hgm)
  · rw [hall g hg hgL] at hgm
    exact hmR (by exact_mod_cast hgm)

/-- **The minimal world of arrow A3** (A-54, `(R, m, g, a) = (4, 2, 4, 4)`): rank `4`,
`ord_∞ = 2`, `r_p = ord_T L_p = 4`; `[AS-13]`, `[AS-28]`, `[AS-14]` hold and `W2-ord` fails (the
`(Σ)` half `ord_p ≤ ord_∞` fails). Abstract data, conditional on a continuation of order `2` for
a curve of rank `4`; the full list of satisfied hypotheses is `arrowA3_world`. -/
theorem arrowA3_minimal [W.IsElliptic] (hp : p ≠ 2) (h4 : BSDTrackA.mwRank W = 4) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    (h2 : analyticOrderAt f 1 = 2) :
    finrank ℚ_[p] (SelW p W 0) = 4 ∧ (charW p W 0).order = 4 ∧
      Conj.Schneider W (heightW p W 0) ∧
      Conj.SelmerNoJordan (0 : Module.End ℚ_[p] (SelW p W 0)) ∧
      Conj.ShaPrimaryFinite W (kummerW p W 0) ∧ ¬ Conj.W2OrdLe W (charW p W 0) ∧
      ¬ Conj.W2Ord W (charW p W 0) := by
  have hm : analyticOrderAt f 1 = ((2 : ℕ) : ℕ∞) := by rw [h2, Nat.cast_ofNat]
  obtain ⟨-, -, a3, a4, a5, -, -, -, -, -, a11, -, -⟩ :=
    arrowA3_world p W hp (m := 2) (by omega) (by omega) le_rfl (by omega) hf hL hm
  refine ⟨by rw [finrank_selW, add_zero, h4], by rw [order_charW, add_zero, h4, Nat.cast_ofNat],
    a3, a4, a5,
    fun ⟨g, hg, hgL, hle⟩ => ?_, a11⟩
  rw [order_eq_of_continuation hf hL hg hgL, h2, order_charW, add_zero, h4] at hle
  have : (4 : ℕ) ≤ 2 := by exact_mod_cast hle
  omega

/-! #### L-23 (A-56): Jordan type `(2,2)` in the A2 world, and the supersingular layer

A-56 (`bsd-research/review/A-56-supersingular-layer.md` §0.3, project files) added the layer of a
good supersingular prime `s` to the A-54 closure. At `ord_∞ = 4`, rank `2`, the arrow A2 has two
Jordan types at `T = 0` in the closure: `(2,2)` (no block of size `1`, height `≡ 0` on `W(ℚ)`)
and `(3,1)`. In the `s` layer the row "`R ≥ 1 ⇒` the height is nonzero" is known (BPR 1993,
AKS 2609.35626 Cor. 1.3, read for the eigen-heights `h_α`, `h_β`) and kills `(2,2)` through the
row `η ≤ ρ` (Bockstein form vanishes when every element of `ker T` lies in `range T`); the
surviving world is `(R, m, g, a, ρ, j, η, n) = (2, 4, 2, 4, 1, 1, 1, 1)`. At an ordinary `p` the
same row is open (A-54 candidate "`R = 2 ⇒ h_p ≢ 0`").

Lean has only the ordinary Bockstein structure `PadicRoute.IwasawaInputs` over `ℚ_p` (the
`α`-component over `ℚ_p(α)` is not formalised; A-56 §5 calls the transfer of `SN2` to it an
inference). So this section records the linear-algebra content, uniformly in the prime:
* `height_eq_zero_of_ker_le_range`: `ker T ≤ range T ⇒` height `= 0` (the row `η ≤ ρ` at `ρ = 0`);
* `ker_jordan22_le_range`: Jordan type `(2,2)` has `ker T ≤ range T`;
* `not_iwasawaInputs_jordan22_of_height_ne_zero`: **the absence of type `(2,2)`** under the
  nontriviality of the height (known at a supersingular prime, open at an ordinary one);
* `arrowA2_world22`: without that input the type-`(2,2)` world exists (ordinary closure of A-54),
  with height `0`, `[AS-14]` and `W2-ord` true and `[AS-28]` false;
* `arrowA2s_world`: the surviving world `(2,4,2,4,1,1,1,1)` is the type-`(3,1)` world
  `arrowA2_world` (`ρ = j = 1`, height nonzero of rank `1`).
Both worlds are relative non-implications (conditional on a continuation of order `4` for a curve
of rank `2`, which BSD predicts does not occur), as in the rest of this section. -/

/-- **The row `η ≤ ρ` at `ρ = 0`** (A-54 `N2`, A-56 `SN2`): if every element of `ker T` lies in
`range T` (no Jordan block of size `1` at `T = 0`), the height of any data satisfying
`IwasawaInputs` vanishes identically, because the Bockstein map `ker T → coker T` is zero. -/
theorem height_eq_zero_of_ker_le_range {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
    [FiniteDimensional ℚ_[p] V] {T : Module.End ℚ_[p] V} {charSeries : PowerSeries ℤ_[p]}
    {Sel : Type*} [AddCommGroup Sel] [Module ℚ_[p] Sel]
    {kummer : ℚ_[p] ⊗[ℤ] W.toAffine.Point →ₗ[ℚ_[p]] Sel}
    {height : LinearMap.BilinForm ℚ_[p] (ℚ_[p] ⊗[ℤ] W.toAffine.Point)}
    (hI : PadicRoute.IwasawaInputs W p T charSeries kummer height)
    (hker : LinearMap.ker T ≤ LinearMap.range T) : height = 0 := by
  obtain ⟨ctrl, ιS, hSel, hb, hc⟩ := hI.bockstein
  refine LinearMap.ext₂ fun a b => ?_
  have h0 : (Submodule.Quotient.mk (ιS (kummer a) : V) : V ⧸ LinearMap.range T) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (hker (ιS (kummer a)).2)
  rw [← hc, ← hb, h0]
  simp

/-- The nilpotent endomorphism of Jordan type `(2,2)` on `ℚ_p^4`: `e₁ ↦ e₀ ↦ 0`, `e₃ ↦ e₂ ↦ 0`. -/
noncomputable def jordan22 : Module.End ℚ_[p] (Fin 4 → ℚ_[p]) :=
  LinearMap.pi ![coordW p (1 : Fin 4), 0, coordW p (3 : Fin 4), 0]

theorem jordan22_apply (v : Fin 4 → ℚ_[p]) : jordan22 p v = ![v 1, 0, v 3, 0] := by
  funext i
  fin_cases i <;> simp [jordan22, coordW]

theorem jordan22_isNilpotent : IsNilpotent (jordan22 p) := by
  refine ⟨2, LinearMap.ext fun v => ?_⟩
  rw [pow_two]
  show jordan22 p (jordan22 p v) = 0
  rw [jordan22_apply, jordan22_apply]
  funext i
  fin_cases i <;> simp

theorem charpoly_jordan22 : (jordan22 p).charpoly = Polynomial.X ^ 4 := by
  rw [(jordan22_isNilpotent p).charpoly_eq_X_pow_finrank, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin]

/-- `ℚ_p^2 → ker T`, `(x₀, x₁) ↦ (x₀, 0, x₁, 0)`. -/
noncomputable def iota22 : (Fin 2 → ℚ_[p]) →ₗ[ℚ_[p]] (Fin 4 → ℚ_[p]) :=
  LinearMap.pi ![coordW p (0 : Fin 2), 0, coordW p (1 : Fin 2), 0]

theorem iota22_apply (x : Fin 2 → ℚ_[p]) : iota22 p x = ![x 0, 0, x 1, 0] := by
  funext i
  fin_cases i <;> simp [iota22, coordW]

/-- `ℚ_p^4 → ℚ_p^2`, `v ↦ (v₁, v₃)`, whose kernel is both `ker T` and `range T`. -/
noncomputable def pi22 : (Fin 4 → ℚ_[p]) →ₗ[ℚ_[p]] (Fin 2 → ℚ_[p]) :=
  LinearMap.pi ![coordW p (1 : Fin 4), coordW p (3 : Fin 4)]

theorem pi22_apply (v : Fin 4 → ℚ_[p]) : pi22 p v = ![v 1, v 3] := by
  funext i
  fin_cases i <;> simp [pi22, coordW]

theorem jordan22_iota22 (x : Fin 2 → ℚ_[p]) : jordan22 p (iota22 p x) = 0 := by
  rw [jordan22_apply, iota22_apply]
  funext i
  fin_cases i <;> simp

/-- `ker T ≅ ℚ_p^2` for type `(2,2)`. -/
noncomputable def iotaEquiv22 : (Fin 2 → ℚ_[p]) ≃ₗ[ℚ_[p]] LinearMap.ker (jordan22 p) :=
  LinearEquiv.ofBijective
    ((iota22 p).codRestrict (LinearMap.ker (jordan22 p))
      fun x => LinearMap.mem_ker.2 (jordan22_iota22 p x))
    ⟨fun x y h => by
      have h' : iota22 p x = iota22 p y := congrArg Subtype.val h
      rw [iota22_apply, iota22_apply] at h'
      funext i
      fin_cases i
      · simpa using congrFun h' 0
      · simpa using congrFun h' 2,
     fun ⟨v, hv⟩ => by
      have hv' := LinearMap.mem_ker.1 hv
      rw [jordan22_apply] at hv'
      have h1 : v 1 = 0 := by simpa using congrFun hv' 0
      have h3 : v 3 = 0 := by simpa using congrFun hv' 2
      refine ⟨![v 0, v 2], Subtype.ext ?_⟩
      show iota22 p ![v 0, v 2] = v
      rw [iota22_apply]
      funext i
      fin_cases i <;> simp [h1, h3]⟩

theorem range_jordan22_eq_ker_pi22 :
    LinearMap.range (jordan22 p) = LinearMap.ker (pi22 p) := by
  ext v
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨w, rfl⟩
    rw [pi22_apply, jordan22_apply]
    funext i
    fin_cases i <;> simp
  · intro hv
    rw [pi22_apply] at hv
    have h1 : v 1 = 0 := by simpa using congrFun hv 0
    have h3 : v 3 = 0 := by simpa using congrFun hv 1
    refine ⟨![0, v 0, 0, v 2], ?_⟩
    rw [jordan22_apply]
    funext i
    fin_cases i <;> simp [h1, h3]

/-- **Type `(2,2)` has `ker T ≤ range T`** (`ρ = 0`): every vector killed by `T` is in its image. -/
theorem ker_jordan22_le_range : LinearMap.ker (jordan22 p) ≤ LinearMap.range (jordan22 p) := by
  intro v hv
  have hv' := LinearMap.mem_ker.1 hv
  rw [jordan22_apply] at hv'
  rw [range_jordan22_eq_ker_pi22, LinearMap.mem_ker, pi22_apply]
  have h1 : v 1 = 0 := by simpa using congrFun hv' 0
  have h3 : v 3 = 0 := by simpa using congrFun hv' 2
  funext i
  fin_cases i <;> simp [h1, h3]

theorem pi22_surjective : Function.Surjective (pi22 p) := fun y =>
  ⟨![0, y 0, 0, y 1], by
    rw [pi22_apply]
    funext i
    fin_cases i <;> simp⟩

/-- The control isomorphism `coker T ≅ (ℚ_p^2)^*` for type `(2,2)`: `v ↦ ⟨(v₁, v₃), ·⟩`. -/
noncomputable def ctrl22 :
    ((Fin 4 → ℚ_[p]) ⧸ LinearMap.range (jordan22 p)) ≃ₗ[ℚ_[p]]
      Module.Dual ℚ_[p] (Fin 2 → ℚ_[p]) :=
  (Submodule.quotEquivOfEq _ _ (range_jordan22_eq_ker_pi22 p)).trans
    (((pi22 p).quotKerEquivOfSurjective (pi22_surjective p)).trans
      ((dot ℚ_[p] (Fin 2)).toDual (dot_nondegenerate _ _)))

/-- `IwasawaInputs` holds for type `(2,2)` with height `0` (`charSeries = T^4`, `Sel = ℚ_p^2`,
Bockstein form `0`). -/
theorem iwasawaInputs_world22 [W.IsElliptic] (hp : p ≠ 2) (h2 : BSDTrackA.mwRank W = 2) :
    PadicRoute.IwasawaInputs W p (jordan22 p) (PowerSeries.X ^ 4 : PowerSeries ℤ_[p])
      (kummer2 p W h2) 0 where
  p_ne_two := hp
  char_ne_zero := pow_ne_zero _ PowerSeries.X_ne_zero
  charpoly_eq := fun c u g _ hg h => by
    rw [eq_X_pow_of_factorization _ c u g hg h, Polynomial.map_pow, Polynomial.map_X,
      charpoly_jordan22]
  kummer_injective := fun x y h => (basis2 p W h2).equivFun.injective h
  bockstein := ⟨ctrl22 p, iotaEquiv22 p, 0, fun x y => by
      have h0 : (Submodule.Quotient.mk (iotaEquiv22 p x : Fin 4 → ℚ_[p]) :
          (Fin 4 → ℚ_[p]) ⧸ LinearMap.range (jordan22 p)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 (ker_jordan22_le_range p (iotaEquiv22 p x).2)
      rw [h0]
      simp, fun _ _ => rfl⟩
  height_symm := fun _ _ => rfl

/-- **The absence of Jordan type `(2,2)` under a nonzero height** (A-56 §0.3, uniform in the
prime): no data with `T` of type `(2,2)` satisfies `IwasawaInputs` with a nonzero height. At a
good supersingular prime the nontriviality of the (eigen-)height for `R ≥ 1` is known (BPR 1993,
AKS 2609.35626 Cor. 1.3), which removes `(2,2)` from the A2 layer (A-56); at an ordinary prime it
is open. -/
theorem not_iwasawaInputs_jordan22_of_height_ne_zero {charSeries : PowerSeries ℤ_[p]}
    {Sel : Type*} [AddCommGroup Sel] [Module ℚ_[p] Sel]
    {kummer : ℚ_[p] ⊗[ℤ] W.toAffine.Point →ₗ[ℚ_[p]] Sel}
    {height : LinearMap.BilinForm ℚ_[p] (ℚ_[p] ⊗[ℤ] W.toAffine.Point)} (hh : height ≠ 0) :
    ¬ PadicRoute.IwasawaInputs W p (jordan22 p) charSeries kummer height := fun hI =>
  hh (height_eq_zero_of_ker_le_range p W hI (ker_jordan22_le_range p))

/-- **Arrow A2 with Jordan type `(2,2)`** (A-54 ordinary closure; A-56: absent at a supersingular
prime). If `L(W,s)` had an entire continuation of order `4` for a curve of rank `2`, the world
with `T` of type `(2,2)`, `charSeries = L_p = T^4`, `Sel = ℚ_p^2 ≅ ℚ_p ⊗ W(ℚ)` and height `0`
would satisfy `IwasawaInputs`, `[AS-12]`, `W2-ord`, `[AS-19]`–`[AS-21]`, `[AS-29]`, `[AS-30]` and
`[AS-14]`, while `[AS-28]`, `[AS-13]` and `BSDRank W` fail. Its height is `0`, so a proof that
`R ≥ 1 ⇒` the height is nonzero at `p` would exclude it
(`not_iwasawaInputs_jordan22_of_height_ne_zero`), but not the type-`(3,1)` world `arrowA2_world`. Abstract data, not a real curve. -/
theorem arrowA2_world22 [W.IsElliptic] (hp : p ≠ 2) (h2 : BSDTrackA.mwRank W = 2) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    (h4 : analyticOrderAt f 1 = 4) :
    PadicRoute.IwasawaInputs W p (jordan22 p) (PowerSeries.X ^ 4 : PowerSeries ℤ_[p])
        (kummer2 p W h2) 0 ∧
      Conj.IMC (PowerSeries.X ^ 4 : PowerSeries ℤ_[p]) (PowerSeries.X ^ 4) ∧
      Conj.W2Ord W (PowerSeries.X ^ 4 : PowerSeries ℤ_[p]) ∧
      Conj.W2OrdInterp W (PowerSeries.X ^ 4 : PowerSeries ℤ_[p]) ∧
      Conj.W2OrdHeegner W (PowerSeries.X ^ 4 : PowerSeries ℤ_[p]) ∧
      Conj.W2OrdParity W (PowerSeries.X ^ 4 : PowerSeries ℤ_[p]) ∧
      Conj.PConverseSelmer p W (Fin 2 → ℚ_[p]) ∧ Conj.SelmerParity p W (Fin 2 → ℚ_[p]) ∧
      Conj.ShaPrimaryFinite W (kummer2 p W h2) ∧
      ¬ Conj.SelmerNoJordan (jordan22 p) ∧
      ¬ Conj.Schneider W (0 : LinearMap.BilinForm ℚ_[p] (ℚ_[p] ⊗[ℤ] W.toAffine.Point)) ∧
      ¬ BSDTrackA.BSDRank W := by
  obtain ⟨-, a2, a3, a4, a5, a6, a7, a8, a9, -, -, -, -, a14⟩ :=
    arrowA2_world p W hp h2 hf hL h4
  refine ⟨iwasawaInputs_world22 p W hp h2, a2, a3, a4, a5, a6, a7, a8, a9, fun hJ => ?_,
    fun hS => ?_, a14⟩
  · have hv : jordan22 p (jordan22 p ![0, 1, 0, 0]) = 0 := by
      rw [jordan22_apply, jordan22_apply]
      funext i
      fin_cases i <;> simp
    have h0 := congrFun (hJ _ hv) 0
    rw [jordan22_apply] at h0
    simp at h0
  · obtain ⟨hl, -⟩ := hS
    exact (basis2 p W h2).ne_zero 0 (hl _ fun y => by simp)

/-- **The surviving A2 world at a supersingular prime** (A-56 §0.3,
`(R, m, g, a, ρ, j, η, n) = (2, 4, 2, 4, 1, 1, 1, 1)`): it is the type-`(3,1)` world
`arrowA2_world`. Here `g = dim Sel = 2`, `a = ord_T charSeries = 4`, `ρ ≥ 1` (`ker T ⊄ range T`),
`j ≥ 1` (`[AS-28]` fails), so `ρ = j = 1` as `ρ + j = g`; the height is nonzero and degenerate on
the `2`-dimensional `ℚ_p ⊗ W(ℚ)`, so `η = 1` (and `n = η` by A-56 `SN3`). Together with
`arrowA2_world` (all the hypotheses of the arrow, `[AS-28]` and `BSDRank W` false) this is the
relative non-implication `W2-ord ∧ O1 ∧` (height `≠ 0`) `⊬ Sch^Sel` at `ord_∞ = 4`: the known
nontriviality at a supersingular prime does not close A2_s (A-56 §0.4: `AS-32_s(2)` does).
Abstract data, conditional on a continuation of order `4` for a curve of rank `2`. -/
theorem arrowA2s_world [W.IsElliptic] (h2 : BSDTrackA.mwRank W = 2) :
    finrank ℚ_[p] (Fin 2 → ℚ_[p]) = 2 ∧
      (PowerSeries.X ^ 4 : PowerSeries ℤ_[p]).order = 4 ∧
      ¬ (LinearMap.ker (jordan31 p) ≤ LinearMap.range (jordan31 p)) ∧
      ¬ Conj.SelmerNoJordan (jordan31 p) ∧
      height31 p W h2 ≠ 0 ∧ ¬ Conj.Schneider W (height31 p W h2) := by
  refine ⟨finrank_fin2 p, by rw [PowerSeries.order_X_pow, Nat.cast_ofNat], fun h => ?_,
    fun hJ => ?_, fun h => ?_, fun hS => ?_⟩
  · have hk : (![0, 0, 0, 1] : Fin 4 → ℚ_[p]) ∈ LinearMap.ker (jordan31 p) := by
      rw [LinearMap.mem_ker, jordan31_apply]
      funext i
      fin_cases i <;> simp
    have hr := h hk
    rw [range_jordan31_eq_ker_pi31, LinearMap.mem_ker, pi31_apply] at hr
    have h1 := congrFun hr 1
    simp at h1
  · have hv : jordan31 p (jordan31 p ![0, 1, 0, 0]) = 0 := by
      rw [jordan31_apply, jordan31_apply]
      funext i
      fin_cases i <;> simp
    have h0 := congrFun (hJ _ hv) 0
    rw [jordan31_apply] at h0
    simp at h0
  · have h1 := LinearMap.congr_fun₂ h (basis2 p W h2 1) (basis2 p W h2 1)
    rw [height31_apply, kummer2_basis] at h1
    simp at h1
  · obtain ⟨hl, -⟩ := hS
    exact (basis2 p W h2).ne_zero 0 (hl _ fun y => by
      rw [height31_apply, kummer2_basis]
      simp)

/-! #### L-24 (F-40, A-54 arrow A2 at `ord_∞ = 3`): the world `(1, 3, 1, 3)` without `[AS-29]`

`RemainingForm.selmerNoJordan_of_w2Ord_of_order_le_three` proves arrow A2 for `ord_∞ ≤ 3` from
Kato, `[AS-29]` (Selmer-form `p`-converse), `[AS-30]` (`p`-parity) and `W2-ord`. F-40
(`bsd-research/review/F-40-audit.md` §1) found in the integer closure that without `[AS-29]`
(`C04`) the arrow already fails at `ord_∞ = 3`, with the minimal world `(R, m, g, a, j) =
(1, 3, 1, 3, 1)`: rank `1`, `r_p = 1`, `ord_T charSeries = ord_T L_p = 3`, one Jordan block of
length `3` at `T = 0`. Here it is in Lean: `V = ℚ_p^3`, `T` of Jordan type `(3)`, `Sel = ℚ_p`,
height `0` (`ker T ≤ range T`). At `ord_∞ = 2` no such world exists without `[AS-29]` (`r_p = 0`
gives `ker T = 0`, `r_p = 1` violates `[AS-30]`, and `r_p = 2` already fills
`mult_0 charpoly T = ord char ≤ ord L_p = 2`), so for this conclusion `[AS-29]` is needed exactly at
`ord_∞ = 3` (its use at `ord_∞ = 2` in the proof, F-41 M3, gives `m ≤ r_p`, which the conclusion
does not need there). -/

/-- The nilpotent endomorphism of Jordan type `(3)` on `ℚ_p^3`: `e₂ ↦ e₁ ↦ e₀ ↦ 0`. -/
noncomputable def jordan3 : Module.End ℚ_[p] (Fin 3 → ℚ_[p]) :=
  LinearMap.pi ![coordW p (1 : Fin 3), coordW p (2 : Fin 3), 0]

theorem jordan3_apply (v : Fin 3 → ℚ_[p]) : jordan3 p v = ![v 1, v 2, 0] := by
  funext i
  fin_cases i <;> simp [jordan3, coordW]

theorem jordan3_isNilpotent : IsNilpotent (jordan3 p) := by
  refine ⟨3, LinearMap.ext fun v => ?_⟩
  rw [pow_three]
  show jordan3 p (jordan3 p (jordan3 p v)) = 0
  rw [jordan3_apply, jordan3_apply, jordan3_apply]
  funext i
  fin_cases i <;> simp

theorem charpoly_jordan3 : (jordan3 p).charpoly = Polynomial.X ^ 3 := by
  rw [(jordan3_isNilpotent p).charpoly_eq_X_pow_finrank, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin]

/-- `ℚ_p → ker T`, `x ↦ (x₀, 0, 0)`. -/
noncomputable def iota3 : (Fin 1 → ℚ_[p]) →ₗ[ℚ_[p]] (Fin 3 → ℚ_[p]) :=
  LinearMap.pi ![coordW p (0 : Fin 1), 0, 0]

theorem iota3_apply (x : Fin 1 → ℚ_[p]) : iota3 p x = ![x 0, 0, 0] := by
  funext i
  fin_cases i <;> simp [iota3, coordW]

/-- `ℚ_p^3 → ℚ_p`, `v ↦ v₂`, whose kernel is `range T`. -/
noncomputable def pi3 : (Fin 3 → ℚ_[p]) →ₗ[ℚ_[p]] (Fin 1 → ℚ_[p]) :=
  LinearMap.pi ![coordW p (2 : Fin 3)]

theorem pi3_apply (v : Fin 3 → ℚ_[p]) : pi3 p v = ![v 2] := by
  funext i
  fin_cases i <;> simp [pi3, coordW]

theorem jordan3_iota3 (x : Fin 1 → ℚ_[p]) : jordan3 p (iota3 p x) = 0 := by
  rw [jordan3_apply, iota3_apply]
  funext i
  fin_cases i <;> simp

/-- `ker T ≅ ℚ_p` for type `(3)` (the Selmer space of the world). -/
noncomputable def iotaEquiv3 : (Fin 1 → ℚ_[p]) ≃ₗ[ℚ_[p]] LinearMap.ker (jordan3 p) :=
  LinearEquiv.ofBijective
    ((iota3 p).codRestrict (LinearMap.ker (jordan3 p))
      fun x => LinearMap.mem_ker.2 (jordan3_iota3 p x))
    ⟨fun x y h => by
      have h' : iota3 p x = iota3 p y := congrArg Subtype.val h
      rw [iota3_apply, iota3_apply] at h'
      funext i
      fin_cases i
      simpa using congrFun h' 0,
     fun ⟨v, hv⟩ => by
      have hv' := LinearMap.mem_ker.1 hv
      rw [jordan3_apply] at hv'
      have h1 : v 1 = 0 := by simpa using congrFun hv' 0
      have h2 : v 2 = 0 := by simpa using congrFun hv' 1
      refine ⟨![v 0], Subtype.ext ?_⟩
      show iota3 p ![v 0] = v
      rw [iota3_apply]
      funext i
      fin_cases i <;> simp [h1, h2]⟩

theorem range_jordan3_eq_ker_pi3 :
    LinearMap.range (jordan3 p) = LinearMap.ker (pi3 p) := by
  ext v
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨w, rfl⟩
    rw [pi3_apply, jordan3_apply]
    funext i
    fin_cases i <;> simp
  · intro hv
    rw [pi3_apply] at hv
    have h2 : v 2 = 0 := by simpa using congrFun hv 0
    refine ⟨![0, v 0, v 1], ?_⟩
    rw [jordan3_apply]
    funext i
    fin_cases i <;> simp [h2]

/-- **Type `(3)` has `ker T ≤ range T`**, so the height of the world vanishes. -/
theorem ker_jordan3_le_range : LinearMap.ker (jordan3 p) ≤ LinearMap.range (jordan3 p) := by
  intro v hv
  have hv' := LinearMap.mem_ker.1 hv
  rw [jordan3_apply] at hv'
  rw [range_jordan3_eq_ker_pi3, LinearMap.mem_ker, pi3_apply]
  have h2 : v 2 = 0 := by simpa using congrFun hv' 1
  funext i
  fin_cases i <;> simp [h2]

theorem pi3_surjective : Function.Surjective (pi3 p) := fun y =>
  ⟨![0, 0, y 0], by
    rw [pi3_apply]
    funext i
    fin_cases i <;> simp⟩

/-- The control isomorphism `coker T ≅ ℚ_p^*` for type `(3)`: `v ↦ ⟨v₂, ·⟩`. -/
noncomputable def ctrl3 :
    ((Fin 3 → ℚ_[p]) ⧸ LinearMap.range (jordan3 p)) ≃ₗ[ℚ_[p]]
      Module.Dual ℚ_[p] (Fin 1 → ℚ_[p]) :=
  (Submodule.quotEquivOfEq _ _ (range_jordan3_eq_ker_pi3 p)).trans
    (((pi3 p).quotKerEquivOfSurjective (pi3_surjective p)).trans
      ((dot ℚ_[p] (Fin 1)).toDual (dot_nondegenerate _ _)))

/-- A basis of `ℚ_p ⊗ W(ℚ)` indexed by `Fin 1`, for a curve of rank `1`. -/
noncomputable def basis1 [W.IsElliptic] (h1 : BSDTrackA.mwRank W = 1) :
    Basis (Fin 1) ℚ_[p] (ℚ_[p] ⊗[ℤ] W.toAffine.Point) :=
  Module.finBasisOfFinrankEq ℚ_[p] _ (by rw [PadicRoute.finrank_tensor_point W ℚ_[p], h1])

/-- The Kummer map of the world: the coordinate in `basis1` (an isomorphism, so `Ш[p^∞]` is
finite in this world). -/
noncomputable def kummer1 [W.IsElliptic] (h1 : BSDTrackA.mwRank W = 1) :
    ℚ_[p] ⊗[ℤ] W.toAffine.Point →ₗ[ℚ_[p]] (Fin 1 → ℚ_[p]) :=
  (basis1 p W h1).equivFun.toLinearMap

theorem finrank_fin1 : finrank ℚ_[p] (Fin 1 → ℚ_[p]) = 1 := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- `IwasawaInputs` holds for type `(3)` with height `0` (`charSeries = T^3`, `Sel = ℚ_p`,
Bockstein form `0`). -/
theorem iwasawaInputs_world3 [W.IsElliptic] (hp : p ≠ 2) (h1 : BSDTrackA.mwRank W = 1) :
    PadicRoute.IwasawaInputs W p (jordan3 p) (PowerSeries.X ^ 3 : PowerSeries ℤ_[p])
      (kummer1 p W h1) 0 where
  p_ne_two := hp
  char_ne_zero := pow_ne_zero _ PowerSeries.X_ne_zero
  charpoly_eq := fun c u g _ hg h => by
    rw [eq_X_pow_of_factorization _ c u g hg h, Polynomial.map_pow, Polynomial.map_X,
      charpoly_jordan3]
  kummer_injective := fun x y h => (basis1 p W h1).equivFun.injective h
  bockstein := ⟨ctrl3 p, iotaEquiv3 p, 0, fun x y => by
      have h0 : (Submodule.Quotient.mk (iotaEquiv3 p x : Fin 3 → ℚ_[p]) :
          (Fin 3 → ℚ_[p]) ⧸ LinearMap.range (jordan3 p)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 (ker_jordan3_le_range p (iotaEquiv3 p x).2)
      rw [h0]
      simp, fun _ _ => rfl⟩
  height_symm := fun _ _ => rfl

/-- **`[AS-29]` is needed at `ord_∞ = 3` in arrow A2** (F-40, minimal world `(1, 3, 1, 3)`). If
`L(W,s)` had an entire continuation of order `3` for a curve of rank `1`, the world with `T` of
Jordan type `(3)` on `ℚ_p^3`, `charSeries = L_p = T^3`, `Sel = ℚ_p ≅ ℚ_p ⊗ W(ℚ)` and height `0`
would satisfy `IwasawaInputs`, `[AS-12]` (so Kato `[AS-11]`), `W2-ord`, `[AS-19]`–`[AS-21]`,
`[AS-30]` and `[AS-14]`, while `[AS-29]`, `[AS-28]`, `[AS-13]`, the Selmer form `[AS-46]` and
`BSDRank W` fail. So every hypothesis of
`RemainingForm.selmerNoJordan_of_w2Ord_of_order_le_three` except `[AS-29]` holds with `m = 3`, and
its conclusion `[AS-28]` fails. Abstract data, not a real curve; a relative non-implication,
conditional on a continuation of order `3` for a curve of rank `1` (which BSD predicts does not
occur, F-40 M6). -/
theorem pconverse_needed_world [W.IsElliptic] (hp : p ≠ 2) (h1 : BSDTrackA.mwRank W = 1)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    (h3 : analyticOrderAt f 1 = 3) :
    PadicRoute.IwasawaInputs W p (jordan3 p) (PowerSeries.X ^ 3 : PowerSeries ℤ_[p])
        (kummer1 p W h1) 0 ∧
      Conj.IMC (PowerSeries.X ^ 3 : PowerSeries ℤ_[p]) (PowerSeries.X ^ 3) ∧
      Conj.W2Ord W (PowerSeries.X ^ 3 : PowerSeries ℤ_[p]) ∧
      Conj.W2OrdInterp W (PowerSeries.X ^ 3 : PowerSeries ℤ_[p]) ∧
      Conj.W2OrdHeegner W (PowerSeries.X ^ 3 : PowerSeries ℤ_[p]) ∧
      Conj.W2OrdParity W (PowerSeries.X ^ 3 : PowerSeries ℤ_[p]) ∧
      Conj.SelmerParity p W (Fin 1 → ℚ_[p]) ∧ Conj.ShaPrimaryFinite W (kummer1 p W h1) ∧
      ¬ Conj.PConverseSelmer p W (Fin 1 → ℚ_[p]) ∧ ¬ Conj.SelmerNoJordan (jordan3 p) ∧
      ¬ Conj.Schneider W (0 : LinearMap.BilinForm ℚ_[p] (ℚ_[p] ⊗[ℤ] W.toAffine.Point)) ∧
      ¬ Conj.SelmerRankBSD p W (Fin 1 → ℚ_[p]) ∧ ¬ BSDTrackA.BSDRank W := by
  have hall : ∀ g : ℂ → ℂ, Differentiable ℂ g → (∀ s : ℂ, 3 / 2 < s.re → g s = W.LSeries s) →
      analyticOrderAt g 1 = 3 := fun g hg hgL => by
    rw [order_eq_of_continuation hf hL hg hgL, h3]
  have hLp : (PowerSeries.X ^ 3 : PowerSeries ℤ_[p]).order = 3 := by
    rw [PowerSeries.order_X_pow, Nat.cast_ofNat]
  have hdiv : PowerSeries.C ((p : ℤ_[p]) ^ 0) * (PowerSeries.X ^ 3 : PowerSeries ℤ_[p]) =
      PowerSeries.X ^ 3 * 1 := by
    rw [pow_zero, map_one, one_mul, mul_one]
  refine ⟨iwasawaInputs_world3 p W hp h1, ⟨⟨0, 1, hdiv⟩, ⟨0, 1, hdiv⟩⟩,
    ⟨f, hf, hL, h3.trans hLp.symm⟩, fun g hg hgL => by rw [hall g hg hgL, hLp],
    fun _ _ _ _ => by
      rw [hLp]
      exact_mod_cast (show (2 : ℕ) ≤ 3 by norm_num),
    fun g hg hgL m n hm hn => by
      rw [hall g hg hgL] at hm
      rw [hLp] at hn
      have hm' : m = 3 := by exact_mod_cast hm.symm
      have hn' : n = 3 := by exact_mod_cast hn.symm
      omega,
    fun g hg hgL m hm => by
      rw [hall g hg hgL] at hm
      have hm' : m = 3 := by exact_mod_cast hm.symm
      rw [finrank_fin1]
      omega,
    (basis1 p W h1).equivFun.surjective, fun hC => ?_, fun hJ => ?_, fun hS => ?_,
    fun ⟨g, hg, hgL, hgm⟩ => ?_, fun ⟨g, hg, hgL, hgm⟩ => ?_⟩
  · have h := hC (finrank_fin1 p).le f hf hL
    rw [h3, finrank_fin1] at h
    have : (3 : ℕ) = 1 := by exact_mod_cast h
    omega
  · have hv : jordan3 p (jordan3 p ![0, 1, 0]) = 0 := by
      rw [jordan3_apply, jordan3_apply]
      funext i
      fin_cases i <;> simp
    have h0 := congrFun (hJ _ hv) 0
    rw [jordan3_apply] at h0
    simp at h0
  · obtain ⟨hl, -⟩ := hS
    exact (basis1 p W h1).ne_zero 0 (hl _ fun y => by simp)
  · rw [hall g hg hgL, finrank_fin1] at hgm
    have : (3 : ℕ) = 1 := by exact_mod_cast hgm
    omega
  · rw [hall g hg hgL, h1] at hgm
    have : (3 : ℕ) = 1 := by exact_mod_cast hgm
    omega

/-! #### L-24 (F-42 (e), n8; A-56): the uniform world at an auxiliary prime

A-56 added the layer of a second (supersingular) prime `s` to the A-54 closure and found it
conservative over `(R, m) = (rank, ord_∞)`. F-42 §4 (e) replaced A-56's `z3` check by a uniform
extension: for `m ≤ 1` put every `s`-variable equal to `m`; for `m ≥ 2` put `g = max(R, 2)`,
raised by `1` if its parity differs from `m`, with `a = o = ρ = g`, `j = 0`, `η = n = R`. F-42 n8
notes that this shows that the `s`-layer does not constrain `(R, m)`, but the mixed arrows were
computed directly.

Lean has only the ordinary Bockstein structure (the `α`-component at a supersingular prime is not
formalised, L-23), so this section uses the formula for the ordinary-type data at **any** odd prime
`s` where `W2-ord` is *not* assumed: the world of excess `k = g - R` (`T = 0`, `Sel = ℚ_s^g`,
`charSeries = L_s = T^g`, Bockstein = dot product). `layer_world` shows that it satisfies every
known statement of the zone that does not involve `ord_∞ = ord_s` itself: `IwasawaInputs`,
`[AS-11]`/`[AS-12]`/`[AS-27]`, `[AS-19]`–`[AS-21]`, `[AS-29]`, `[AS-30]`, together with `[AS-13]`
and `[AS-28]` (`j = 0`, `η = R`). The only constraint on `(R, m)` is `m ≤ 1 ⇒ R ≤ m`, which is
the known rank `≤ 1` theory (Gross–Zagier–Kolyvagin) in the base closure. Consequently each world
of this file at a prime `p` (e.g. `arrowA2_world`, `pconverse_needed_world`) is compatible with
the known statements at every other odd prime `s`: adding a prime without its `W2-ord` does not
remove any of these relative non-implications (A-56 §0.2, A-57). -/

/-- `max R 2`. -/
def layerBase (R : ℕ) : ℕ := if R ≤ 2 then 2 else R

/-- F-42 (e): the Selmer corank of the uniform world at an auxiliary prime, for rank `R` and
analytic order `m`: `m` if `m ≤ 1`, else `max R 2` adjusted to the parity of `m`. -/
def layerRank (R m : ℕ) : ℕ :=
  if m ≤ 1 then m else if layerBase R % 2 = m % 2 then layerBase R else layerBase R + 1

/-- The properties of `layerRank` used by `layer_world`. -/
theorem layerRank_spec (R m : ℕ) (hRm : m ≤ 1 → R ≤ m) :
    R ≤ layerRank R m ∧ layerRank R m % 2 = m % 2 ∧ (m ≤ 1 → layerRank R m = m) ∧
      (2 ≤ m → 2 ≤ layerRank R m) := by
  rcases Nat.lt_or_ge 1 m with h1 | h1
  · have hn : ¬ m ≤ 1 := by omega
    have hb : R ≤ layerBase R ∧ 2 ≤ layerBase R := by
      unfold layerBase
      split_ifs <;> omega
    obtain ⟨hb1, hb2⟩ := hb
    unfold layerRank
    rw [if_neg hn]
    refine ⟨?_, ?_, fun h => absurd h hn, fun _ => ?_⟩ <;> split_ifs <;> omega
  · have hR := hRm h1
    unfold layerRank
    rw [if_pos h1]
    exact ⟨hR, rfl, fun _ => rfl, fun h => absurd h (by omega)⟩

/-- **The uniform world at an auxiliary prime** (F-42 (e) in the ordinary-type structure). If
`L(W,s)` has an entire continuation of order `m` and `n = R + k` has the parity of `m`, equals
`m` when `m ≤ 1` and is `≥ 2` when `m ≥ 2` (`layerRank_spec`: `n = layerRank R m` qualifies), then
the world of excess `k` at the odd prime `p` satisfies `IwasawaInputs`, `[AS-12]`, `[AS-13]`,
`[AS-28]`, `[AS-19]`–`[AS-21]`, `[AS-29]` and `[AS-30]` (but not, in general, `W2-ord`, since
`ord_p L_p = n`). Unconditional apart from the continuation. -/
theorem layer_world [W.IsElliptic] (hp : p ≠ 2) (k : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) {m : ℕ} (hm : analyticOrderAt f 1 = m)
    (hpar : (BSDTrackA.mwRank W + k) % 2 = m % 2)
    (hlow : m ≤ 1 → BSDTrackA.mwRank W + k = m)
    (hhigh : 2 ≤ m → 2 ≤ BSDTrackA.mwRank W + k) :
    PadicRoute.IwasawaInputs W p (0 : Module.End ℚ_[p] (SelW p W k)) (charW p W k)
        (kummerW p W k) (heightW p W k) ∧
      Conj.IMC (charW p W k) (charW p W k) ∧ Conj.Schneider W (heightW p W k) ∧
      Conj.SelmerNoJordan (0 : Module.End ℚ_[p] (SelW p W k)) ∧
      Conj.W2OrdInterp W (charW p W k) ∧ Conj.W2OrdHeegner W (charW p W k) ∧
      Conj.W2OrdParity W (charW p W k) ∧ Conj.PConverseSelmer p W (SelW p W k) ∧
      Conj.SelmerParity p W (SelW p W k) := by
  set n := BSDTrackA.mwRank W + k with hn
  have ho : (charW p W k).order = (n : ℕ∞) := order_charW p W k
  have hr : finrank ℚ_[p] (SelW p W k) = n := finrank_selW p W k
  have hall : ∀ g : ℂ → ℂ, Differentiable ℂ g → (∀ s : ℂ, 3 / 2 < s.re → g s = W.LSeries s) →
      analyticOrderAt g 1 = (m : ℕ∞) := fun g hg hgL => by
    rw [order_eq_of_continuation hf hL hg hgL, hm]
  obtain ⟨-, hIMC, -, hSch, hJ⟩ := padic_world p W k
  refine ⟨iwasawaInputs_world p W hp k, hIMC, hSch, hJ, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg hgL
    rw [hall g hg hgL, ho]
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have hn0 : n = 0 := by
        have := hlow (by omega)
        omega
      rw [h0, hn0]
    · have hn0 : n ≠ 0 := by
        by_cases h2 : 2 ≤ m
        · have := hhigh h2
          omega
        · have := hlow (by omega)
          omega
      constructor
      · intro h
        have : m = 0 := by exact_mod_cast h
        omega
      · intro h
        have : n = 0 := by exact_mod_cast h
        exact absurd this hn0
  · intro g hg hgL h2
    rw [hall g hg hgL] at h2
    rw [ho]
    have h2' : 2 ≤ m := by exact_mod_cast h2
    exact_mod_cast hhigh h2'
  · intro g hg hgL m' n' hm' hn'
    rw [hall g hg hgL] at hm'
    rw [ho] at hn'
    have e1 : m' = m := by exact_mod_cast hm'.symm
    have e2 : n' = n := by exact_mod_cast hn'.symm
    omega
  · intro h1 g hg hgL
    rw [hall g hg hgL, hr]
    rw [hr] at h1
    have hm1 : m ≤ 1 := by
      by_contra h2
      have := hhigh (by omega)
      omega
    exact_mod_cast (hlow hm1).symm
  · intro g hg hgL m' hm'
    rw [hall g hg hgL] at hm'
    have e1 : m' = m := by exact_mod_cast hm'.symm
    rw [hr]
    omega

/-- **The uniform world at an auxiliary prime exists for every `(R, m)` of the base closure**
(`m ≤ 1 ⇒ R ≤ m`): with `k = layerRank R m - R` the hypotheses of `layer_world` hold. So the known
statements at an extra odd prime, without its `W2-ord`, never exclude a pair `(R, m)`. -/
theorem exists_layer_world [W.IsElliptic] (hp : p ≠ 2) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) {m : ℕ} (hm : analyticOrderAt f 1 = m)
    (hRm : m ≤ 1 → BSDTrackA.mwRank W ≤ m) :
    ∃ k : ℕ, BSDTrackA.mwRank W + k = layerRank (BSDTrackA.mwRank W) m ∧
      PadicRoute.IwasawaInputs W p (0 : Module.End ℚ_[p] (SelW p W k)) (charW p W k)
        (kummerW p W k) (heightW p W k) ∧
      Conj.IMC (charW p W k) (charW p W k) ∧ Conj.Schneider W (heightW p W k) ∧
      Conj.SelmerNoJordan (0 : Module.End ℚ_[p] (SelW p W k)) ∧
      Conj.W2OrdInterp W (charW p W k) ∧ Conj.W2OrdHeegner W (charW p W k) ∧
      Conj.W2OrdParity W (charW p W k) ∧ Conj.PConverseSelmer p W (SelW p W k) ∧
      Conj.SelmerParity p W (SelW p W k) := by
  obtain ⟨hle, hpar, hlow, hhigh⟩ := layerRank_spec (BSDTrackA.mwRank W) m hRm
  have e : BSDTrackA.mwRank W + (layerRank (BSDTrackA.mwRank W) m - BSDTrackA.mwRank W) =
      layerRank (BSDTrackA.mwRank W) m := by omega
  exact ⟨_, e, layer_world p W hp _ hf hL hm (by rw [e]; exact hpar)
    (fun h => by rw [e]; exact hlow h) (fun h => by rw [e]; exact hhigh h)⟩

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
