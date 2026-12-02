import BsdExp.RemainingForm
import BsdExp.SupersingularRoute
import BsdExp.Witnesses

/-!
# X-24: the remaining form with the elliptic Gras-type statement `E-Gras`

Campaign X-24 (ticket `bsd-research/review/S-52-tickets.md` §3; review
`bsd-research/review/X-24-egras.md`, project files).

L-21 (`BsdExp.RemainingForm.bsdRank_iff_selmerNoJordan_and_sha`) wrote the rank part of BSD beyond
`W2-ord` at a fixed good ordinary `p` as `Sch^Sel_p ∧ O1_p`. A-55 showed that the normalised
`p`-adic regulator modulo `p` is a determinant of Fermat quotients, so that "some good ordinary `p`
has `Reg_p / p^r ∈ ℤ_p^×`" (`E-Gras`, `[AS-47]`) is a finite computation for each curve. This file
puts the `∃ p` statement into the remaining form.

**Data.** The `p`-adic data at each prime `p` of a set `P` (intended: the good ordinary primes
`p ≥ 3` with `E[p]` irreducible) are bundled in `OrdinaryData W p` (Selmer side with its Kummer
map, Iwasawa module `V` with `T = γ - 1`, characteristic series, `L_p`, height, and the known inputs
`PadicRoute.IwasawaInputs`), and a family `D p hp` over `p ∈ P`. As in `BsdExp.PadicRoute`, Lean
checks the deductions, not that the data are the true objects.

**Main results.**
* `schneider_of_regulator_ne_zero`: a nonzero Gram determinant on `rank W(ℚ)` points gives
  Schneider's conjecture `[AS-13]` (no hypotheses; Mordell–Weil is used for finite dimension).
* `existsSchneider_of_ellipticGras`: `[AS-47] ⇒ [AS-48]` (`∃ p` Schneider). Only `Reg_p ≠ 0` is
  used: the unit condition and the `ℤ`-basis play no role in the deduction.
* `bsdRank_of_ellipticGras` (X-24 (i)): `E-Gras` and, at every `p ∈ P`, `[AS-12]`, `W2-ord_p`
  `[AS-15]`, `O1_p` `[AS-14]` give `BSDTrackA.BSDRank W`. It is `bsdRank_of_existsSchneider`, which
  only needs `[AS-48]`.
* `schneider_sha_of_bsdRank`, `existsSchneider_iff_forall`, `bsdRank_iff_existsSchneider`:
  **modulo `W2-ord` at every `p ∈ P`** (and Kato), `BSDRank W` gives Schneider and `O1` at every
  `p ∈ P`; hence, with `O1_p` at every `p`, Schneider at one prime is equivalent to Schneider at
  all primes and to `BSDRank W`. So the freedom to choose `p` buys nothing once `W2-ord` is assumed
  at all primes: the form "`W2-ord(∀p) ∧ O1(∀p) ∧ ∃p Sch_p`" is equivalent to
  "`W2-ord(∀p) ∧ BSDRank`", and strictly contains the fixed-prime form of L-21 (X-24 (3)).
* `bsdRank_of_ellipticGrasSS`, `ellipticGrasSS_of_unique`: the supersingular version `[AS-49]`
  (`∃ s` Leopoldt_G) with the L-13 route; it holds in rank `1` as soon as one `log_W P_1 ≠ 0`.
* Relative non-implications (abstract data, conditional on a continuation of `L(W,s)` of an order
  that BSD predicts does not occur; F-40 M6): `ellipticGras_needed` (the A-54 world A2 at every
  prime: `[AS-12]`, `W2-ord`, `O1` hold everywhere, `E-Gras`, `[AS-48]` and `BSDRank` fail) and
  `sha_needed` (the world A1 at every prime: `[AS-48]`, `[AS-12]`, `W2-ord` hold everywhere,
  `O1_p` and `BSDRank` fail).

Nothing here goes beyond analytic rank `≤ 1`: `[AS-15]` is BSD-hard and `[AS-47]`–`[AS-49]` are
open for rank `≥ 2`.
-/

open Module TensorProduct

namespace BsdExp.EGras

/-! ### Gram determinants and non-degeneracy -/

section Gram

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]

/-- **A nonzero Gram determinant on `dim M` vectors gives a non-degenerate form.** -/
theorem nondegenerate_of_det_ne_zero {n : ℕ} (B : LinearMap.BilinForm K M) (v : Fin n → M)
    (hn : n = finrank K M) (h : (Matrix.of fun i j => B (v i) (v j)).det ≠ 0) :
    B.Nondegenerate := by
  classical
  have hleft : ∀ c : Fin n → K, (∀ j, ∑ i, c i * B (v i) (v j) = 0) → c = 0 := by
    intro c hc
    by_contra hne
    refine h (Matrix.exists_vecMul_eq_zero_iff.1 ⟨c, hne, funext fun j => ?_⟩)
    simpa [Matrix.vecMul, dotProduct] using hc j
  have hright : ∀ c : Fin n → K, (∀ i, ∑ j, c j * B (v i) (v j) = 0) → c = 0 := by
    intro c hc
    by_contra hne
    refine h (Matrix.exists_mulVec_eq_zero_iff.1 ⟨c, hne, funext fun i => ?_⟩)
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hc i
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hg0 := hleft g fun j => by
      have := congrArg (fun x => B x (v j)) hg
      simpa [map_sum, LinearMap.sum_apply, smul_eq_mul] using this
    exact congrFun hg0 i
  have hspan : Submodule.span K (Set.range v) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_fin, hn])
  have hexp : ∀ x : M, ∃ c : Fin n → K, ∑ i, c i • v i = x := fun x =>
    (Submodule.mem_span_range_iff_exists_fun K).1 (by rw [hspan]; exact Submodule.mem_top)
  refine (show LinearMap.SeparatingLeft B ∧ LinearMap.SeparatingRight B from ⟨?_, ?_⟩)
  · intro x hx
    obtain ⟨c, rfl⟩ := hexp x
    have hc := hleft c fun j => by
      simpa [map_sum, LinearMap.sum_apply, smul_eq_mul] using hx (v j)
    simp [hc]
  · intro x hx
    obtain ⟨c, rfl⟩ := hexp x
    have hc := hright c fun i => by
      simpa [map_sum, smul_eq_mul] using hx (v i)
    simp [hc]

end Gram

section Regulator

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℚ}

attribute [local instance] BSDTrackA.moduleFinite_point

/-- **A nonzero regulator gives Schneider's conjecture** `[AS-13]` (no hypotheses): if the Gram
determinant of `height` on `rank W(ℚ)` points is nonzero, `height` is non-degenerate. -/
theorem schneider_of_regulator_ne_zero [W.IsElliptic]
    (height : LinearMap.BilinForm ℚ_[p] (ℚ_[p] ⊗[ℤ] W.toAffine.Point))
    (Q : Fin (BSDTrackA.mwRank W) → W.toAffine.Point) (h : Conj.padicRegulator height Q ≠ 0) :
    Conj.Schneider W height :=
  nondegenerate_of_det_ne_zero height (fun i => (1 : ℚ_[p]) ⊗ₜ[ℤ] Q i)
    (PadicRoute.finrank_tensor_point W ℚ_[p]).symm h

/-- A `p`-adic number of norm `p^{-r}` is nonzero. -/
theorem ne_zero_of_norm_eq {x : ℚ_[p]} {r : ℕ} (h : ‖x‖ = (p : ℝ) ^ (-(r : ℤ))) : x ≠ 0 := by
  rintro rfl
  rw [norm_zero] at h
  exact zpow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) h.symm

end Regulator

/-- **`[AS-47] ⇒ [AS-48]`**: `E-Gras` gives Schneider's conjecture at one prime of `P`. Only
`Reg_p ≠ 0` is used (the unit condition and the `ℤ`-basis are not). -/
theorem existsSchneider_of_ellipticGras {W : WeierstrassCurve ℚ} [W.IsElliptic] {P : Set ℕ}
    {H : ∀ (p : ℕ) [Fact p.Prime], p ∈ P →
      LinearMap.BilinForm ℚ_[p] (ℚ_[p] ⊗[ℤ] W.toAffine.Point)}
    (hG : Conj.EllipticGras W P H) : Conj.ExistsSchneider W P H := by
  obtain ⟨p, hpf, hp, Q, -, hQ⟩ := hG
  exact ⟨p, hpf, hp, schneider_of_regulator_ne_zero _ Q (ne_zero_of_norm_eq hQ)⟩

/-! ### The data at a good ordinary prime -/

/-- **The `p`-adic data of `W` at a good ordinary prime `p`**, with the known inputs: the Selmer
side (`V_p Sel` with its injective Kummer map), the Iwasawa module `V = X_∞ ⊗ ℚ_p` with
`T = γ - 1`, a characteristic series, the `p`-adic `L`-function `L_p`, the cyclotomic height, and
`PadicRoute.IwasawaInputs` (control theorem, Weierstrass preparation, Bockstein = height). -/
structure OrdinaryData (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] where
  /-- `X_∞ ⊗ ℚ_p` (its `T = 0` generalised eigenspace suffices). -/
  V : Type
  [addCommGroup : AddCommGroup V]
  [module : Module ℚ_[p] V]
  [finiteDimensional : FiniteDimensional ℚ_[p] V]
  /-- The action of `γ - 1`. -/
  T : Module.End ℚ_[p] V
  /-- A generator of the characteristic ideal of `X_∞`. -/
  charSeries : PowerSeries ℤ_[p]
  /-- The Mazur–Swinnerton-Dyer `p`-adic `L`-function. -/
  Lp : PowerSeries ℤ_[p]
  /-- The Selmer side. -/
  S : RemainingForm.SelmerSide W p
  /-- The cyclotomic `p`-adic height. -/
  height : LinearMap.BilinForm ℚ_[p] (ℚ_[p] ⊗[ℤ] W.toAffine.Point)
  /-- The known inputs. -/
  inputs : PadicRoute.IwasawaInputs W p T charSeries S.kummer height

attribute [instance] OrdinaryData.addCommGroup OrdinaryData.module OrdinaryData.finiteDimensional

section Ordinary

variable {W : WeierstrassCurve ℚ} {P : Set ℕ}

/-- **X-24 (i), `∃ p` form**: Schneider's conjecture at one prime `p ∈ P` `[AS-48]`, together
with `[AS-12]`, `W2-ord_p` `[AS-15]` and `O1_p` `[AS-14]` at every `p ∈ P`, gives the rank part of
BSD. (Only the prime chosen by `[AS-48]` is used; the uniform hypotheses are the price of not
knowing which prime it is.) -/
theorem bsdRank_of_existsSchneider (D : ∀ (p : ℕ) [Fact p.Prime], p ∈ P → OrdinaryData W p)
    (hSch : Conj.ExistsSchneider W P fun (p : ℕ) [Fact p.Prime] (hp : p ∈ P) => (D p hp).height)
    (hIMC : ∀ (p : ℕ) [Fact p.Prime] (hp : p ∈ P), Conj.IMC (D p hp).charSeries (D p hp).Lp)
    (hW2 : ∀ (p : ℕ) [Fact p.Prime] (hp : p ∈ P), Conj.W2Ord W (D p hp).Lp)
    (hSha : ∀ (p : ℕ) [Fact p.Prime] (hp : p ∈ P), Conj.ShaPrimaryFinite W (D p hp).S.kummer) :
    BSDTrackA.BSDRank W := by
  obtain ⟨p, hpf, hp, h⟩ := hSch
  exact PadicRoute.bsdRank_of_padic (D p hp).inputs (hIMC p hp) h (hSha p hp) (hW2 p hp)

/-- **X-24 (i)**: the elliptic Gras-type statement `[AS-47]`, together with `[AS-12]`, `W2-ord_p`
`[AS-15]` and `O1_p` `[AS-14]` at every `p ∈ P`, gives the rank part of BSD for `W`. -/
theorem bsdRank_of_ellipticGras [W.IsElliptic]
    (D : ∀ (p : ℕ) [Fact p.Prime], p ∈ P → OrdinaryData W p)
    (hG : Conj.EllipticGras W P fun (p : ℕ) [Fact p.Prime] (hp : p ∈ P) => (D p hp).height)
    (hIMC : ∀ (p : ℕ) [Fact p.Prime] (hp : p ∈ P), Conj.IMC (D p hp).charSeries (D p hp).Lp)
    (hW2 : ∀ (p : ℕ) [Fact p.Prime] (hp : p ∈ P), Conj.W2Ord W (D p hp).Lp)
    (hSha : ∀ (p : ℕ) [Fact p.Prime] (hp : p ∈ P), Conj.ShaPrimaryFinite W (D p hp).S.kummer) :
    BSDTrackA.BSDRank W :=
  bsdRank_of_existsSchneider D (existsSchneider_of_ellipticGras hG) hIMC hW2 hSha

/-- **Modulo `W2-ord` at every prime, BSD gives Schneider and `O1` at every prime.** With Kato
`[AS-11]` and `W2-ord_q` at every `q ∈ P`, `BSDRank W` gives `ord L_q = rank ≤ rank` `[AS-16]` at
every `q`, hence `[AS-13]` and `[AS-14]` at `q` (`PadicRoute.sha_schneider_of_padicRankUpper`). -/
theorem schneider_sha_of_bsdRank (D : ∀ (p : ℕ) [Fact p.Prime], p ∈ P → OrdinaryData W p)
    (hK : ∀ (p : ℕ) [Fact p.Prime] (hp : p ∈ P),
      Conj.KatoDivisibility (D p hp).charSeries (D p hp).Lp)
    (hW2 : ∀ (p : ℕ) [Fact p.Prime] (hp : p ∈ P), Conj.W2Ord W (D p hp).Lp)
    (hB : BSDTrackA.BSDRank W) :
    ∀ (q : ℕ) [Fact q.Prime] (hq : q ∈ P),
      Conj.Schneider W (D q hq).height ∧ Conj.ShaPrimaryFinite W (D q hq).S.kummer := by
  intro q hqf hq
  obtain ⟨f, hf, hL, hord⟩ := hW2 q hq
  obtain ⟨g, hg, hgL, hgord⟩ := hB
  obtain rfl := PadicRoute.continuation_unique hf hL hg hgL
  have hU : Conj.PadicRankUpper W (D q hq).Lp := by
    unfold Conj.PadicRankUpper
    rw [← hord, hgord]
  obtain ⟨hS, hSch, -⟩ := PadicRoute.sha_schneider_of_padicRankUpper (D q hq).inputs (hK q hq) hU
  exact ⟨hSch, hS⟩

/-- **Schneider at one prime ⇔ Schneider at every prime**, modulo `[AS-12]`, `W2-ord` and `O1` at
every `p ∈ P` (for `P` containing a prime). A statement across primes, but only modulo the
BSD-hard `W2-ord(∀p)`: both sides are equivalent to `BSDRank W` (`bsdRank_iff_existsSchneider`). -/
theorem existsSchneider_iff_forall (D : ∀ (p : ℕ) [Fact p.Prime], p ∈ P → OrdinaryData W p)
    (hne : ∃ (p : ℕ) (_ : Fact p.Prime), p ∈ P)
    (hIMC : ∀ (p : ℕ) [Fact p.Prime] (hp : p ∈ P), Conj.IMC (D p hp).charSeries (D p hp).Lp)
    (hW2 : ∀ (p : ℕ) [Fact p.Prime] (hp : p ∈ P), Conj.W2Ord W (D p hp).Lp)
    (hSha : ∀ (p : ℕ) [Fact p.Prime] (hp : p ∈ P), Conj.ShaPrimaryFinite W (D p hp).S.kummer) :
    Conj.ExistsSchneider W P (fun (p : ℕ) [Fact p.Prime] (hp : p ∈ P) => (D p hp).height) ↔
      ∀ (q : ℕ) [Fact q.Prime] (hq : q ∈ P), Conj.Schneider W (D q hq).height := by
  constructor
  · intro h q _ hq
    exact (schneider_sha_of_bsdRank D (fun p _ hp => (hIMC p hp).1) hW2
      (bsdRank_of_existsSchneider D h hIMC hW2 hSha) q hq).1
  · intro h
    obtain ⟨p, hpf, hp⟩ := hne
    exact ⟨p, hpf, hp, h p hp⟩

/-- **The remaining form with `∃ p`**: modulo `[AS-12]`, `W2-ord` and `O1` at every `p ∈ P`,
`BSDRank W ⇔ [AS-48]` (Schneider at one prime). Since `BSDRank W` and `W2-ord(∀p)` already give
`O1` at every prime (`schneider_sha_of_bsdRank`), the hypothesis set
`W2-ord(∀p) ∧ O1(∀p) ∧ [AS-48]` is equivalent to `W2-ord(∀p) ∧ BSDRank W`. -/
theorem bsdRank_iff_existsSchneider (D : ∀ (p : ℕ) [Fact p.Prime], p ∈ P → OrdinaryData W p)
    (hne : ∃ (p : ℕ) (_ : Fact p.Prime), p ∈ P)
    (hIMC : ∀ (p : ℕ) [Fact p.Prime] (hp : p ∈ P), Conj.IMC (D p hp).charSeries (D p hp).Lp)
    (hW2 : ∀ (p : ℕ) [Fact p.Prime] (hp : p ∈ P), Conj.W2Ord W (D p hp).Lp)
    (hSha : ∀ (p : ℕ) [Fact p.Prime] (hp : p ∈ P), Conj.ShaPrimaryFinite W (D p hp).S.kummer) :
    BSDTrackA.BSDRank W ↔
      Conj.ExistsSchneider W P (fun (p : ℕ) [Fact p.Prime] (hp : p ∈ P) => (D p hp).height) := by
  refine ⟨fun hB => ?_, fun h => bsdRank_of_existsSchneider D h hIMC hW2 hSha⟩
  obtain ⟨p, hpf, hp⟩ := hne
  exact ⟨p, hpf, hp, (schneider_sha_of_bsdRank D (fun q _ hq => (hIMC q hq).1) hW2 hB p hp).1⟩

end Ordinary

/-! ### The supersingular version `[AS-49]` -/

/-- **The data of `W` at a good supersingular prime `p`** for the route of L-13: logarithms `ℓ` and
the height matrix `X` on a basis of `W(ℚ) ⊗ ℚ` indexed by `ι`, the Selmer side, the orders at
`T = 0` of the `D_p`-valued characteristic series and `p`-adic `L`-function, and the known inputs
`SupersingularRoute.SupersingularInputs`. -/
structure SupersingularData (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] (ι : Type)
    [Fintype ι] [DecidableEq ι] where
  /-- `log_W P_i`. -/
  ℓ : ι → ℚ_[p]
  /-- `h_η(P_i, P_j)`. -/
  X : Matrix ι ι ℚ_[p]
  /-- The Selmer side. -/
  S : RemainingForm.SelmerSide W p
  /-- `ord_{T=0}` of the `D_p`-valued characteristic series. -/
  ordChar : ℕ∞
  /-- `ord_{T=0}` of the `D_p`-valued `p`-adic `L`-function. -/
  ordLp : ℕ∞
  /-- The known inputs. -/
  inputs : SupersingularRoute.SupersingularInputs W p ℓ X S.kummer ordChar

section Supersingular

variable {W : WeierstrassCurve ℚ} {S : Set ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **X-24 (iii)**: `E-Gras_ss` `[AS-49]` (Leopoldt_G at one supersingular prime of `S`), with the
supersingular main conjecture `[AS-34]`, `W2_ss` `[AS-35]` and `O1_p` `[AS-14]` at every `p ∈ S`,
gives the rank part of BSD. -/
theorem bsdRank_of_ellipticGrasSS (D : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → SupersingularData W p ι)
    (hG : Conj.EllipticGrasSS S (fun (p : ℕ) [Fact p.Prime] (hp : p ∈ S) => (D p hp).ℓ)
      (fun (p : ℕ) [Fact p.Prime] (hp : p ∈ S) => (D p hp).X))
    (hMC : ∀ (p : ℕ) [Fact p.Prime] (hp : p ∈ S),
      Conj.MainConjSSOrder (D p hp).ordChar (D p hp).ordLp)
    (hW2 : ∀ (p : ℕ) [Fact p.Prime] (hp : p ∈ S), Conj.W2OrdSS W (D p hp).ordLp)
    (hSha : ∀ (p : ℕ) [Fact p.Prime] (hp : p ∈ S), Conj.ShaPrimaryFinite W (D p hp).S.kummer) :
    BSDTrackA.BSDRank W := by
  obtain ⟨p, hpf, hp, h⟩ := hG
  exact SupersingularRoute.bsdRank_of_supersingular (D p hp).inputs (hMC p hp) (hSha p hp) h
    (hW2 p hp)

end Supersingular

/-- **`E-Gras_ss` in rank one** (X-24 (iii)): for a one-element index type, `[AS-49]` holds as
soon as some `p ∈ S` has `log_W P_1 ≠ 0` (true for a non-torsion point, since the kernel of
`log_W` on `W(ℚ_p)` is torsion). -/
theorem ellipticGrasSS_of_unique {S : Set ℕ} {ι : Type*} [Unique ι]
    {ℓ : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → ι → ℚ_[p]}
    {X : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → Matrix ι ι ℚ_[p]}
    (h : ∃ (p : ℕ) (_ : Fact p.Prime) (hp : p ∈ S), ℓ p hp default ≠ 0) :
    Conj.EllipticGrasSS S ℓ X := by
  obtain ⟨p, hpf, hp, hℓ⟩ := h
  exact ⟨p, hpf, hp, LeopoldtG.leopoldtG_of_unique _ _ hℓ⟩

/-! ### Relative non-implications (abstract data; F-40 M6)

The worlds of `BsdExp.Witnesses` placed at every prime of `P`. Each is conditional on an entire
continuation of `L(W,s)` of an order that BSD predicts does not occur, so these are relative
non-implications, not independence: a uniform proof of the conclusion from the listed hypotheses
would rule out that order, itself an open part of BSD. -/

section Worlds

variable {W : WeierstrassCurve ℚ}

/-- The world of arrow A2 (A-54) at every odd prime of `P`: `V = ℚ_p^4` with `T` of Jordan type
`(3,1)`, `charSeries = L_p = T^4`, `Sel = ℚ_p^2 ≅ ℚ_p ⊗ W(ℚ)`, Bockstein form `x₁ y₁`. -/
noncomputable def worldA2 [W.IsElliptic] (P : Set ℕ) (hP : ∀ p ∈ P, p ≠ 2)
    (h2 : BSDTrackA.mwRank W = 2) : ∀ (p : ℕ) [Fact p.Prime], p ∈ P → OrdinaryData W p :=
  fun p _ hp =>
    { V := Fin 4 → ℚ_[p]
      T := Witnesses.jordan31 p
      charSeries := PowerSeries.X ^ 4
      Lp := PowerSeries.X ^ 4
      S := { Sel := Fin 2 → ℚ_[p]
             kummer := Witnesses.kummer2 p W h2
             kummer_injective :=
               (Witnesses.iwasawaInputs_world31 p W (hP p hp) h2).kummer_injective }
      height := Witnesses.height31 p W h2
      inputs := Witnesses.iwasawaInputs_world31 p W (hP p hp) h2 }

/-- **`E-Gras` cannot be dropped**: if `L(W,s)` had an entire continuation of order `4` for a curve
of rank `2`, the world of arrow A2 at every odd prime of `P` would satisfy `[AS-12]`, `W2-ord_p` and
`O1_p` at every `p ∈ P`, while `[AS-48]`, `[AS-47]` and `BSDRank W` fail. -/
theorem ellipticGras_needed [W.IsElliptic] (P : Set ℕ) (hP : ∀ p ∈ P, p ≠ 2)
    (h2 : BSDTrackA.mwRank W = 2) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) (h4 : analyticOrderAt f 1 = 4) :
    (∀ (p : ℕ) [Fact p.Prime] (hp : p ∈ P),
        Conj.IMC (worldA2 P hP h2 p hp).charSeries (worldA2 P hP h2 p hp).Lp ∧
          Conj.W2Ord W (worldA2 P hP h2 p hp).Lp ∧
          Conj.ShaPrimaryFinite W (worldA2 P hP h2 p hp).S.kummer) ∧
      ¬ Conj.ExistsSchneider W P
        (fun (p : ℕ) [Fact p.Prime] (hp : p ∈ P) => (worldA2 P hP h2 p hp).height) ∧
      ¬ Conj.EllipticGras W P
        (fun (p : ℕ) [Fact p.Prime] (hp : p ∈ P) => (worldA2 P hP h2 p hp).height) ∧
      ¬ BSDTrackA.BSDRank W := by
  have hnS : ¬ Conj.ExistsSchneider W P
      (fun (p : ℕ) [Fact p.Prime] (hp : p ∈ P) => (worldA2 P hP h2 p hp).height) := by
    rintro ⟨p, hpf, hp, h⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, a12, -⟩ :=
      Witnesses.arrowA2_world p W (hP p hp) h2 hf hL h4
    exact a12 h
  refine ⟨fun p _ hp => ?_, hnS, fun hG => hnS (existsSchneider_of_ellipticGras hG), ?_⟩
  · obtain ⟨-, a2, a3, -, -, -, -, -, a9, -⟩ := Witnesses.arrowA2_world p W (hP p hp) h2 hf hL h4
    exact ⟨a2, a3, a9⟩
  · rintro ⟨g, hg, hgL, hgm⟩
    rw [Witnesses.order_eq_of_continuation hf hL hg hgL, h4, h2] at hgm
    have : (4 : ℕ) = 2 := by exact_mod_cast hgm
    omega

/-- The world of arrow A1 (A-54, the world of I-15) at every odd prime of `P`: excess `2`,
`Sel = ℚ_p^2`, `T = 0`, `charSeries = L_p = T^2`, `V_p Ш[p^∞]` of dimension `2`. -/
noncomputable def worldA1 [W.IsElliptic] (P : Set ℕ) (hP : ∀ p ∈ P, p ≠ 2) :
    ∀ (p : ℕ) [Fact p.Prime], p ∈ P → OrdinaryData W p :=
  fun p _ hp =>
    { V := Witnesses.SelW p W 2
      T := 0
      charSeries := Witnesses.charW p W 2
      Lp := Witnesses.charW p W 2
      S := Witnesses.selmerSideW p W 2
      height := Witnesses.heightW p W 2
      inputs := Witnesses.iwasawaInputs_world p W (hP p hp) 2 }

/-- **`O1` cannot be dropped from the `∃ p` form**: if `L(W,s)` had an entire continuation of
order `2` for a curve of rank `0`, the world of arrow A1 at every odd prime of `P` would satisfy
`[AS-12]` and `W2-ord_p` at every `p ∈ P` and Schneider at every `p ∈ P` (so `[AS-48]` when `P`
contains a prime; `[AS-47]` too, the regulator on the empty basis being `1`, not formalised here),
while `O1_p` fails at every `p ∈ P` and `BSDRank W` fails. -/
theorem sha_needed [W.IsElliptic] (P : Set ℕ) (hP : ∀ p ∈ P, p ≠ 2)
    (h0 : BSDTrackA.mwRank W = 0) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) (h2 : analyticOrderAt f 1 = 2) :
    (∀ (p : ℕ) [Fact p.Prime] (hp : p ∈ P),
        Conj.IMC (worldA1 (W := W) P hP p hp).charSeries (worldA1 (W := W) P hP p hp).Lp ∧
          Conj.W2Ord W (worldA1 (W := W) P hP p hp).Lp ∧ Conj.Schneider W (worldA1 (W := W) P hP p hp).height ∧
          ¬ Conj.ShaPrimaryFinite W (worldA1 (W := W) P hP p hp).S.kummer) ∧
      ¬ BSDTrackA.BSDRank W := by
  refine ⟨fun p _ hp => ?_, ?_⟩
  · obtain ⟨-, a2, a3, -, a5, -, -, -, -, -, a11, -⟩ :=
      Witnesses.arrowA1_world p W (hP p hp) h0 hf hL h2
    exact ⟨a2, a5, a3, a11⟩
  · rintro ⟨g, hg, hgL, hgm⟩
    rw [Witnesses.order_eq_of_continuation hf hL hg hgL, h2, h0] at hgm
    have : (2 : ℕ) = 0 := by exact_mod_cast hgm
    omega

end Worlds

end BsdExp.EGras
