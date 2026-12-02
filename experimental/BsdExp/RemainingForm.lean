import BsdExp.PadicRoute
import BsdExp.SelmerConverse

/-!
# L-21: the remaining form of the rank part of BSD, `W2-ord ∧ Sch^Sel ∧ O1_p`

I-15 (`bsd-research/review/I-15-first-open-v3.md` §0.3, §2 (c), project files) found, in the
integer closure `trackI/i15/closure_i15.py`, that the summary "the arbitrary-rank remainder is
`W2-ord` and `Sch^Ш`" (S-40 to S-48) is too weak for the rank part of BSD:

* `W2-ord ∧ Sch^Sel ⇒ ord_∞ = r_p` (the Selmer-corank form `[AS-46]`; `Sch^Ш` not needed);
* `W2-ord ∧ AS-13 ∧ O1_p ⇒ BSDRank` and `W2-ord ∧ Sch^Sel ∧ O1_p ⇒ BSDRank`;
* `W2-ord ∧ Sch^Ш ⊬ BSDRank` (counterexample world: rank `0`, `ord_∞ = 2`, `V_p Ш` of dimension
  `2` with non-degenerate Bockstein).

Here `Sch^Sel` is `[AS-28]` (`Conj.SelmerNoJordan`, the Selmer-form Schneider conjecture),
`Sch^Ш = [AS-13] ∧ [AS-28]`, `O1_p` is `[AS-14]` (`Conj.ShaPrimaryFinite`). This file fixes the
first two relations in Lean, so that the difference between the Selmer form and the rank form
(exactly `O1_p`) is visible in the types. The third (non-implication) is
`BsdExp.Witnesses.remaining_world` / `BsdExp.Witnesses.i15_world`.

Main results (all with the known inputs `PadicRoute.IwasawaInputs` and the main conjecture
`[AS-12]` in its `Λ[1/p]` form, a known theorem under Skinner–Urban's / Yan–Zhu's hypotheses):

* `selmerRankBSD_of_w2Ord_selmerNoJordan`: `W2-ord ∧ [AS-28] ⇒ [AS-46]` (`ord_∞ = r_p`).
* `selmerRankBSD_iff_selmerNoJordan`: given `W2-ord`, `[AS-46] ⇔ [AS-28]`.
* `bsdRank_iff_sha_of_selmerRankBSD`: given `[AS-46]`, `BSDRank W ⇔ [AS-14]`.
* `bsdRank_iff_selmerNoJordan_and_sha`: **given `W2-ord`, `BSDRank W ⇔ [AS-28] ∧ [AS-14]`**,
  i.e. the remainder of the rank part beyond `W2-ord` is exactly `Sch^Sel ∧ O1_p`.
* `selmerNoJordan_of_w2Ord_of_order_le_three` (L-22, A-54 arrow A2): for `ord_∞ ≤ 3`,
  `W2-ord` with the known theorems `[AS-11]`, `[AS-29]`, `[AS-30]` gives `[AS-28]` (`[AS-29]` is
  used at `ord_∞ = 2` and `3`; L-23, F-41 M3). The three
  arrows among `W2-ord`, `Sch^Sel`, `O1_p` fail in general: `Witnesses.arrowA1_world`,
  `Witnesses.arrowA2_world`, `Witnesses.arrowA3_world`.
* The form `W2-ord ∧ [AS-13] ∧ [AS-14] ⇒ BSDRank` is X-08's `PadicRoute.bsdRank_of_padic`
  (`[AS-13] ∧ [AS-14] ⇒ [AS-28]` is `PadicRoute.selmerNoJordan_of_schneider_sha`, L-09); it is not
  restated here.
* The rows W1–W3 of the I-15 table v3 (`(Σ)` half of `W2-ord` at `ord_∞ = 1, 2, 3`) are
  `Conj.W2OrdLeRankOne` (`[AS-24]`), `Conj.W2OrdLeFirstOpen` (`[AS-22]`) and
  `Conj.W2OrdLeRankThree` (`[AS-17(3)]`, named in L-21); `w2OrdLe_rows` derives all three from
  `[AS-17]`, and `mwRank_le_three_of_kato_of_leRankThree` is the rank-`3` analogue of
  `PadicRoute.mwRank_le_two_of_kato_of_leFirstOpen`.

The Selmer group is bundled with its Kummer map in `SelmerSide` (the structure proposed in
`bsd-research/review/L-19-hypothesis-audit.md` §4, option (b): new results use it, old ones are
kept), so that `rank ≤ r_p` holds for every Selmer-side statement (`mwRank_le_finrank`).
-/

open Module TensorProduct

namespace BsdExp.RemainingForm

/-- **The Selmer side of `(W, p)`** (L-19 §4): a finite-dimensional `ℚ_p`-space `Sel`, standing for
`V_p Sel_{p^∞}(W/ℚ)`, with an injective Kummer map `ℚ_p ⊗ W(ℚ) ↪ Sel` (known: the Kummer sequence).
The cokernel of `kummer` stands for `V_p Ш[p^∞]`. -/
structure SelmerSide (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] where
  /-- `V_p Sel_{p^∞}(W/ℚ)`. -/
  Sel : Type
  [addCommGroup : AddCommGroup Sel]
  [module : Module ℚ_[p] Sel]
  [finiteDimensional : FiniteDimensional ℚ_[p] Sel]
  /-- The Kummer map `ℚ_p ⊗ W(ℚ) → V_p Sel_{p^∞}(W/ℚ)`. -/
  kummer : ℚ_[p] ⊗[ℤ] W.toAffine.Point →ₗ[ℚ_[p]] Sel
  /-- The Kummer map is injective. -/
  kummer_injective : Function.Injective kummer

attribute [instance] SelmerSide.addCommGroup SelmerSide.module SelmerSide.finiteDimensional

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℚ}

/-! ### The Selmer side alone -/

/-- `rank W(ℚ) ≤ r_p` for every Selmer side. -/
theorem mwRank_le_finrank (S : SelmerSide W p) :
    BSDTrackA.mwRank W ≤ finrank ℚ_[p] S.Sel := by
  rw [← PadicRoute.finrank_tensor_point W ℚ_[p]]
  exact LinearMap.finrank_le_finrank_of_injective S.kummer_injective

/-- `[AS-14]` (`V_p Ш[p^∞] = 0`) is `r_p = rank W(ℚ)`. -/
theorem sha_iff_finrank_eq (S : SelmerSide W p) :
    Conj.ShaPrimaryFinite W S.kummer ↔ finrank ℚ_[p] S.Sel = BSDTrackA.mwRank W := by
  have : FiniteDimensional ℚ_[p] (ℚ_[p] ⊗[ℤ] W.toAffine.Point) :=
    Module.Finite.of_injective S.kummer S.kummer_injective
  constructor
  · intro hs
    rw [← PadicRoute.finrank_tensor_point W ℚ_[p]]
    exact (LinearEquiv.ofBijective S.kummer ⟨S.kummer_injective, hs⟩).finrank_eq.symm
  · intro h
    have h' : finrank ℚ_[p] (ℚ_[p] ⊗[ℤ] W.toAffine.Point) = finrank ℚ_[p] S.Sel := by
      rw [PadicRoute.finrank_tensor_point, h]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h').1 S.kummer_injective

/-- **`O1_p` closes the gap**: the Selmer-corank form `[AS-46]` and `[AS-14]` give `BSDRank W`. -/
theorem bsdRank_of_selmerRankBSD_sha (S : SelmerSide W p)
    (hS : Conj.SelmerRankBSD p W S.Sel) (hSha : Conj.ShaPrimaryFinite W S.kummer) :
    BSDTrackA.BSDRank W := by
  obtain ⟨f, hf, hL, hord⟩ := hS
  exact ⟨f, hf, hL, by rw [hord, (sha_iff_finrank_eq S).1 hSha]⟩

/-- **Given the Selmer-corank form `[AS-46]`, the rank part of BSD is equivalent to `O1_p`**
(`[AS-14]`). So `[AS-46]` and `BSDRank W` differ exactly by the finiteness of `Ш[p^∞]`. -/
theorem bsdRank_iff_sha_of_selmerRankBSD (S : SelmerSide W p)
    (hS : Conj.SelmerRankBSD p W S.Sel) :
    BSDTrackA.BSDRank W ↔ Conj.ShaPrimaryFinite W S.kummer := by
  refine ⟨fun hB => ?_, bsdRank_of_selmerRankBSD_sha S hS⟩
  obtain ⟨f, hf, hL, hord⟩ := hS
  obtain ⟨g, hg, hgL, hgord⟩ := hB
  obtain rfl := PadicRoute.continuation_unique hf hL hg hgL
  rw [hord] at hgord
  exact (sha_iff_finrank_eq S).2 (by exact_mod_cast hgord)

/-! ### `W2-ord` and the Selmer-form Schneider conjecture -/

section Iwasawa

variable {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
  {T : Module.End ℚ_[p] V} {charSeries Lp : PowerSeries ℤ_[p]}
  {height : LinearMap.BilinForm ℚ_[p] (ℚ_[p] ⊗[ℤ] W.toAffine.Point)}

/-- **The Selmer form of the remainder** (I-15 §2 (c)): `W2-ord` `[AS-15]`, the main conjecture
`[AS-12]` (`Λ[1/p]`) and the Selmer-form Schneider conjecture `[AS-28]` give
`ord_{s=1} L(W,s) = r_p` (`[AS-46]`). Neither Schneider's conjecture `[AS-13]` on `W(ℚ)` nor the
finiteness of `Ш[p^∞]` is used. -/
theorem selmerRankBSD_of_w2Ord_selmerNoJordan (S : SelmerSide W p)
    (hI : PadicRoute.IwasawaInputs W p T charSeries S.kummer height)
    (hIMC : Conj.IMC charSeries Lp) (hJ : Conj.SelmerNoJordan T) (hW2 : Conj.W2Ord W Lp) :
    Conj.SelmerRankBSD p W S.Sel := by
  obtain ⟨f, hf, hL, hord⟩ := hW2
  exact ⟨f, hf, hL, by
    rw [hord, PadicRoute.order_eq_of_imc hIMC, PadicRoute.finrank_sel_eq_order_char hI hJ]⟩

/-- **Converse**: given `W2-ord` and `[AS-12]`, the Selmer-corank form `[AS-46]` gives `[AS-28]`
(`ord_{T=0} char = r_p` forces the absence of a Jordan block at `T = 0`). -/
theorem selmerNoJordan_of_w2Ord_selmerRankBSD (S : SelmerSide W p)
    (hI : PadicRoute.IwasawaInputs W p T charSeries S.kummer height)
    (hIMC : Conj.IMC charSeries Lp) (hW2 : Conj.W2Ord W Lp)
    (hS : Conj.SelmerRankBSD p W S.Sel) : Conj.SelmerNoJordan T := by
  obtain ⟨f, hf, hL, hord⟩ := hW2
  obtain ⟨g, hg, hgL, hgord⟩ := hS
  obtain rfl := PadicRoute.continuation_unique hf hL hg hgL
  obtain ⟨ctrl, _, _, _, _⟩ := hI.bockstein
  have h1 : (finrank ℚ_[p] S.Sel : ℕ∞) = (T.charpoly.rootMultiplicity 0 : ℕ∞) := by
    rw [← hgord, hord, PadicRoute.order_eq_of_imc hIMC, PadicRoute.order_charSeries hI]
  have h1' : finrank ℚ_[p] S.Sel = T.charpoly.rootMultiplicity 0 := by exact_mod_cast h1
  have h2 : finrank ℚ_[p] (V ⧸ LinearMap.range T) = finrank ℚ_[p] S.Sel := by
    rw [ctrl.finrank_eq, Subspace.dual_finrank_eq]
  exact (PadicRoute.finrank_quot_eq_iff_noJordan T).1 (h2.trans h1')

/-- **Given `W2-ord` (and `[AS-12]`), the Selmer-corank form of BSD is equivalent to `Sch^Sel`**
(`[AS-46] ⇔ [AS-28]`). -/
theorem selmerRankBSD_iff_selmerNoJordan (S : SelmerSide W p)
    (hI : PadicRoute.IwasawaInputs W p T charSeries S.kummer height)
    (hIMC : Conj.IMC charSeries Lp) (hW2 : Conj.W2Ord W Lp) :
    Conj.SelmerRankBSD p W S.Sel ↔ Conj.SelmerNoJordan T :=
  ⟨selmerNoJordan_of_w2Ord_selmerRankBSD S hI hIMC hW2,
    fun hJ => selmerRankBSD_of_w2Ord_selmerNoJordan S hI hIMC hJ hW2⟩

/-- **The rank form of the remainder** (I-15 §2 (c)): `W2-ord`, `[AS-12]`, `Sch^Sel` `[AS-28]`
and `O1_p` `[AS-14]` give `BSDRank W`. -/
theorem bsdRank_of_w2Ord_selmerNoJordan_sha (S : SelmerSide W p)
    (hI : PadicRoute.IwasawaInputs W p T charSeries S.kummer height)
    (hIMC : Conj.IMC charSeries Lp) (hJ : Conj.SelmerNoJordan T)
    (hSha : Conj.ShaPrimaryFinite W S.kummer) (hW2 : Conj.W2Ord W Lp) :
    BSDTrackA.BSDRank W :=
  bsdRank_of_selmerRankBSD_sha S (selmerRankBSD_of_w2Ord_selmerNoJordan S hI hIMC hJ hW2) hSha

/-- **The remainder beyond `W2-ord` is exactly `Sch^Sel ∧ O1_p`**: given `W2-ord` and `[AS-12]`
(with the known inputs), `BSDRank W ⇔ [AS-28] ∧ [AS-14]`. With
`Witnesses.remaining_world`, `[AS-14]` cannot be dropped even in the presence of `[AS-13]`. -/
theorem bsdRank_iff_selmerNoJordan_and_sha (S : SelmerSide W p)
    (hI : PadicRoute.IwasawaInputs W p T charSeries S.kummer height)
    (hIMC : Conj.IMC charSeries Lp) (hW2 : Conj.W2Ord W Lp) :
    BSDTrackA.BSDRank W ↔ Conj.SelmerNoJordan T ∧ Conj.ShaPrimaryFinite W S.kummer := by
  refine ⟨fun hB => ?_, fun h => bsdRank_of_w2Ord_selmerNoJordan_sha S hI hIMC h.1 h.2 hW2⟩
  obtain ⟨f, hf, hL, hord⟩ := hW2
  obtain ⟨g, hg, hgL, hgord⟩ := hB
  obtain rfl := PadicRoute.continuation_unique hf hL hg hgL
  obtain ⟨ctrl, _, _, _, _⟩ := hI.bockstein
  obtain ⟨h1, h2⟩ := PadicRoute.mwRank_le_finrank_quot_le hI
  have h3 : (BSDTrackA.mwRank W : ℕ∞) = (T.charpoly.rootMultiplicity 0 : ℕ∞) := by
    rw [← hgord, hord, PadicRoute.order_eq_of_imc hIMC, PadicRoute.order_charSeries hI]
  have h3' : BSDTrackA.mwRank W = T.charpoly.rootMultiplicity 0 := by exact_mod_cast h3
  have hq : finrank ℚ_[p] (V ⧸ LinearMap.range T) = T.charpoly.rootMultiplicity 0 := by omega
  have hsel : finrank ℚ_[p] (V ⧸ LinearMap.range T) = finrank ℚ_[p] S.Sel := by
    rw [ctrl.finrank_eq, Subspace.dual_finrank_eq]
  exact ⟨(PadicRoute.finrank_quot_eq_iff_noJordan T).1 hq,
    (sha_iff_finrank_eq S).2 (by omega)⟩

/-- **L-22: the arrow `W2-ord ⇒ Sch^Sel` in analytic rank `≤ 3`** (A-54 §0.1, arrow A2). If
`ord_{s=1} L(W,s) = m ≤ 3`, then `W2-ord` `[AS-15]` together with the known inputs
`IwasawaInputs`, Kato's divisibility `[AS-11]`, the `p`-converse in Selmer form `[AS-29]` and
`p`-parity `[AS-30]` gives the Selmer-form Schneider conjecture `[AS-28]`. Neither `O1_p` `[AS-14]`,
nor `[AS-13]`, nor the Skinner–Urban divisibility `[AS-27]` is a hypothesis.

Where `[AS-29]` is used (L-23, correcting L-22 after F-41 M3): it is used for `m = 2`, to exclude
`r_p = 0`, and for `m = 3`, to exclude `r_p = 1`; for `m ≤ 1` the parity `[AS-30]` alone gives
`m ≤ r_p`. `[AS-27]` does not appear among the hypotheses, but its role at `m = 2` is taken by the
rank-`0` part of `[AS-29]` (`r_p = 0 ⇒ ord_∞ = 0`), whose source in the literature is of
Skinner–Urban type. (The phrase "`[AS-29]` is needed only at `m = 3`" holds in the A-54 closure,
which has `[AS-12] ⊇ [AS-27]`, not for this Lean statement.)

Proof: `[AS-29] ∧ [AS-30]` give `m ≤ r_p` (`SelmerConverse.order_le_finrank_sel_of_order_le_three`;
this is the closure's `C04`), the control
theorem and Weierstrass preparation give `r_p = dim coker T ≤ mult_0 charpoly T = ord char`, and
Kato with `W2-ord` gives `ord char ≤ ord L_p = m`. So `dim coker T = mult_0 charpoly T`, which is
`[AS-28]`.

The bound `m ≤ 3` is sharp for these hypotheses: `Witnesses.arrowA2_world` is a world with
`m = 4` (rank `2`, Jordan type `(3,1)`) satisfying all of them and `[AS-14]` but not `[AS-28]`.
`[AS-29]` cannot be dropped at `m = 3`: `Witnesses.pconverse_needed_world` (rank `1`, Jordan type
`(3)`, L-24) satisfies every other hypothesis and `[AS-14]` but not `[AS-28]`. -/
theorem selmerNoJordan_of_w2Ord_of_order_le_three (S : SelmerSide W p)
    (hI : PadicRoute.IwasawaInputs W p T charSeries S.kummer height)
    (hK : Conj.KatoDivisibility charSeries Lp) (hC : Conj.PConverseSelmer p W S.Sel)
    (hP : Conj.SelmerParity p W S.Sel) (hW2 : Conj.W2Ord W Lp) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) {m : ℕ}
    (hm : analyticOrderAt f 1 = m) (hm3 : m ≤ 3) : Conj.SelmerNoJordan T := by
  obtain ⟨g, hg, hgL, hord⟩ := hW2
  have hfg : f = g := PadicRoute.continuation_unique hf hL hg hgL
  subst hfg
  obtain ⟨ctrl, _, _, _, _⟩ := hI.bockstein
  have h1 : m ≤ finrank ℚ_[p] S.Sel :=
    SelmerConverse.order_le_finrank_sel_of_order_le_three hC hP hf hL hm hm3
  have hsel : finrank ℚ_[p] (V ⧸ LinearMap.range T) = finrank ℚ_[p] S.Sel := by
    rw [ctrl.finrank_eq, Subspace.dual_finrank_eq]
  have h3 := (PadicRoute.mwRank_le_finrank_quot_le hI).2
  obtain ⟨q, hq⟩ := PadicRoute.order_eq_of_kato hK
  have h4 : (T.charpoly.rootMultiplicity 0 : ℕ∞) ≤ m := by
    rw [← PadicRoute.order_charSeries hI, ← hm, hord, hq]
    exact le_self_add
  have h4' : T.charpoly.rootMultiplicity 0 ≤ m := by exact_mod_cast h4
  exact (PadicRoute.finrank_quot_eq_iff_noJordan T).1 (by omega)

/-- **What `[AS-17(3)]` buys** (procedure 22 (i)): Kato and the row W3 give `rank ≤ 3` for a
curve of analytic rank `3`, which is open. -/
theorem mwRank_le_three_of_kato_of_leRankThree (S : SelmerSide W p)
    (hI : PadicRoute.IwasawaInputs W p T charSeries S.kummer height)
    (hK : Conj.KatoDivisibility charSeries Lp) (hLe3 : Conj.W2OrdLeRankThree W Lp) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    (h3 : analyticOrderAt f 1 = 3) : BSDTrackA.mwRank W ≤ 3 := by
  have h := (PadicRoute.mwRank_le_order_of_kato hI hK).trans (hLe3 f hf hL h3)
  exact_mod_cast h

end Iwasawa

/-! ### The rows W1–W3 of the I-15 table v3: the `(Σ)` half at `ord_∞ = 1, 2, 3` -/

section Rows

variable {Lp : PowerSeries ℤ_[p]}

/-- `[AS-17]` bounds `ord_p` by the order of every entire continuation. -/
theorem order_le_of_w2OrdLe (h : Conj.W2OrdLe W Lp) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hgL : ∀ s : ℂ, 3 / 2 < s.re → g s = W.LSeries s) : Lp.order ≤ analyticOrderAt g 1 := by
  obtain ⟨f, hf, hL, hle⟩ := h
  rwa [PadicRoute.continuation_unique hg hgL hf hL]

/-- Row W1: `[AS-17] ⇒ [AS-24]`. -/
theorem w2OrdLeRankOne_of_w2OrdLe (h : Conj.W2OrdLe W Lp) : Conj.W2OrdLeRankOne W Lp :=
  fun _ hg hgL h1 => (order_le_of_w2OrdLe h hg hgL).trans h1.le

/-- Row W2: `[AS-17] ⇒ [AS-22]`. -/
theorem w2OrdLeFirstOpen_of_w2OrdLe (h : Conj.W2OrdLe W Lp) : Conj.W2OrdLeFirstOpen W Lp :=
  fun _ hg hgL h2 => (order_le_of_w2OrdLe h hg hgL).trans h2.le

/-- Row W3: `[AS-17] ⇒ [AS-17(3)]`. -/
theorem w2OrdLeRankThree_of_w2OrdLe (h : Conj.W2OrdLe W Lp) : Conj.W2OrdLeRankThree W Lp :=
  fun _ hg hgL h3 => (order_le_of_w2OrdLe h hg hgL).trans h3.le

/-- The rows W1–W3 of the table v3 all follow from the `(Σ)` half `[AS-17]`. -/
theorem w2OrdLe_rows (h : Conj.W2OrdLe W Lp) :
    Conj.W2OrdLeRankOne W Lp ∧ Conj.W2OrdLeFirstOpen W Lp ∧ Conj.W2OrdLeRankThree W Lp :=
  ⟨w2OrdLeRankOne_of_w2OrdLe h, w2OrdLeFirstOpen_of_w2OrdLe h, w2OrdLeRankThree_of_w2OrdLe h⟩

end Rows

end BsdExp.RemainingForm
