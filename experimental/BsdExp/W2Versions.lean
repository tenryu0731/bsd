import BsdExp.ConjecturesDPath
import BsdExp.LeopoldtG
import BsdExp.Witnesses

/-!
# X-31: the three versions of `W2` (`α`, `D`, `ϱ`) and their `p`-adic costs

Campaign X-31 (track X; ticket `bsd-research/review/S-62-tickets.md` §2, log `X380`–).

At a good ordinary, non-CM prime `p` there are three ways to compare the order at `s = 1` with
`p`-adic data (S-62):

* `W2-ord` (`α`, `[AS-15]`): `ord_∞ = ord_{T=0} L_α` (`Conj.W2Ord W Lp`);
* `W2-ord^D` (`[AS-62]`, H-36): `ord_∞ = min(ord L_α, ord L_β)` (`Conj.W2OrdD W Lp ordLβ`);
* `W2-ϱ` (`[AS-46]`): `ord_∞ = r_p = dim V_p Sel_{p^∞}(W/ℚ)` (`Conj.SelmerRankBSD p W S.Sel`);
  `r_p` equals the Kurihara order `ϱ := ord(δ̃)` under the hypotheses of Kim arXiv:2505.09121
  Main Theorem I (`p ≥ 3`, big image, `δ̃ ≢ 0`; F-52 M4).

**Data** (abstract, as in `BsdExp.SupersingularRoute`): `ℓ_i = log_W P_i` and the symmetric matrix
`X` with `h_κ = X - κ ℓℓᵀ` the height for the splitting of slope `κ`; the unit-root slope `κα` and
the critical slope `κβ` (distinct and finite for non-CM `W`: Emerton 2004 Thm 1.3 via
Büyükboduk–Pollack–Sasaki arXiv:1811.08216 §1.1.2, H-36 §1); the Selmer side `S`
(`RemainingForm.SelmerSide`); the orders `ordCharα`, `ordCharβ` of the two coordinates of the
`D_p`-valued characteristic series. The known algebraic-side inputs are the fields of
`DPathInputs`.

**Main results** (all modulo `DPathInputs` and `[AS-63]`):
* The cost of each version (`bsdRank_iff_of_w2Ord`, `bsdRank_iff_of_w2OrdD`,
  `RemainingForm.bsdRank_iff_sha_of_selmerRankBSD`): given `W2_v`, `BSDRank W ⇔ Cost_v`, with
  `Cost_α = [AS-32] ∧ [AS-33] ∧ [AS-14]`, `Cost_D = [AS-32] ∧ [AS-14]`, `Cost_ϱ = [AS-14]`.
* Under BSD each version **is** its cost (`w2Ord_iff_of_bsdRank`, `w2OrdD_iff_of_bsdRank`,
  `selmerRankBSD_iff_of_bsdRank`): `BSDRank W ⇒ (W2_v ⇔ Cost_v)`. So `W2-ord` contains `[AS-33]`
  and `W2-ord^D` contains `[AS-32]` once BSD holds, and `W2-ϱ` contains only `O1_p`.
* The chain (`w2OrdD_bundle_of_alpha_bundle`, `selmerRankBSD_of_w2OrdD_bundle`):
  `W2-ord ∧ Cost_α ⇒ W2-ord^D ∧ Cost_D ⇒ W2-ϱ ∧ Cost_ϱ`, and each bundle is `BSDRank W ∧ Cost_v`
  (`alpha_bundle_iff`, `d_bundle_iff`, `rho_bundle_iff`).
* `rankLe_of_finrank_le`: the half `r_p ≤ ord_∞` of `W2-ϱ` gives `rank ≤ ord_∞`, the BSD-hard half
  `[AS-06]` for `W`. So only the other half `ord_∞ ≤ r_p` can come from a statement that is not
  BSD-hard.
* Witnesses (strictness of the chain; conditional on a continuation of the stated order, as in
  `BsdExp.Witnesses`): `d_not_alpha_world` (rank `R ≥ 1`, BSD, bad slope at `κα`: the `D` bundle
  holds, `W2-ord` and `[AS-33]` fail), `rho_not_d_world` (BSD, `[AS-32]` fails: the `ϱ` bundle
  holds, `W2-ord^D` fails), `d_needs_sha_world` (excess `k ≥ 1`: `W2-ord^D`, `W2-ord`, `[AS-32]`,
  `[AS-33]` hold, `[AS-14]` and `BSDRank` fail). All of them satisfy `DPathInputs` and `[AS-63]`.

The identification of the abstract data with the true objects is a citation (fields of
`DPathInputs`), not a Lean check. Nothing here goes beyond analytic rank `≤ 1`.
-/

open Matrix Module TensorProduct

namespace BsdExp.W2Versions

/-- **Known inputs of the `D_p`-valued route at a good ordinary, non-CM prime** (H-36 §2):

* `card_eq`: `ι` indexes a basis of `W(ℚ) ⊗ ℚ`; `symm`: `X` is symmetric.
* `slopes_ne`: the unit-root slope and the critical slope differ (both finite for non-CM `W`:
  `f^β` is not `θ`-critical, Emerton's theorem (1.3), an unpublished preprint on the author's
  site, cited in BPS arXiv:1811.08216 §1.1.2; the refereed route is Serre 1968 (non-CM ⇒
  `ρ|G_{ℚ_p}` non-split) with Breuil–Emerton, Astérisque 331 (2010); F-52 M3).
* `lowerα`, `lowerβ`: each coordinate of the `D_p`-valued characteristic series vanishes at
  `T = 0` to order at least `r_p = dim H¹_f(ℚ, V_p W)` (the Selmer corank, not the Kurihara order
  `ϱ`). Source: the arithmetic side of Perrin-Riou AIF 43 (1993) Prop. 3.4.5 (Remark (i):
  `ord J_arith ≥ r_p` needs only `Leop(V)`, weak Leopoldt, known by Kato); each coordinate of the
  `D_p`-valued function inherits the bound (F-53 M4, M5). Benois–Büyükboduk arXiv:2008.12536
  Thm A (ii)(c) is not used here: it is the `β`-part of `[AS-63]`.
* `perrinRiouα`, `perrinRiouβ`: `ord f^ν = rank ⇔ det h_{κ_ν} ≠ 0 ∧ Ш(W/ℚ)[p^∞]` finite
  (Perrin-Riou's algebraic side; the supersingular form is Stein–Wuthrich Thm 6.2). At a good
  ordinary prime, for each eigen-line `N = ν`: Perrin-Riou AIF 43 (1993) Prop. 3.4.5 and
  Prop. 3.4.6 Remark (i), checked against the original (F-52 M1), give the equality when `Ш` is
  finite and the height on `kerLoc_p` is nondegenerate (`[AS-61]`), with `Réc(V)` true at an
  ordinary prime (her Prop. 2.1.3); the remaining case `[AS-32] ∧ ¬[AS-61]` (the universal norm
  lies in the fine Selmer group) is an inference (F-52 N1). -/
structure DPathInputs (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] {ι : Type*} [Fintype ι]
    [DecidableEq ι]
    (ℓ : ι → ℚ_[p]) (X : Matrix ι ι ℚ_[p]) (κα κβ : ℚ_[p]) (S : RemainingForm.SelmerSide W p)
    (ordCharα ordCharβ : ℕ∞) : Prop where
  card_eq : Fintype.card ι = BSDTrackA.mwRank W
  symm : Xᵀ = X
  slopes_ne : κα ≠ κβ
  lowerα : (finrank ℚ_[p] S.Sel : ℕ∞) ≤ ordCharα
  lowerβ : (finrank ℚ_[p] S.Sel : ℕ∞) ≤ ordCharβ
  perrinRiouα : ordCharα = BSDTrackA.mwRank W ↔
    ((X - κα • vecMulVec ℓ ℓ).det ≠ 0 ∧ Conj.ShaPrimaryFinite W S.kummer)
  perrinRiouβ : ordCharβ = BSDTrackA.mwRank W ↔
    ((X - κβ • vecMulVec ℓ ℓ).det ≠ 0 ∧ Conj.ShaPrimaryFinite W S.kummer)

variable {W : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ℓ : ι → ℚ_[p]} {X : Matrix ι ι ℚ_[p]} {κα κβ : ℚ_[p]} {S : RemainingForm.SelmerSide W p}
  {ordCharα ordCharβ ordLβ : ℕ∞} {Lp : PowerSeries ℤ_[p]}

/-! ### Linear algebra of the two eigen-heights -/

/-- A nondegenerate height at some slope gives Leopoldt_G `[AS-32]`. -/
theorem leopoldtG_of_det_ne_zero_slope {κ : ℚ_[p]} (h : (X - κ • vecMulVec ℓ ℓ).det ≠ 0) :
    Conj.LeopoldtG ℓ X := by
  rw [← LeopoldtG.vecMulVec_smul_right] at h
  exact ((LeopoldtG.det_ne_zero_iff ℓ _ X).1 h).1

/-- The unit-root height is nondegenerate iff `[AS-32] ∧ [AS-33]`, i.e. Schneider `[AS-13]`
(`LeopoldtG.det_ne_zero_iff`, written for the slope `κα`). -/
theorem det_alpha_ne_zero_iff :
    (X - κα • vecMulVec ℓ ℓ).det ≠ 0 ↔
      Conj.LeopoldtG ℓ X ∧ Conj.UnitRootTransverse ℓ X (κα • ℓ) := by
  rw [← LeopoldtG.vecMulVec_smul_right]
  exact LeopoldtG.det_ne_zero_iff ℓ _ X

/-! ### The orders of the two coordinates -/

theorem rank_le_finrank' (S : RemainingForm.SelmerSide W p) :
    (BSDTrackA.mwRank W : ℕ∞) ≤ (finrank ℚ_[p] S.Sel : ℕ∞) := by
  exact_mod_cast RemainingForm.mwRank_le_finrank S

section Orders

variable (hI : DPathInputs W p ℓ X κα κβ S ordCharα ordCharβ)
  (hMC : Conj.DMainConjOrder ordCharα ordCharβ Lp.order ordLβ)
include hI hMC

/-- `rank ≤ ord L_α`. -/
theorem rank_le_ordα : (BSDTrackA.mwRank W : ℕ∞) ≤ Lp.order := by
  rw [hMC.1]
  exact (rank_le_finrank' S).trans hI.lowerα

/-- `rank ≤ ord L_β`. -/
theorem rank_le_ordβ : (BSDTrackA.mwRank W : ℕ∞) ≤ ordLβ := by
  rw [hMC.2]
  exact (rank_le_finrank' S).trans hI.lowerβ

/-- `ord L_α = rank ⇔ det h_α ≠ 0 ∧ [AS-14]`. -/
theorem ordα_eq_rank_iff : Lp.order = BSDTrackA.mwRank W ↔
    ((X - κα • vecMulVec ℓ ℓ).det ≠ 0 ∧ Conj.ShaPrimaryFinite W S.kummer) := by
  rw [hMC.1]
  exact hI.perrinRiouα

/-- `ord L_β = rank ⇔ det h_β ≠ 0 ∧ [AS-14]`. -/
theorem ordβ_eq_rank_iff : ordLβ = BSDTrackA.mwRank W ↔
    ((X - κβ • vecMulVec ℓ ℓ).det ≠ 0 ∧ Conj.ShaPrimaryFinite W S.kummer) := by
  rw [hMC.2]
  exact hI.perrinRiouβ

/-- **`ord L_α = rank ⇔ [AS-32] ∧ [AS-33] ∧ [AS-14]`** (the cost of the `α`-coordinate). -/
theorem ordα_eq_rank_iff_cost : Lp.order = BSDTrackA.mwRank W ↔
    ((Conj.LeopoldtG ℓ X ∧ Conj.UnitRootTransverse ℓ X (κα • ℓ)) ∧
      Conj.ShaPrimaryFinite W S.kummer) := by
  rw [ordα_eq_rank_iff hI hMC, det_alpha_ne_zero_iff]

/-- **`min(ord L_α, ord L_β) = rank ⇔ [AS-32] ∧ [AS-14]`** (the cost of the `D_p`-valued order;
H-36: given `[AS-32]`, one of the two eigen-heights is nondegenerate, since the bad slope is
unique, `LeopoldtG.det_ne_zero_of_ne_badSlope`). -/
theorem min_eq_rank_iff_cost : min Lp.order ordLβ = BSDTrackA.mwRank W ↔
    (Conj.LeopoldtG ℓ X ∧ Conj.ShaPrimaryFinite W S.kummer) := by
  constructor
  · intro h
    rcases min_choice Lp.order ordLβ with hm | hm
    · rw [hm] at h
      obtain ⟨hd, hs⟩ := (ordα_eq_rank_iff hI hMC).1 h
      exact ⟨leopoldtG_of_det_ne_zero_slope hd, hs⟩
    · rw [hm] at h
      obtain ⟨hd, hs⟩ := (ordβ_eq_rank_iff hI hMC).1 h
      exact ⟨leopoldtG_of_det_ne_zero_slope hd, hs⟩
  · rintro ⟨hG, hSha⟩
    rcases LeopoldtG.det_ne_zero_of_ne_badSlope ℓ X hI.symm hG hI.slopes_ne with h | h
    · rw [(ordα_eq_rank_iff hI hMC).2 ⟨h, hSha⟩]
      exact min_eq_left (rank_le_ordβ hI hMC)
    · rw [(ordβ_eq_rank_iff hI hMC).2 ⟨h, hSha⟩]
      exact min_eq_right (rank_le_ordα hI hMC)

end Orders

/-! ### The three versions and their costs -/

/-- `BSDRank W` read on a given entire continuation. -/
theorem bsdRank_iff_order {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) :
    BSDTrackA.BSDRank W ↔ analyticOrderAt f 1 = (BSDTrackA.mwRank W : ℕ∞) := by
  constructor
  · rintro ⟨g, hg, hgL, hord⟩
    rwa [PadicRoute.continuation_unique hf hL hg hgL]
  · intro h
    exact ⟨f, hf, hL, h⟩

/-- **The cost of `W2-ord^D`**: given `[AS-62]`, `BSDRank W ⇔ [AS-32] ∧ [AS-14]` (H-36). -/
theorem bsdRank_iff_of_w2OrdD (hI : DPathInputs W p ℓ X κα κβ S ordCharα ordCharβ)
    (hMC : Conj.DMainConjOrder ordCharα ordCharβ Lp.order ordLβ)
    (hW : Conj.W2OrdD W Lp ordLβ) :
    BSDTrackA.BSDRank W ↔ (Conj.LeopoldtG ℓ X ∧ Conj.ShaPrimaryFinite W S.kummer) := by
  obtain ⟨f, hf, hL, hord⟩ := hW
  rw [bsdRank_iff_order hf hL, hord]
  exact min_eq_rank_iff_cost hI hMC

/-- **The cost of `W2-ord`**: given `[AS-15]`, `BSDRank W ⇔ [AS-32] ∧ [AS-33] ∧ [AS-14]`. -/
theorem bsdRank_iff_of_w2Ord (hI : DPathInputs W p ℓ X κα κβ S ordCharα ordCharβ)
    (hMC : Conj.DMainConjOrder ordCharα ordCharβ Lp.order ordLβ) (hW : Conj.W2Ord W Lp) :
    BSDTrackA.BSDRank W ↔ ((Conj.LeopoldtG ℓ X ∧ Conj.UnitRootTransverse ℓ X (κα • ℓ)) ∧
      Conj.ShaPrimaryFinite W S.kummer) := by
  obtain ⟨f, hf, hL, hord⟩ := hW
  rw [bsdRank_iff_order hf hL, hord]
  exact ordα_eq_rank_iff_cost hI hMC

/-- **Under BSD, `W2-ord^D` is its cost**: `BSDRank W ⇒ ([AS-62] ⇔ [AS-32] ∧ [AS-14])`. -/
theorem w2OrdD_iff_of_bsdRank (hI : DPathInputs W p ℓ X κα κβ S ordCharα ordCharβ)
    (hMC : Conj.DMainConjOrder ordCharα ordCharβ Lp.order ordLβ) (hB : BSDTrackA.BSDRank W) :
    Conj.W2OrdD W Lp ordLβ ↔ (Conj.LeopoldtG ℓ X ∧ Conj.ShaPrimaryFinite W S.kummer) := by
  obtain ⟨f, hf, hL, hord⟩ := hB
  rw [← min_eq_rank_iff_cost hI hMC]
  constructor
  · rintro ⟨g, hg, hgL, hgord⟩
    rw [← hgord, PadicRoute.continuation_unique hg hgL hf hL, hord]
  · intro h
    exact ⟨f, hf, hL, hord.trans h.symm⟩

/-- **Under BSD, `W2-ord` is its cost**: `BSDRank W ⇒ ([AS-15] ⇔ [AS-32] ∧ [AS-33] ∧ [AS-14])`.
In particular `BSDRank W ∧ W2-ord ⇒ [AS-33]` (H-36 §0). -/
theorem w2Ord_iff_of_bsdRank (hI : DPathInputs W p ℓ X κα κβ S ordCharα ordCharβ)
    (hMC : Conj.DMainConjOrder ordCharα ordCharβ Lp.order ordLβ) (hB : BSDTrackA.BSDRank W) :
    Conj.W2Ord W Lp ↔ ((Conj.LeopoldtG ℓ X ∧ Conj.UnitRootTransverse ℓ X (κα • ℓ)) ∧
      Conj.ShaPrimaryFinite W S.kummer) := by
  obtain ⟨f, hf, hL, hord⟩ := hB
  rw [← ordα_eq_rank_iff_cost hI hMC]
  constructor
  · rintro ⟨g, hg, hgL, hgord⟩
    rw [← hgord, PadicRoute.continuation_unique hg hgL hf hL, hord]
  · intro h
    exact ⟨f, hf, hL, hord.trans h.symm⟩

/-- **Under BSD, `W2-ϱ` is its cost**: `BSDRank W ⇒ ([AS-46] ⇔ [AS-14])` (no input needed). -/
theorem selmerRankBSD_iff_of_bsdRank (hB : BSDTrackA.BSDRank W) :
    Conj.SelmerRankBSD p W S.Sel ↔ Conj.ShaPrimaryFinite W S.kummer := by
  obtain ⟨f, hf, hL, hord⟩ := hB
  rw [RemainingForm.sha_iff_finrank_eq S]
  constructor
  · rintro ⟨g, hg, hgL, hgord⟩
    rw [PadicRoute.continuation_unique hg hgL hf hL, hord] at hgord
    exact_mod_cast hgord.symm
  · intro h
    exact ⟨f, hf, hL, by rw [hord, h]⟩

/-! ### The chain of bundles -/

/-- **The `α` bundle is `BSDRank W` plus its cost.** -/
theorem alpha_bundle_iff (hI : DPathInputs W p ℓ X κα κβ S ordCharα ordCharβ)
    (hMC : Conj.DMainConjOrder ordCharα ordCharβ Lp.order ordLβ) :
    (Conj.W2Ord W Lp ∧ (Conj.LeopoldtG ℓ X ∧ Conj.UnitRootTransverse ℓ X (κα • ℓ)) ∧
        Conj.ShaPrimaryFinite W S.kummer) ↔
      (BSDTrackA.BSDRank W ∧ (Conj.LeopoldtG ℓ X ∧ Conj.UnitRootTransverse ℓ X (κα • ℓ)) ∧
        Conj.ShaPrimaryFinite W S.kummer) :=
  ⟨fun h => ⟨(bsdRank_iff_of_w2Ord hI hMC h.1).2 h.2, h.2⟩,
    fun h => ⟨(w2Ord_iff_of_bsdRank hI hMC h.1).2 h.2, h.2⟩⟩

/-- **The `D` bundle is `BSDRank W` plus its cost** (S-62: `D` bundle `⇔ BSDRank ∧ AS-32 ∧ O1_p`). -/
theorem d_bundle_iff (hI : DPathInputs W p ℓ X κα κβ S ordCharα ordCharβ)
    (hMC : Conj.DMainConjOrder ordCharα ordCharβ Lp.order ordLβ) :
    (Conj.W2OrdD W Lp ordLβ ∧ Conj.LeopoldtG ℓ X ∧ Conj.ShaPrimaryFinite W S.kummer) ↔
      (BSDTrackA.BSDRank W ∧ Conj.LeopoldtG ℓ X ∧ Conj.ShaPrimaryFinite W S.kummer) :=
  ⟨fun h => ⟨(bsdRank_iff_of_w2OrdD hI hMC h.1).2 h.2, h.2⟩,
    fun h => ⟨(w2OrdD_iff_of_bsdRank hI hMC h.1).2 h.2, h.2⟩⟩

/-- **The `ϱ` bundle is `BSDRank W` plus `O1_p`** (`RemainingForm`, restated for the table). -/
theorem rho_bundle_iff :
    (Conj.SelmerRankBSD p W S.Sel ∧ Conj.ShaPrimaryFinite W S.kummer) ↔
      (BSDTrackA.BSDRank W ∧ Conj.ShaPrimaryFinite W S.kummer) :=
  ⟨fun h => ⟨RemainingForm.bsdRank_of_selmerRankBSD_sha S h.1 h.2, h.2⟩,
    fun h => ⟨(selmerRankBSD_iff_of_bsdRank h.1).2 h.2, h.2⟩⟩

/-- **`α` bundle `⇒` `D` bundle.** -/
theorem w2OrdD_bundle_of_alpha_bundle (hI : DPathInputs W p ℓ X κα κβ S ordCharα ordCharβ)
    (hMC : Conj.DMainConjOrder ordCharα ordCharβ Lp.order ordLβ) (hW : Conj.W2Ord W Lp)
    (hG : Conj.LeopoldtG ℓ X) (hU : Conj.UnitRootTransverse ℓ X (κα • ℓ))
    (hSha : Conj.ShaPrimaryFinite W S.kummer) :
    Conj.W2OrdD W Lp ordLβ ∧ Conj.LeopoldtG ℓ X ∧ Conj.ShaPrimaryFinite W S.kummer := by
  have hB := ((alpha_bundle_iff hI hMC).1 ⟨hW, ⟨hG, hU⟩, hSha⟩).1
  exact (d_bundle_iff hI hMC).2 ⟨hB, hG, hSha⟩

/-- **`D` bundle `⇒` `ϱ` bundle.** -/
theorem selmerRankBSD_of_w2OrdD_bundle (hI : DPathInputs W p ℓ X κα κβ S ordCharα ordCharβ)
    (hMC : Conj.DMainConjOrder ordCharα ordCharβ Lp.order ordLβ) (hW : Conj.W2OrdD W Lp ordLβ)
    (hG : Conj.LeopoldtG ℓ X) (hSha : Conj.ShaPrimaryFinite W S.kummer) :
    Conj.SelmerRankBSD p W S.Sel ∧ Conj.ShaPrimaryFinite W S.kummer := by
  have hB := ((d_bundle_iff hI hMC).1 ⟨hW, hG, hSha⟩).1
  exact rho_bundle_iff.2 ⟨hB, hSha⟩

/-- The `α`-part of `[AS-63]` is the order consequence of `[AS-12]`. -/
theorem dMainConjOrder_of_imc {charSeries : PowerSeries ℤ_[p]} (hIMC : Conj.IMC charSeries Lp)
    {ordCharβ : ℕ∞} (hβ : ordLβ = ordCharβ) :
    Conj.DMainConjOrder charSeries.order ordCharβ Lp.order ordLβ :=
  ⟨PadicRoute.order_eq_of_imc hIMC, hβ⟩

/-! ### The two halves of `W2-ϱ` -/

/-- **The half `r_p ≤ ord_∞` of `W2-ϱ` is BSD-hard**: it gives `rank W(ℚ) ≤ ord_∞`, the half
`[AS-06]` of BSD for `W` (no hypotheses beyond the Kummer injection). So a statement that is not
BSD-hard can only supply the other half `ord_∞ ≤ r_p`. -/
theorem rankLe_of_finrank_le {f : ℂ → ℂ}
    (h : (finrank ℚ_[p] S.Sel : ℕ∞) ≤ analyticOrderAt f 1) :
    (BSDTrackA.mwRank W : ℕ∞) ≤ analyticOrderAt f 1 := by
  have h1 : (BSDTrackA.mwRank W : ℕ∞) ≤ (finrank ℚ_[p] S.Sel : ℕ∞) := by
    exact_mod_cast RemainingForm.mwRank_le_finrank S
  exact h1.trans h

/-- With `O1_p`, the half `ord_∞ ≤ r_p` of `W2-ϱ` is `ord_∞ ≤ rank`. -/
theorem le_rank_of_le_finrank_sha {f : ℂ → ℂ} (hSha : Conj.ShaPrimaryFinite W S.kummer)
    (h : analyticOrderAt f 1 ≤ (finrank ℚ_[p] S.Sel : ℕ∞)) :
    analyticOrderAt f 1 ≤ (BSDTrackA.mwRank W : ℕ∞) := by
  rwa [(RemainingForm.sha_iff_finrank_eq S).1 hSha] at h

/-! ### Witnesses: the chain is strict -/

section Worlds

attribute [local instance] BSDTrackA.moduleFinite_point

/-- The Selmer side of the world of excess `k` (`BsdExp.Witnesses`). -/
noncomputable def selW (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℚ) [W.IsElliptic] (k : ℕ) :
    RemainingForm.SelmerSide W p :=
  ⟨Witnesses.SelW p W k, Witnesses.kummerW p W k, Witnesses.kummerW_injective p W k⟩

/-- The logarithm vector of the bad-slope world: `e_0`. -/
noncomputable def ℓBad (n : ℕ) : Fin n → ℚ_[p] := fun i => if i.val = 0 then 1 else 0

/-- The height matrix of the bad-slope world: `diag(0, 1, …, 1)`. -/
noncomputable def XBad (n : ℕ) : Matrix (Fin n) (Fin n) ℚ_[p] :=
  diagonal fun i => if i.val = 0 then 0 else 1

theorem XBad_symm (n : ℕ) : (XBad (p := p) n)ᵀ = XBad n := diagonal_transpose _

theorem hBad_eq (n : ℕ) (κ : ℚ_[p]) :
    XBad (p := p) n - κ • vecMulVec (ℓBad (p := p) n) (ℓBad n) =
      diagonal fun i : Fin n => if i.val = 0 then -κ else 1 := by
  ext i j
  simp only [XBad, ℓBad, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, diagonal_apply,
    smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i.val = 0 <;> simp [hi]
  · rw [if_neg hij, if_neg hij]
    by_cases hi : i.val = 0
    · have hj : j.val ≠ 0 := fun hj => hij (Fin.ext (hi.trans hj.symm))
      simp [hi, hj]
    · simp [hi]

theorem det_hBad_zero {n : ℕ} (hn : 1 ≤ n) :
    (XBad (p := p) n - (0 : ℚ_[p]) • vecMulVec (ℓBad (p := p) n) (ℓBad n)).det = 0 := by
  rw [hBad_eq, det_diagonal]
  exact Finset.prod_eq_zero (i := ⟨0, hn⟩) (Finset.mem_univ _) (by simp)

theorem det_hBad_one (n : ℕ) :
    (XBad (p := p) n - (1 : ℚ_[p]) • vecMulVec (ℓBad (p := p) n) (ℓBad n)).det ≠ 0 := by
  rw [hBad_eq, det_diagonal]
  refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
  by_cases hi : i.val = 0 <;> simp [hi]

/-- **The `D` bundle does not give the `α` bundle** (S-62 C2 witness, H-36 §3 third row). If
`BSDRank W` holds with `R = rank W(ℚ) ≥ 1`, the world with `ℓ = e_0`, `X = diag(0,1,…,1)`,
`κα = 0`, `κβ = 1`, `Ш[p^∞]` finite, `ord f^α = ord L_α = R + 1`, `ord f^β = ord L_β = R`
satisfies `DPathInputs`, `[AS-63]`, `W2-ord^D`, `[AS-32]`, `[AS-14]`, while `W2-ord` and `[AS-33]`
fail. So `[AS-33]` is not implied by the inputs together with the `D` bundle. -/
theorem d_not_alpha_world [W.IsElliptic] (hR : 1 ≤ BSDTrackA.mwRank W)
    (hB : BSDTrackA.BSDRank W) :
    DPathInputs W p (ℓBad (BSDTrackA.mwRank W)) (XBad (BSDTrackA.mwRank W)) 0 1 (selW p W 0)
        ((BSDTrackA.mwRank W + 1 : ℕ) : ℕ∞) (BSDTrackA.mwRank W : ℕ∞) ∧
      Conj.DMainConjOrder ((BSDTrackA.mwRank W + 1 : ℕ) : ℕ∞) (BSDTrackA.mwRank W : ℕ∞)
        (Witnesses.charW p W 1).order (BSDTrackA.mwRank W : ℕ∞) ∧
      Conj.W2OrdD W (Witnesses.charW p W 1) (BSDTrackA.mwRank W : ℕ∞) ∧
      Conj.LeopoldtG (ℓBad (BSDTrackA.mwRank W)) (XBad (p := p) (BSDTrackA.mwRank W)) ∧
      Conj.ShaPrimaryFinite W (selW p W 0).kummer ∧
      ¬ Conj.W2Ord W (Witnesses.charW p W 1) ∧
      ¬ Conj.UnitRootTransverse (ℓBad (BSDTrackA.mwRank W)) (XBad (p := p) (BSDTrackA.mwRank W))
        ((0 : ℚ_[p]) • ℓBad (BSDTrackA.mwRank W)) := by
  set R := BSDTrackA.mwRank W with hRdef
  have hSha : Conj.ShaPrimaryFinite W (selW p W 0).kummer :=
    (Witnesses.sha_world_iff p W 0).2 rfl
  have hfin : finrank ℚ_[p] (selW p W 0).Sel = R := by
    change finrank ℚ_[p] (Witnesses.SelW p W 0) = R
    rw [Witnesses.finrank_selW, add_zero]
  have hG : Conj.LeopoldtG (ℓBad R) (XBad (p := p) R) :=
    leopoldtG_of_det_ne_zero_slope (det_hBad_one (p := p) R)
  have hord : (Witnesses.charW p W 1).order = ((R + 1 : ℕ) : ℕ∞) := Witnesses.order_charW p W 1
  have hne : ((R + 1 : ℕ) : ℕ∞) ≠ (R : ℕ∞) := by
    intro h
    have := ENat.natCast_inj.1 h
    omega
  refine ⟨⟨Fintype.card_fin R, XBad_symm R, zero_ne_one, ?_, ?_, ?_, ?_⟩, ⟨hord, rfl⟩, ?_, hG,
    hSha, ?_, ?_⟩
  · exact (congrArg (fun n : ℕ => (n : ℕ∞)) hfin).le.trans (by exact_mod_cast Nat.le_succ R)
  · exact (congrArg (fun n : ℕ => (n : ℕ∞)) hfin).le
  · refine ⟨fun h => absurd h hne, fun h => absurd (det_hBad_zero (p := p) hR) h.1⟩
  · exact ⟨fun _ => ⟨det_hBad_one (p := p) R, hSha⟩, fun _ => rfl⟩
  · obtain ⟨f, hf, hL, hf1⟩ := hB
    refine ⟨f, hf, hL, ?_⟩
    rw [hf1, hord]
    exact (min_eq_right (by exact_mod_cast Nat.le_succ R)).symm
  · rintro ⟨g, hg, hgL, hgord⟩
    obtain ⟨f, hf, hL, hf1⟩ := hB
    rw [PadicRoute.continuation_unique hg hgL hf hL, hf1, hord] at hgord
    exact hne hgord.symm
  · intro hU
    have h := (det_alpha_ne_zero_iff (ℓ := ℓBad R) (X := XBad (p := p) R) (κα := 0)).2 ⟨hG, hU⟩
    exact h (det_hBad_zero (p := p) hR)

/-- **The `ϱ` bundle does not give the `D` bundle.** If `BSDRank W` holds with `R ≥ 1`, the world
with `ℓ = 0`, `X = 0` (Leopoldt_G fails), `Ш[p^∞]` finite and both coordinates of order `R + 1`
satisfies `DPathInputs`, `[AS-63]`, `[AS-46]` (`W2-ϱ`) and `[AS-14]`, while `W2-ord^D` and
`[AS-32]` fail. So `[AS-32]` is the exact price of passing from `ϱ` to `D`. -/
theorem rho_not_d_world [W.IsElliptic] (hR : 1 ≤ BSDTrackA.mwRank W)
    (hB : BSDTrackA.BSDRank W) :
    DPathInputs W p (0 : Fin (BSDTrackA.mwRank W) → ℚ_[p]) 0 0 1 (selW p W 0)
        ((BSDTrackA.mwRank W + 1 : ℕ) : ℕ∞) ((BSDTrackA.mwRank W + 1 : ℕ) : ℕ∞) ∧
      Conj.DMainConjOrder ((BSDTrackA.mwRank W + 1 : ℕ) : ℕ∞)
        ((BSDTrackA.mwRank W + 1 : ℕ) : ℕ∞) (Witnesses.charW p W 1).order
        ((BSDTrackA.mwRank W + 1 : ℕ) : ℕ∞) ∧
      Conj.SelmerRankBSD p W (selW p W 0).Sel ∧ Conj.ShaPrimaryFinite W (selW p W 0).kummer ∧
      ¬ Conj.W2OrdD W (Witnesses.charW p W 1) ((BSDTrackA.mwRank W + 1 : ℕ) : ℕ∞) ∧
      ¬ Conj.LeopoldtG (0 : Fin (BSDTrackA.mwRank W) → ℚ_[p]) 0 := by
  set R := BSDTrackA.mwRank W with hRdef
  have hSha : Conj.ShaPrimaryFinite W (selW p W 0).kummer :=
    (Witnesses.sha_world_iff p W 0).2 rfl
  have hfin : finrank ℚ_[p] (selW p W 0).Sel = R := by
    change finrank ℚ_[p] (Witnesses.SelW p W 0) = R
    rw [Witnesses.finrank_selW, add_zero]
  have hord : (Witnesses.charW p W 1).order = ((R + 1 : ℕ) : ℕ∞) := Witnesses.order_charW p W 1
  have hne : ((R + 1 : ℕ) : ℕ∞) ≠ (R : ℕ∞) := by
    intro h
    have := ENat.natCast_inj.1 h
    omega
  have hne0 : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  have hdet : ∀ κ : ℚ_[p], ((0 : Matrix (Fin R) (Fin R) ℚ_[p]) -
      κ • vecMulVec (0 : Fin R → ℚ_[p]) 0).det = 0 := by
    intro κ
    have : (0 : Matrix (Fin R) (Fin R) ℚ_[p]) - κ • vecMulVec (0 : Fin R → ℚ_[p]) 0 = 0 := by
      ext i j
      simp
    rw [this, Matrix.det_zero]
  have hle : ((R : ℕ) : ℕ∞) ≤ ((R + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.le_succ R
  refine ⟨⟨Fintype.card_fin R, by simp, zero_ne_one, ?_, ?_, ?_, ?_⟩, ⟨hord, rfl⟩, ?_, hSha,
    ?_, ?_⟩
  · exact (congrArg (fun n : ℕ => (n : ℕ∞)) hfin).le.trans hle
  · exact (congrArg (fun n : ℕ => (n : ℕ∞)) hfin).le.trans hle
  · exact ⟨fun h => absurd h hne, fun h => absurd (hdet 0) h.1⟩
  · exact ⟨fun h => absurd h hne, fun h => absurd (hdet 1) h.1⟩
  · obtain ⟨f, hf, hL, hf1⟩ := hB
    exact ⟨f, hf, hL, by rw [hf1, hfin]⟩
  · rintro ⟨g, hg, hgL, hgord⟩
    obtain ⟨f, hf, hL, hf1⟩ := hB
    rw [PadicRoute.continuation_unique hg hgL hf hL, hf1, hord, min_self] at hgord
    exact hne hgord.symm
  · intro hG
    exact (LinearIndependent.ne_zero ⟨0, hR⟩ hG) (Prod.ext rfl rfl)

/-- **`O1_p` is needed in the `D` bundle.** If `L(W,s)` has an entire continuation of order
`R + k` with `k ≥ 1`, the world of excess `k` with `ℓ = 0`, `X = 1` (both eigen-heights
nondegenerate) and both coordinates of order `R + k` satisfies `DPathInputs`, `[AS-63]`,
`W2-ord^D`, `W2-ord`, `[AS-32]` and `[AS-33]`, while `[AS-14]` and `BSDRank W` fail. -/
theorem d_needs_sha_world [W.IsElliptic] {k : ℕ} (hk : 1 ≤ k) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    (hm : analyticOrderAt f 1 = ((BSDTrackA.mwRank W + k : ℕ) : ℕ∞)) :
    DPathInputs W p (0 : Fin (BSDTrackA.mwRank W) → ℚ_[p]) 1 0 1 (selW p W k)
        ((BSDTrackA.mwRank W + k : ℕ) : ℕ∞) ((BSDTrackA.mwRank W + k : ℕ) : ℕ∞) ∧
      Conj.DMainConjOrder ((BSDTrackA.mwRank W + k : ℕ) : ℕ∞)
        ((BSDTrackA.mwRank W + k : ℕ) : ℕ∞) (Witnesses.charW p W k).order
        ((BSDTrackA.mwRank W + k : ℕ) : ℕ∞) ∧
      Conj.W2OrdD W (Witnesses.charW p W k) ((BSDTrackA.mwRank W + k : ℕ) : ℕ∞) ∧
      Conj.W2Ord W (Witnesses.charW p W k) ∧
      Conj.LeopoldtG (0 : Fin (BSDTrackA.mwRank W) → ℚ_[p]) 1 ∧
      Conj.UnitRootTransverse (0 : Fin (BSDTrackA.mwRank W) → ℚ_[p]) 1
        ((0 : ℚ_[p]) • (0 : Fin (BSDTrackA.mwRank W) → ℚ_[p])) ∧
      ¬ Conj.ShaPrimaryFinite W (selW p W k).kummer ∧ ¬ BSDTrackA.BSDRank W := by
  set R := BSDTrackA.mwRank W with hRdef
  have hnSha : ¬ Conj.ShaPrimaryFinite W (selW p W k).kummer := fun h =>
    (by omega : k ≠ 0) ((Witnesses.sha_world_iff p W k).1 h)
  have hfin : finrank ℚ_[p] (selW p W k).Sel = R + k := by
    change finrank ℚ_[p] (Witnesses.SelW p W k) = R + k
    rw [Witnesses.finrank_selW]
  have hord : (Witnesses.charW p W k).order = ((R + k : ℕ) : ℕ∞) := Witnesses.order_charW p W k
  have hne : ((R + k : ℕ) : ℕ∞) ≠ (R : ℕ∞) := by
    intro h
    have := ENat.natCast_inj.1 h
    omega
  have hone : ∀ κ : ℚ_[p], ((1 : Matrix (Fin R) (Fin R) ℚ_[p]) -
      κ • vecMulVec (0 : Fin R → ℚ_[p]) 0).det ≠ 0 := by
    intro κ
    have : (1 : Matrix (Fin R) (Fin R) ℚ_[p]) - κ • vecMulVec (0 : Fin R → ℚ_[p]) 0 = 1 := by
      ext i j
      simp
    rw [this, det_one]
    exact one_ne_zero
  have h32 := (det_alpha_ne_zero_iff (ℓ := (0 : Fin R → ℚ_[p])) (X := 1) (κα := 0)).1 (hone 0)
  refine ⟨⟨Fintype.card_fin R, transpose_one, zero_ne_one, ?_, ?_, ?_, ?_⟩, ⟨hord, rfl⟩, ?_, ?_,
    h32.1, h32.2, hnSha, ?_⟩
  · exact (congrArg (fun n : ℕ => (n : ℕ∞)) hfin).le
  · exact (congrArg (fun n : ℕ => (n : ℕ∞)) hfin).le
  · exact ⟨fun h => absurd h hne, fun h => absurd h.2 hnSha⟩
  · exact ⟨fun h => absurd h hne, fun h => absurd h.2 hnSha⟩
  · exact ⟨f, hf, hL, by rw [hm, hord, min_self]⟩
  · exact ⟨f, hf, hL, by rw [hm, hord]⟩
  · rw [bsdRank_iff_order hf hL, hm]
    exact hne

end Worlds

end BsdExp.W2Versions
