import Mathlib
import BsdExp.Supersingular
import BsdExp.PadicRoute

/-!
# L-13: the `p`-adic route at a supersingular prime, without the unit-root bit

Campaign L-13 (ticket `bsd-research/review/S-34-tickets.md` §3a (2); A-40's next candidate 1).

At a good **ordinary** prime the `p`-adic route of X-08 (`BsdExp.PadicRoute.bsdRank_of_padic`)
needs Schneider's conjecture `[AS-13]`, which is Leopoldt_G `[AS-32]` together with the unit-root
bit `[AS-33]` (`BsdExp.LeopoldtG.det_ne_zero_iff`). At a good **supersingular** prime the bit
disappears (A-40, `bsd-research/review/A-40-supersingular.md`): the Bernardi–Perrin-Riou
`D_p`-valued regulator is nonzero iff Leopoldt_G holds
(`BsdExp.Supersingular.leopoldtG_iff_pencilPoly_ne_zero`), and both Frobenius eigen-heights are
then nondegenerate (`BsdExp.Supersingular.leopoldtG_iff_det_ne_zero_of_conj`).

**Data** (abstract; Mathlib has no `p`-adic heights, Selmer groups or `p`-adic `L`-functions).
`P_1, …, P_r` a basis of `W(ℚ) ⊗ ℚ` indexed by `ι`, `ℓ_i = log_W P_i`, `X = (h_η(P_i, P_j))`
(`ℚ_p`-valued, symmetric), so that the height for `ν = η - tω` is `X - t ℓℓᵀ`
(Stein–Wuthrich, Math. Comp. 82 (2013) §4); `kummer : ℚ_p ⊗ W(ℚ) → V_p Sel` (its surjectivity is
`[AS-14]`); `ordChar` the order at `T = 0` of the `D_p`-valued characteristic series `f_E` (SW §6),
`ordLp` that of the `D_p`-valued `p`-adic `L`-function.

**Main results.**
* `order_eq_iff`: `ordChar = rank ↔ [AS-32] ∧ [AS-14]` (Perrin-Riou's theorem as recalled in SW
  Thm 6.2, with SW Lemma 4.2 and A-40). At an ordinary prime the same statement needs `[AS-33]` too.
* `bsdRank_of_supersingular`: `[AS-34] ∧ [AS-14] ∧ [AS-32] ∧ [AS-35] ⇒ BSDTrackA.BSDRank W`
  (any rank). No `[AS-33]`.
* `bsdRank_iff_of_supersingular`: modulo `[AS-34]` and `W2_ss` `[AS-35]`,
  `BSDRank W ↔ [AS-32] ∧ [AS-14]`; `bsdRank_iff_eigen_of_supersingular`: the same with
  "the eigen-height `h_α` is nondegenerate" for `[AS-32]`.
* `exists_leopoldtG_det_eq_zero`: at a `ℚ_p`-rational slope (the ordinary case) Leopoldt_G alone
  does not give a nondegenerate height; this is why the bit is needed there.

The theorems are deductions from named hypotheses; the identification of the abstract data with the
true objects is a citation (fields of `SupersingularInputs`), not a Lean check. Nothing here goes
beyond analytic rank `≤ 1`: `[AS-35]` is BSD-hard.
-/

open Matrix Module TensorProduct

namespace BsdExp.SupersingularRoute

/-- **The known inputs at a good supersingular prime `p`**, as properties of the abstract data:

* `card_eq`: `ι` indexes a basis of `W(ℚ) ⊗ ℚ`.
* `symm`: the height `h_η` is symmetric.
* `perrinRiou`: `ord_{T=0} f_E = rank ↔ Reg_p ≠ 0 ∧ Ш(W/ℚ)[p^∞]` finite. Perrin-Riou's theorem in
  the form of Stein–Wuthrich, Math. Comp. 82 (2013) Thm 6.2 (read through a proxy in A-40, §1),
  with `Reg_p ≠ 0` written as "the pencil polynomial `t ↦ det (X - t ℓℓᵀ)` is nonzero": by SW
  Lemma 4.2 the two coordinates of the `D_p`-valued regulator in the basis `(ω, η)` are the two
  coefficients of this degree-`≤ 1` polynomial up to sign and the factor `[ω, ν]^{r-1}` (A-40 §2,
  checked numerically on 6 of 17 cases in `trackA/a40/ss_reg_check.py`; not an independent
  check). -/
structure SupersingularInputs (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (ℓ : ι → ℚ_[p]) (X : Matrix ι ι ℚ_[p])
    {Sel : Type*} [AddCommGroup Sel] [Module ℚ_[p] Sel]
    (kummer : ℚ_[p] ⊗[ℤ] W.toAffine.Point →ₗ[ℚ_[p]] Sel) (ordChar : ℕ∞) : Prop where
  card_eq : Fintype.card ι = BSDTrackA.mwRank W
  symm : Xᵀ = X
  perrinRiou : ordChar = BSDTrackA.mwRank W ↔
    (BSDTrackA.SplittingPencil.pencilPoly X (-vecMulVec ℓ ℓ) ≠ 0 ∧
      Conj.ShaPrimaryFinite W kummer)

variable {W : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ℓ : ι → ℚ_[p]} {X : Matrix ι ι ℚ_[p]} {Sel : Type*} [AddCommGroup Sel] [Module ℚ_[p] Sel]
  {kummer : ℚ_[p] ⊗[ℤ] W.toAffine.Point →ₗ[ℚ_[p]] Sel} {ordChar ordLp : ℕ∞}

/-- **`ord f_E = rank ⇔ Leopoldt_G ∧ Ш[p^∞]` finite** at a supersingular prime (A-40 §0.4). The
unit-root bit `[AS-33]` does not appear. -/
theorem order_eq_iff (hI : SupersingularInputs W p ℓ X kummer ordChar) :
    ordChar = BSDTrackA.mwRank W ↔ Conj.LeopoldtG ℓ X ∧ Conj.ShaPrimaryFinite W kummer := by
  rw [hI.perrinRiou, ← Supersingular.leopoldtG_iff_pencilPoly_ne_zero ℓ X hI.symm]

/-- **Supersingular `p`-adic BSD, rank part**: `[AS-34] ∧ [AS-14] ∧ [AS-32] ⇒ ord L_p = rank`. -/
theorem padicBSD_of_supersingular (hI : SupersingularInputs W p ℓ X kummer ordChar)
    (hMC : Conj.MainConjSSOrder ordChar ordLp) (hSha : Conj.ShaPrimaryFinite W kummer)
    (hG : Conj.LeopoldtG ℓ X) : ordLp = BSDTrackA.mwRank W := by
  have hMC' : ordLp = ordChar := hMC
  rw [hMC']
  exact (order_eq_iff hI).2 ⟨hG, hSha⟩

/-- **Main theorem (L-13).** At a good supersingular prime, the order part of the main conjecture
`[AS-34]`, finiteness of `Ш[p^∞]` `[AS-14]`, Leopoldt_G `[AS-32]` and `W2_ss` `[AS-35]` give the
rank part of BSD for `W`, for any rank. Compared with `BsdExp.PadicRoute.bsdRank_of_padic`
(ordinary), Schneider `[AS-13] = [AS-32] ∧ [AS-33]` is replaced by `[AS-32]` alone. -/
theorem bsdRank_of_supersingular (hI : SupersingularInputs W p ℓ X kummer ordChar)
    (hMC : Conj.MainConjSSOrder ordChar ordLp) (hSha : Conj.ShaPrimaryFinite W kummer)
    (hG : Conj.LeopoldtG ℓ X) (hW2 : Conj.W2OrdSS W ordLp) : BSDTrackA.BSDRank W := by
  obtain ⟨f, hf, hL, hord⟩ := hW2
  exact ⟨f, hf, hL, by rw [hord, padicBSD_of_supersingular hI hMC hSha hG]⟩

/-- **Converse.** Modulo `[AS-34]` and `W2_ss` `[AS-35]`, the rank part of BSD for `W` is
equivalent to `[AS-32] ∧ [AS-14]`. -/
theorem bsdRank_iff_of_supersingular (hI : SupersingularInputs W p ℓ X kummer ordChar)
    (hMC : Conj.MainConjSSOrder ordChar ordLp) (hW2 : Conj.W2OrdSS W ordLp) :
    BSDTrackA.BSDRank W ↔ Conj.LeopoldtG ℓ X ∧ Conj.ShaPrimaryFinite W kummer := by
  have hMC' : ordLp = ordChar := hMC
  obtain ⟨f, hf, hL, hord⟩ := hW2
  rw [← order_eq_iff hI, ← hMC', ← hord]
  constructor
  · rintro ⟨g, hg, hgL, hgord⟩
    obtain rfl := PadicRoute.continuation_unique hf hL hg hgL
    exact hgord
  · intro h
    exact ⟨f, hf, hL, h⟩

/-- **The eigen-height form.** For a slope `κ` in an extension `L/ℚ_p` moved by an automorphism
(the Frobenius eigen-slope `κ_α`, `L = ℚ_p(α)`), modulo `[AS-34]` and `[AS-35]`:
`BSDRank W ↔ (h_α nondegenerate) ∧ [AS-14]`. -/
theorem bsdRank_iff_eigen_of_supersingular {L : Type*} [Field L] [Algebra ℚ_[p] L]
    (hI : SupersingularInputs W p ℓ X kummer ordChar)
    (hMC : Conj.MainConjSSOrder ordChar ordLp) (hW2 : Conj.W2OrdSS W ordLp)
    (σ : L ≃ₐ[ℚ_[p]] L) {κ : L} (hκ : σ κ ≠ κ) :
    BSDTrackA.BSDRank W ↔
      (X.map (algebraMap ℚ_[p] L) - κ • vecMulVec (fun i => algebraMap ℚ_[p] L (ℓ i))
        (fun i => algebraMap ℚ_[p] L (ℓ i))).det ≠ 0 ∧ Conj.ShaPrimaryFinite W kummer := by
  rw [bsdRank_iff_of_supersingular hI hMC hW2,
    Supersingular.leopoldtG_iff_det_ne_zero_of_conj ℓ X hI.symm σ hκ]

/-- **At a rational slope the bit is needed** (no hypotheses): for `r = 1`, `ℓ = 1`, `X = 1`,
Leopoldt_G holds but the height at the slope `κ = 1 ∈ ℚ` is degenerate. At a good ordinary prime
the unit-root slope is `ℚ_p`-rational, so `[AS-32]` alone does not give `[AS-13]` there. -/
theorem exists_leopoldtG_det_eq_zero :
    ∃ (ℓ : Fin 1 → ℚ) (X : Matrix (Fin 1) (Fin 1) ℚ), Xᵀ = X ∧ Conj.LeopoldtG ℓ X ∧
      (X - (1 : ℚ) • vecMulVec ℓ ℓ).det = 0 := by
  refine ⟨fun _ => 1, 1, Matrix.transpose_one, ?_, ?_⟩
  · exact LeopoldtG.leopoldtG_of_unique _ _ one_ne_zero
  · rw [Matrix.det_fin_one]
    simp [vecMulVec_apply]

end BsdExp.SupersingularRoute
