import BsdExp.ConjecturesParity
import BsdExp.Witnesses

/-!
# X-29: what gives the rank parity, and what does not

Campaign X-29 (`bsd-research/review/S-57-tickets.md` §3 and `review/X-29-parity-inventory.md`,
project files) takes stock of the conjectures that give the rank parity
`rank W(ℚ) ≡ ord_{s=1} L(W,s) (mod 2)` (`[AS-54]`, the per-curve form of `[AS-02]`).

Write `Sel = V_p Sel_{p^∞}(W/ℚ)` (a `RemainingForm.SelmerSide`), `r_p = dim Sel` and
`δ_p = dim V_p Ш[p^∞] = dim (Sel ⧸ range kummer)`, so that `r_p = rank + δ_p`
(`finrank_sel_eq`). Given the `p`-parity theorem `[AS-30]` (`r_p ≡ ord`, Dokchitser–Dokchitser):

* `rankParityAt_iff_shaDivEven`: the rank parity is exactly the evenness of `δ_p` (`[AS-55]`);
* `shaDivEven_iff_of_two_primes`: so the parity of `δ_p` does not depend on `p`;
* `rankParityAt_of_sha`: `O1_p` (`[AS-14]`) gives the rank parity;
* `rankParityAt_of_shaAltForm`: a non-degenerate skew form on `V_p Ш` (`[AS-56]`) gives it, and
  as a bare existence statement `[AS-56]` is *equivalent* to `[AS-55]`
  (`shaAltForm_iff_shaDivEven`);
* `rankParityAt_of_parity`: the global parity conjecture `[AS-02]` gives `[AS-54]` for each curve.

**Relative non-implication** (`parity_world`): if `L(W,s)` had an entire continuation of order
`rank + k` with `k` odd, the world of excess `k` of `BsdExp.Witnesses` would satisfy every
Selmer-level, Iwasawa and higher Gross–Zagier statement of the zone — `IwasawaInputs`,
`[AS-11]`, `[AS-12]`, `[AS-13]`, `[AS-15]`, `[AS-27]`, `[AS-28]`, the semisimplicity of the
Iwasawa operator (the specialisation of Greenberg's Conjecture 1.12 used in X-16), `[AS-29]`,
`[AS-30]`, `[AS-38]`–`[AS-42]` — while `[AS-14]`, `[AS-55]`, `[AS-56]` and the rank parity
`[AS-54]` fail. These hypotheses see `Sel` and `W(ℚ)` but not the parity of the cokernel of the
Kummer map. As in `Witnesses.remaining_world` (F-40 M6), the order hypothesis is one that BSD
predicts is never satisfied: this is a non-implication *relative to* that hypothesis, not a
claim that the rank parity fails for any curve.
-/

open Module TensorProduct

namespace BsdExp.RankParity

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℚ}

/-- `r_p = rank W(ℚ) + δ_p`, with `δ_p = dim (Sel ⧸ range kummer)` (`dim V_p Ш[p^∞]`). -/
theorem finrank_sel_eq (S : RemainingForm.SelmerSide W p) :
    finrank ℚ_[p] S.Sel =
      BSDTrackA.mwRank W + finrank ℚ_[p] (S.Sel ⧸ LinearMap.range S.kummer) := by
  have : FiniteDimensional ℚ_[p] (ℚ_[p] ⊗[ℤ] W.toAffine.Point) :=
    Module.Finite.of_injective S.kummer S.kummer_injective
  have h1 := (LinearMap.range S.kummer).finrank_quotient_add_finrank
  have h2 := LinearMap.finrank_range_of_inj S.kummer_injective
  have h3 := PadicRoute.finrank_tensor_point W ℚ_[p]
  omega

/-- **`p`-parity and `δ_p` even give the rank parity.** -/
theorem rankParityAt_of_shaDivEven (S : RemainingForm.SelmerSide W p)
    (hSP : Conj.SelmerParity p W S.Sel) (hE : Conj.ShaDivEven W S.kummer) :
    Conj.RankParityAt W := by
  intro f hf hL m hm
  have h1 := hSP f hf hL m hm
  rw [finrank_sel_eq S] at h1
  obtain ⟨k, hk⟩ := hE
  omega

/-- **Conversely**, given an entire continuation of finite order at `s = 1`, `p`-parity and the
rank parity give `δ_p` even. -/
theorem shaDivEven_of_rankParityAt (S : RemainingForm.SelmerSide W p)
    (hSP : Conj.SelmerParity p W S.Sel) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) {m : ℕ} (hm : analyticOrderAt f 1 = m)
    (hR : Conj.RankParityAt W) : Conj.ShaDivEven W S.kummer := by
  have h1 := hSP f hf hL m hm
  have h2 := hR f hf hL m hm
  rw [finrank_sel_eq S] at h1
  exact Nat.even_iff.2 (by omega)

/-- **Given `p`-parity `[AS-30]`, the rank parity `[AS-54]` is exactly `δ_p` even `[AS-55]`**
(for a curve whose L-function has an entire continuation of finite order at `s = 1`). -/
theorem rankParityAt_iff_shaDivEven (S : RemainingForm.SelmerSide W p)
    (hSP : Conj.SelmerParity p W S.Sel) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) {m : ℕ} (hm : analyticOrderAt f 1 = m) :
    Conj.RankParityAt W ↔ Conj.ShaDivEven W S.kummer :=
  ⟨shaDivEven_of_rankParityAt S hSP hf hL hm, rankParityAt_of_shaDivEven S hSP⟩

/-- **The parity of `δ_p` does not depend on `p`** (given `p`- and `q`-parity). -/
theorem shaDivEven_iff_of_two_primes {q : ℕ} [Fact q.Prime] (S : RemainingForm.SelmerSide W p)
    (T : RemainingForm.SelmerSide W q) (hSP : Conj.SelmerParity p W S.Sel)
    (hTP : Conj.SelmerParity q W T.Sel) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) {m : ℕ} (hm : analyticOrderAt f 1 = m) :
    Conj.ShaDivEven W S.kummer ↔ Conj.ShaDivEven W T.kummer :=
  (rankParityAt_iff_shaDivEven S hSP hf hL hm).symm.trans
    (rankParityAt_iff_shaDivEven T hTP hf hL hm)

/-- **`O1_p` gives the rank parity** (with `p`-parity). -/
theorem rankParityAt_of_sha (S : RemainingForm.SelmerSide W p)
    (hSP : Conj.SelmerParity p W S.Sel) (hSha : Conj.ShaPrimaryFinite W S.kummer) :
    Conj.RankParityAt W := by
  refine rankParityAt_of_shaDivEven S hSP ?_
  have h1 := (RemainingForm.sha_iff_finrank_eq S).1 hSha
  have h2 := finrank_sel_eq S
  exact Nat.even_iff.2 (by omega)

/-- `[AS-56]` gives `[AS-55]` (a non-degenerate skew form forces even dimension). -/
theorem shaDivEven_of_shaAltForm (S : RemainingForm.SelmerSide W p)
    (h : Conj.ShaAltForm W S.kummer) : Conj.ShaDivEven W S.kummer := by
  obtain ⟨B, hB, hnd⟩ := h
  exact BsdB.AltFormParity.even_finrank_of_skew_nondegenerate two_ne_zero hB hnd

/-- `[AS-55]` gives `[AS-56]` (the standard symplectic form in a basis). -/
theorem shaAltForm_of_shaDivEven (S : RemainingForm.SelmerSide W p)
    (h : Conj.ShaDivEven W S.kummer) : Conj.ShaAltForm W S.kummer :=
  BsdB.AltFormParity.exists_skew_nondegenerate_of_even h

/-- **As an existence statement, a non-degenerate skew form on `V_p Ш` is no weaker than `δ_p`
even**: `[AS-56] ⇔ [AS-55]`. -/
theorem shaAltForm_iff_shaDivEven (S : RemainingForm.SelmerSide W p) :
    Conj.ShaAltForm W S.kummer ↔ Conj.ShaDivEven W S.kummer :=
  ⟨shaDivEven_of_shaAltForm S, shaAltForm_of_shaDivEven S⟩

/-- **A non-degenerate skew form on `V_p Ш` and `p`-parity give the rank parity.** -/
theorem rankParityAt_of_shaAltForm (S : RemainingForm.SelmerSide W p)
    (hSP : Conj.SelmerParity p W S.Sel) (h : Conj.ShaAltForm W S.kummer) :
    Conj.RankParityAt W :=
  rankParityAt_of_shaDivEven S hSP (shaDivEven_of_shaAltForm S h)

/-- **The global parity conjecture `[AS-02]` gives `[AS-54]` for every elliptic curve.** -/
theorem rankParityAt_of_parity (hP : Conj.Parity) (hW : W.IsElliptic) : Conj.RankParityAt W := by
  intro g hg hgL m hm
  obtain ⟨f, hf, hL, n, hn, hpar⟩ := hP W hW
  rw [Witnesses.order_eq_of_continuation hf hL hg hgL, hn] at hm
  have hnm : n = m := by exact_mod_cast hm
  rw [← hnm]
  exact hpar

/-! ### The world of odd excess -/

open Witnesses in
/-- **Relative non-implication** (X-29 (iii)). If `L(W,s)` had an entire continuation of order
`rank + k` with `k` odd, the world of excess `k` would satisfy the known inputs
`IwasawaInputs`, Kato's divisibility `[AS-11]`, the main conjecture `[AS-12]`, Schneider's
conjecture `[AS-13]`, Skinner–Urban's divisibility `[AS-27]`, the Selmer-form Schneider
conjecture `[AS-28]` with a semisimple (zero) Iwasawa operator, `W2-ord` `[AS-15]`, the
`p`-converse `[AS-29]`, `p`-parity `[AS-30]` and the higher Gross–Zagier relations
`[AS-38]`–`[AS-42]`, while `O1_p` `[AS-14]`, `δ_p` even `[AS-55]`, a non-degenerate skew form on
`V_p Ш` `[AS-56]` and the rank parity `[AS-54]` fail.

**Abstract data, not a real curve**: the order hypothesis is one that BSD predicts is never
satisfied, so this is a non-implication relative to it (F-40 M6), not a failure of the rank parity
for any curve. -/
theorem parity_world [W.IsElliptic] (hp : p ≠ 2) {k : ℕ} (hk : k % 2 = 1) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    (hm : analyticOrderAt f 1 = ((BSDTrackA.mwRank W + k : ℕ) : ℕ∞)) :
    PadicRoute.IwasawaInputs W p (0 : Module.End ℚ_[p] (SelW p W k)) (charW p W k)
        (kummerW p W k) (heightW p W k) ∧
      Conj.KatoDivisibility (charW p W k) (charW p W k) ∧ Conj.IMC (charW p W k) (charW p W k) ∧
      Conj.SUDivisibility (charW p W k) (charW p W k) ∧ Conj.Schneider W (heightW p W k) ∧
      Conj.SelmerNoJordan (0 : Module.End ℚ_[p] (SelW p W k)) ∧
      (0 : Module.End ℚ_[p] (SelW p W k)).IsSemisimple ∧
      Conj.W2Ord W (charW p W k) ∧ Conj.PConverseSelmer p W (SelW p W k) ∧
      Conj.SelmerParity p W (SelW p W k) ∧
      Conj.NumberFieldHigherGZ p W (SelW p W k) (zW (BSDTrackA.mwRank W + k)) ∧
      Conj.HigherGZNonIsotropy W (zW (BSDTrackA.mwRank W + k)) ∧
      Conj.HigherKolyvaginConverse p W (SelW p W k) (zW (BSDTrackA.mwRank W + k)) ∧
      ¬ Conj.ShaPrimaryFinite W (kummerW p W k) ∧ ¬ Conj.ShaDivEven W (kummerW p W k) ∧
      ¬ Conj.ShaAltForm W (kummerW p W k) ∧ ¬ Conj.RankParityAt W := by
  obtain ⟨h1, -, -, -, -, -, -, -, -, -, h11, h12, h13, h14, h15⟩ :=
    world_satisfies (p := p) k hf hL hm
  obtain ⟨k1, k2, k3, k4, k5⟩ := padic_world p W k
  have hdelta : finrank ℚ_[p] (SelW p W k ⧸ LinearMap.range (kummerW p W k)) = k := by
    have := finrank_sel_eq (selmerSideW p W k)
    have h' := finrank_selW p W k
    change finrank ℚ_[p] (SelW p W k) = _ + finrank ℚ_[p]
      (SelW p W k ⧸ LinearMap.range (kummerW p W k)) at this
    omega
  have hnotEven : ¬ Conj.ShaDivEven W (kummerW p W k) := by
    intro hE
    have h0 := Nat.even_iff.1 hE
    rw [hdelta] at h0
    omega
  refine ⟨iwasawaInputs_world p W hp k, k1, k2, k3, k4, k5, Module.End.isSemisimple_zero, h1,
    h11, h12, h13, h14, h15, fun h => ?_, hnotEven,
    fun h => hnotEven (shaDivEven_of_shaAltForm (selmerSideW p W k) h), fun hR => ?_⟩
  · have := (sha_world_iff p W k).1 h
    omega
  · have hR' := hR f hf hL (BSDTrackA.mwRank W + k) hm
    omega

end BsdExp.RankParity
