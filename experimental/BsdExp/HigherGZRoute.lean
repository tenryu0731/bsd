import BsdExp.DepthLadder
import BsdExp.ConjecturesHigherGZ

/-!
# X-19: a uniform number-field higher Gross–Zagier formula and the depth ladder

S-38 found (z3; `BsdExp.DepthUniform` for the Lean version on the integer model) that the `D`
side of the walls map — the rungs `D_d = [AS-31]` (`Conj.W2OrdDepth d`) of the depth ladder —
cannot be reached from inputs of bounded depth: the input must be uniform in the depth. This
file states such a uniform input on the real data of `BsdExp.PadicRoute` (an entire continuation
`f` of `L(W,s)`, `ord_{s=1} f`, `Sel = V_p Sel_{p^∞}(W/ℚ)`, `L_p`) and proves what it gives.
The class `z_d` is abstract data (`BsdExp/ConjecturesHigherGZ.lean`).

Results (every result assumes the conjectures named in its hypotheses):
* `finrank_sel_le_order_of_kato` — `r_p ≤ ord_{T=0} L_p` from Kato `[AS-11]` and the known
  inputs (control theorem), with no `[AS-27]`/`[AS-28]`.
* **`D` side.** `order_le_finrank_of_formula_selClass` (`[AS-38] ∧ [AS-42]`) and
  `order_le_finrank_of_nonIso_converse` (`[AS-39] ∧ [AS-41]`, with `p`-parity `[AS-30]`) give
  `ord_∞ ≤ r_p`; then `w2OrdDepth_of_order_le_finrank` gives **every rung** `D_d`, and
  `w2OrdGe_of_order_le_finrank` gives `[AS-18]`.
* **`(Σ)` side.** `finrank_le_order_of_formula_upper` (`[AS-38] ∧ [AS-40]`) gives `r_p ≤ ord_∞`,
  hence `rank ≤ ord_∞` (`mwRank_le_order_of_formula_upper`), and no rung (the integer model
  `BsdExp.DepthUniform.formula_upper_not_D`).
* **The package.** `Conj.NumberFieldHigherGZ` gives `ord_∞ = r_p` (`order_eq_finrank_of_hgz`),
  every rung (`w2OrdDepth_of_hgz`) and, with `[AS-14]`, `BSDTrackA.BSDRank W`
  (`bsdRank_of_hgz_sha`).
* **The converse, modulo the `p`-adic inputs.** `exists_class_iff_order_le` — some class satisfies
  `[AS-38] ∧ [AS-42]` iff `ord_∞ ≤ r_p` for every continuation (the class is
  `z_d := "some continuation has order d"`); `exists_class_of_depth_ladder` — every rung,
  `[AS-19]`, `[AS-21]`, `[AS-27]`, `[AS-28]` give such a class. So, modulo `[AS-27] ∧ [AS-28]`
  (and the known theorems), **the whole depth ladder is equivalent to the existence of a class with
  `[AS-38] ∧ [AS-42]`, i.e. to `ord_∞ ≤ r_p` in every rank** (`depth_ladder_iff_exists_class`).

What is *not* claimed: no conjecture here is proved, no new case of BSD is obtained, and the
existence of a class is a reformulation (`z_d := …` makes it the statement `ord_∞ ≤ r_p`). The
content is the bookkeeping: which coupling of the higher Gross–Zagier relations carries the `D`
side (formula with the class in Selmer, or non-isotropy with the Kolyvagin converse) and which
does not (formula with the Kolyvagin bound).
-/

namespace BsdExp.HigherGZRoute

open Module TensorProduct BsdExp.PadicRoute

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℚ}
  {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
  {Sel : Type*} [AddCommGroup Sel] [Module ℚ_[p] Sel]
  {T : Module.End ℚ_[p] V} {charSeries Lp : PowerSeries ℤ_[p]}
  {kummer : ℚ_[p] ⊗[ℤ] W.toAffine.Point →ₗ[ℚ_[p]] Sel}
  {height : LinearMap.BilinForm ℚ_[p] (ℚ_[p] ⊗[ℤ] W.toAffine.Point)}
  {z : ℕ → Prop}

/-! ### The Selmer corank against `L_p` and the rank -/

/-- Under the known inputs, `r_p = dim (X_∞)_Γ ⊗ ℚ_p` (control theorem). -/
theorem finrank_sel_eq_quot (hI : IwasawaInputs W p T charSeries kummer height) :
    finrank ℚ_[p] Sel = finrank ℚ_[p] (V ⧸ LinearMap.range T) := by
  obtain ⟨ctrl, _, _, _, _⟩ := hI.bockstein
  rw [ctrl.finrank_eq, Subspace.dual_finrank_eq]

/-- **Kato ⇒ `r_p ≤ ord_{T=0} L_p`** (control and Kato's divisibility `[AS-11]`; no `[AS-27]` or
`[AS-28]`). -/
theorem finrank_sel_le_order_of_kato (hI : IwasawaInputs W p T charSeries kummer height)
    (hK : Conj.KatoDivisibility charSeries Lp) : (finrank ℚ_[p] Sel : ℕ∞) ≤ Lp.order := by
  have h2 := BsdB.TateSkeleton.finrank_quotient_range_le_rootMultiplicity_zero T
  obtain ⟨q, hq⟩ := order_eq_of_kato hK
  rw [hq, order_charSeries hI, finrank_sel_eq_quot hI]
  exact le_trans (by exact_mod_cast h2) le_self_add

/-- `rank W(ℚ) ≤ r_p` (Kummer map, under the known inputs). -/
theorem mwRank_le_finrank_sel (hI : IwasawaInputs W p T charSeries kummer height) :
    BSDTrackA.mwRank W ≤ finrank ℚ_[p] Sel := by
  obtain ⟨_, ι, _, _, _⟩ := hI.bockstein
  haveI : FiniteDimensional ℚ_[p] Sel := ι.symm.finiteDimensional
  rw [finrank_sel_eq_quot hI]
  exact (mwRank_le_finrank_quot_le hI).1

/-! ### The `D` side: `ord_∞ ≤ r_p` -/

/-- **Formula `[AS-38]` and the class in `∧^d V_p Sel` `[AS-42]` give `ord_∞ ≤ r_p`.** -/
theorem order_le_finrank_of_formula_selClass (hF : Conj.HigherGZFormula W z)
    (hS : Conj.HigherSelmerClass p W Sel z) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) {m : ℕ} (hm : analyticOrderAt f 1 = m) :
    m ≤ finrank ℚ_[p] Sel :=
  hS f hf hL m m hm rfl le_rfl (hF f hf hL m hm)

/-- **Non-isotropy `[AS-39]` and the Kolyvagin converse `[AS-41]` give `ord_∞ ≤ r_p`** (with
`p`-parity `[AS-30]`, a known theorem). F-29's route. -/
theorem order_le_finrank_of_nonIso_converse (hN : Conj.HigherGZNonIsotropy W z)
    (hC : Conj.HigherKolyvaginConverse p W Sel z) (hPar : Conj.SelmerParity p W Sel)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    {m : ℕ} (hm : analyticOrderAt f 1 = m) : m ≤ finrank ℚ_[p] Sel := by
  have hp := hPar f hf hL m hm
  by_contra h
  have hlt : finrank ℚ_[p] Sel ≤ m := by omega
  have := hN f hf hL (finrank ℚ_[p] Sel) m hm hp.symm hlt
    (hC f hf hL (finrank ℚ_[p] Sel) m hm hp.symm hlt rfl)
  omega

/-- **`ord_∞ ≤ r_p` for every continuation gives every rung `D_d`** (with Kato `[AS-11]`). -/
theorem w2OrdDepth_of_order_le_finrank (hI : IwasawaInputs W p T charSeries kummer height)
    (hK : Conj.KatoDivisibility charSeries Lp)
    (h : ∀ f : ℂ → ℂ, Differentiable ℂ f → (∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) →
      ∀ m : ℕ, analyticOrderAt f 1 = m → m ≤ finrank ℚ_[p] Sel) (d : ℕ) :
    Conj.W2OrdDepth d W Lp := by
  intro f hf hL m hm _ hdm
  have h1 : ((d + 1 : ℕ) : ℕ∞) ≤ (finrank ℚ_[p] Sel : ℕ∞) :=
    by exact_mod_cast hdm.trans (h f hf hL m hm)
  exact h1.trans (finrank_sel_le_order_of_kato hI hK)

/-- `ord_∞ ≤ r_p` gives `[AS-18]` (with Kato), for a continuation of finite order. -/
theorem w2OrdGe_of_order_le_finrank (hI : IwasawaInputs W p T charSeries kummer height)
    (hK : Conj.KatoDivisibility charSeries Lp)
    (h : ∀ f : ℂ → ℂ, Differentiable ℂ f → (∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) →
      ∀ m : ℕ, analyticOrderAt f 1 = m → m ≤ finrank ℚ_[p] Sel)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    {m : ℕ} (hm : analyticOrderAt f 1 = m) : Conj.W2OrdGe W Lp := by
  refine ⟨f, hf, hL, ?_⟩
  rw [hm]
  have h1 : (m : ℕ∞) ≤ (finrank ℚ_[p] Sel : ℕ∞) := by exact_mod_cast h f hf hL m hm
  exact h1.trans (finrank_sel_le_order_of_kato hI hK)

/-- **Every rung from formula `[AS-38]` and the class in Selmer `[AS-42]`** (with Kato). -/
theorem w2OrdDepth_of_formula_selClass (hI : IwasawaInputs W p T charSeries kummer height)
    (hK : Conj.KatoDivisibility charSeries Lp) (hF : Conj.HigherGZFormula W z)
    (hS : Conj.HigherSelmerClass p W Sel z) (d : ℕ) : Conj.W2OrdDepth d W Lp :=
  w2OrdDepth_of_order_le_finrank hI hK
    (fun _ hf hL _ hm => order_le_finrank_of_formula_selClass hF hS hf hL hm) d

/-- **Every rung from non-isotropy `[AS-39]` and the Kolyvagin converse `[AS-41]`** (with Kato
and `p`-parity). -/
theorem w2OrdDepth_of_nonIso_converse (hI : IwasawaInputs W p T charSeries kummer height)
    (hK : Conj.KatoDivisibility charSeries Lp) (hN : Conj.HigherGZNonIsotropy W z)
    (hC : Conj.HigherKolyvaginConverse p W Sel z) (hPar : Conj.SelmerParity p W Sel) (d : ℕ) :
    Conj.W2OrdDepth d W Lp :=
  w2OrdDepth_of_order_le_finrank hI hK
    (fun _ hf hL _ hm => order_le_finrank_of_nonIso_converse hN hC hPar hf hL hm) d

/-! ### The `(Σ)` side: `r_p ≤ ord_∞` -/

/-- **Formula `[AS-38]` and the Kolyvagin bound `[AS-40]` give `r_p ≤ ord_∞`.** -/
theorem finrank_le_order_of_formula_upper (hF : Conj.HigherGZFormula W z)
    (hU : Conj.HigherKolyvaginUpper p W Sel z) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) {m : ℕ} (hm : analyticOrderAt f 1 = m) :
    finrank ℚ_[p] Sel ≤ m :=
  hU f hf hL m m hm rfl le_rfl (hF f hf hL m hm)

/-- Formula `[AS-38]` and the Kolyvagin bound `[AS-40]` give `rank ≤ ord_∞` (the BSD-hard
half). -/
theorem mwRank_le_order_of_formula_upper (hI : IwasawaInputs W p T charSeries kummer height)
    (hF : Conj.HigherGZFormula W z) (hU : Conj.HigherKolyvaginUpper p W Sel z) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) {m : ℕ}
    (hm : analyticOrderAt f 1 = m) : BSDTrackA.mwRank W ≤ m :=
  (mwRank_le_finrank_sel hI).trans (finrank_le_order_of_formula_upper hF hU hf hL hm)

/-! ### The package -/

/-- **The uniform package gives `ord_∞ = r_p`.** -/
theorem order_eq_finrank_of_hgz (h : Conj.NumberFieldHigherGZ p W Sel z) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) {m : ℕ}
    (hm : analyticOrderAt f 1 = m) : m = finrank ℚ_[p] Sel :=
  le_antisymm (order_le_finrank_of_formula_selClass h.1 h.2.2 hf hL hm)
    (finrank_le_order_of_formula_upper h.1 h.2.1 hf hL hm)

/-- The uniform package gives every rung of the depth ladder (with Kato). -/
theorem w2OrdDepth_of_hgz (hI : IwasawaInputs W p T charSeries kummer height)
    (hK : Conj.KatoDivisibility charSeries Lp) (h : Conj.NumberFieldHigherGZ p W Sel z)
    (d : ℕ) : Conj.W2OrdDepth d W Lp :=
  w2OrdDepth_of_formula_selClass hI hK h.1 h.2.2 d

/-- **The uniform package and `Ш[p^∞]` finite `[AS-14]` give the rank part of BSD**, for a curve
with an entire continuation of finite order at `s = 1`. -/
theorem bsdRank_of_hgz_sha (hI : IwasawaInputs W p T charSeries kummer height)
    (h : Conj.NumberFieldHigherGZ p W Sel z) (hSha : Conj.ShaPrimaryFinite W kummer)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    {m : ℕ} (hm : analyticOrderAt f 1 = m) : BSDTrackA.BSDRank W := by
  have e := (LinearEquiv.ofBijective kummer ⟨hI.kummer_injective, hSha⟩).finrank_eq
  rw [finrank_tensor_point] at e
  refine ⟨f, hf, hL, ?_⟩
  rw [hm, order_eq_finrank_of_hgz h hf hL hm, ← e]

/-! ### The converse, modulo the `p`-adic inputs -/

/-- **The class is bookkeeping**: some class satisfies the formula `[AS-38]` and lies in Selmer
`[AS-42]` iff `ord_∞ ≤ r_p` for every continuation of finite order (take
`z d := ∃ f, (continuation) ∧ ord_{s=1} f = d`). -/
theorem exists_class_iff_order_le :
    (∃ z : ℕ → Prop, Conj.HigherGZFormula W z ∧ Conj.HigherSelmerClass p W Sel z) ↔
      ∀ f : ℂ → ℂ, Differentiable ℂ f → (∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) →
        ∀ m : ℕ, analyticOrderAt f 1 = m → m ≤ finrank ℚ_[p] Sel := by
  constructor
  · rintro ⟨z, hF, hS⟩ f hf hL m hm
    exact order_le_finrank_of_formula_selClass hF hS hf hL hm
  · intro h
    refine ⟨fun d => ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ s : ℂ, 3 / 2 < s.re → g s = W.LSeries s) ∧ analyticOrderAt g 1 = d, ?_, ?_⟩
    · intro f hf hL d hd
      exact ⟨f, hf, hL, hd⟩
    · rintro f hf hL d m hm - - ⟨g, hg, hgL, hgd⟩
      rw [← continuation_unique hf hL hg hgL, hm] at hgd
      have hmd : m = d := by exact_mod_cast hgd
      rw [← hmd]
      exact h f hf hL m hm

/-- **Every rung gives a class** with `[AS-38] ∧ [AS-42]`, modulo `[AS-27]` and `[AS-28]` (and the
known `[AS-19]`, `[AS-21]`), through `BsdExp.PadicRoute.order_le_finrank_sel_of_depth`. -/
theorem exists_class_of_depth_ladder (hI : IwasawaInputs W p T charSeries kummer height)
    (hSU : Conj.SUDivisibility charSeries Lp) (hJ : Conj.SelmerNoJordan T)
    (hInt : Conj.W2OrdInterp W Lp) (hPar : Conj.W2OrdParity W Lp)
    (hD : ∀ d, Conj.W2OrdDepth d W Lp) :
    ∃ z : ℕ → Prop, Conj.HigherGZFormula W z ∧ Conj.HigherSelmerClass p W Sel z :=
  exists_class_iff_order_le.2 fun _ hf hL _ hm =>
    order_le_finrank_sel_of_depth hI hSU hJ hInt hPar hf hL hm (hD _)

/-- **The depth ladder is the `D` side of a uniform higher Gross–Zagier formula**, modulo the
`p`-adic inputs: given the known inputs, Kato `[AS-11]`, `[AS-19]`, `[AS-21]`, and the `p`-adic
`[AS-27]`, `[AS-28]`, every rung `D_d` holds iff some class satisfies the formula `[AS-38]` and
lies in `∧^d V_p Sel` `[AS-42]` at every depth (iff `ord_∞ ≤ r_p` in every rank). -/
theorem depth_ladder_iff_exists_class (hI : IwasawaInputs W p T charSeries kummer height)
    (hK : Conj.KatoDivisibility charSeries Lp) (hSU : Conj.SUDivisibility charSeries Lp)
    (hJ : Conj.SelmerNoJordan T) (hInt : Conj.W2OrdInterp W Lp)
    (hPar : Conj.W2OrdParity W Lp) :
    (∀ d, Conj.W2OrdDepth d W Lp) ↔
      ∃ z : ℕ → Prop, Conj.HigherGZFormula W z ∧ Conj.HigherSelmerClass p W Sel z :=
  ⟨exists_class_of_depth_ladder hI hSU hJ hInt hPar,
    fun ⟨_, hF, hS⟩ d => w2OrdDepth_of_formula_selClass hI hK hF hS d⟩

end BsdExp.HigherGZRoute
