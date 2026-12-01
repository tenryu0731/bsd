import BsdExp.PadicRoute
import BsdExp.FactorDepth

/-!
# L-10: the depth ladder of the `(T)` half, joined to `PadicRoute`

`BsdExp.FactorDepth.κ d m par` is the lower bound for `ord_p` obtained from `ord_∞ = m` when the
`∞ → p` transfer of vanishing is known up to depth `d`. This file joins it to the `p`-adic route:

* `kappa_le_order`: `[AS-19] ∧ [AS-21] ∧ (D_j for 1 ≤ j ≤ d) ⇒ κ_d(m, m mod 2) ≤ ord_{T=0} L_p`,
  where `D_j` is the rung `[AS-31]` (`Conj.W2OrdDepth j`). By `FactorDepth.kappa_optimal` this is
  the best bound the ladder up to `d` gives.
* `w2OrdGe_of_depth_ladder`: the ladder up to `d` gives `[AS-18]` (`W2OrdGe`) when
  `ord_∞ ≤ d + 2` (and not beyond, `FactorDepth.kappa_lt_of_lt`). The known theorems give `d = 1`
  (`w2OrdGe_of_order_le_three_via_ladder`, the range `ord_∞ ≤ 3` of `w2OrdGe_of_order_le_three`);
  `[AS-23]` gives `d = 2` (`w2OrdGe_of_order_le_four_via_ladder`).
* Selmer form (`[AS-27] ∧ [AS-28]`, as in `order_le_finrank_sel`): `kappa_le_finrank_sel`,
  `order_le_finrank_sel_of_depth_ladder` (`ord_∞ ≤ d + 2 ⇒ ord_∞ ≤ r_p`) and, for any `r`,
  `order_le_finrank_sel_of_depth`: `ord_∞ = r ⇒ r ≤ r_p = dim V_p Sel_{p^∞}(W/ℚ)` from
  `[AS-19]`, `[AS-21]`, `[AS-27]`, `[AS-28]` and the single rung `D_{r-2}`.

**Indexing.** `d` is the depth of the derivative (as in `κ_d`). The rung `D_d` only matters for
the root number `ε = (-1)^d`, so for a fixed `ε` the rungs are `D_2, D_4, …` (`ε = +1`) and
`D_1, D_3, …` (`ε = -1`); the `k`-th rung for `ε = -1` is `D_{2k-1}` and reaches `ord_∞ ≤ 2k + 1`
(the "`2d + 1`" of the S-24 ticket counts rungs per `ε` in this way).

**Procedure 17 (what is new).** For one curve the ladder collapses: if `ord_∞ = m ≥ 3`, then
`[AS-18]` for `W` is equivalent to the single rung `D_{m-2}` for `W` given `[AS-19]` and `[AS-21]`
(`w2OrdGe_iff_depth`), and `[AS-18]` implies every rung (`w2OrdDepth_of_w2OrdGe`). So the ladder
is a decomposition of `[AS-18]`, not a weakening; its content is uniform in `W`: "every `W` of
analytic rank `≤ R`" needs exactly the rungs `D_j`, `j ≤ R - 2` (with the parity of each). The
Selmer form needs nothing beyond `[AS-27] ∧ [AS-28]` on top of the `p`-adic `(T)` half.
-/

namespace BsdExp.PadicRoute

open Module TensorProduct

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℚ}
  {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
  {Sel : Type*} [AddCommGroup Sel] [Module ℚ_[p] Sel]
  {T : Module.End ℚ_[p] V} {charSeries Lp : PowerSeries ℤ_[p]}
  {kummer : ℚ_[p] ⊗[ℤ] W.toAffine.Point →ₗ[ℚ_[p]] Sel}
  {height : LinearMap.BilinForm ℚ_[p] (ℚ_[p] ⊗[ℤ] W.toAffine.Point)}

/-- A lower bound in `ℕ∞` from its finite values. -/
theorem natCast_le_of_forall {b : ℕ∞} {k : ℕ} (h : ∀ n : ℕ, b = n → k ≤ n) : (k : ℕ∞) ≤ b := by
  induction b using ENat.recTopCoe with
  | top => exact le_top
  | coe n => exact_mod_cast h n rfl

/-! ### The rungs and the named inputs -/

/-- Depth `0` is interpolation `[AS-19]`. -/
theorem w2OrdDepth_zero_of_interp (hInt : Conj.W2OrdInterp W Lp) : Conj.W2OrdDepth 0 W Lp := by
  intro f hf hL m hm _ h1
  refine natCast_le_of_forall fun n hn => ?_
  have h0 : n = 0 → m = 0 := fun h => by
    have := (hInt f hf hL).2 (by rw [hn, h, Nat.cast_zero])
    rw [hm] at this
    exact_mod_cast this
  omega

/-- Depth `1` follows from `[AS-20]` (known for odd `p`). -/
theorem w2OrdDepth_one_of_heegner (hHeeg : Conj.W2OrdHeegner W Lp) : Conj.W2OrdDepth 1 W Lp := by
  intro f hf hL m hm _ h2
  have h := hHeeg f hf hL (by rw [hm]; exact_mod_cast (show 2 ≤ m by omega))
  refine natCast_le_of_forall fun n hn => ?_
  rw [hn] at h
  have : 2 ≤ n := by exact_mod_cast h
  omega

/-- `[AS-23]` gives depth `2`. -/
theorem w2OrdDepth_two_of_geFirstOpen (hGe4 : Conj.W2OrdGeFirstOpen W Lp) :
    Conj.W2OrdDepth 2 W Lp := by
  intro f hf hL m hm hpar h3
  have h4 : 4 ≤ m := by omega
  have h := hGe4 f hf hL m hm (by omega) h4
  refine natCast_le_of_forall fun n hn => ?_
  rw [hn] at h
  have : 4 ≤ n := by exact_mod_cast h
  omega

/-- Depth `2` and parity `[AS-21]` give `[AS-23]`. -/
theorem geFirstOpen_of_w2OrdDepth_two (hPar : Conj.W2OrdParity W Lp)
    (hD2 : Conj.W2OrdDepth 2 W Lp) : Conj.W2OrdGeFirstOpen W Lp := by
  intro f hf hL m hm heven h4
  have h3 := hD2 f hf hL m hm (by omega) (by omega)
  have key : ((4 : ℕ) : ℕ∞) ≤ Lp.order := natCast_le_of_forall fun n hn => by
    rw [hn] at h3
    have h3' : 2 + 1 ≤ n := by exact_mod_cast h3
    have := hPar f hf hL m n hm hn
    omega
  exact_mod_cast key

/-- **Depth `2` is `[AS-23]`** (given parity `[AS-21]`). -/
theorem w2OrdDepth_two_iff_geFirstOpen (hPar : Conj.W2OrdParity W Lp) :
    Conj.W2OrdDepth 2 W Lp ↔ Conj.W2OrdGeFirstOpen W Lp :=
  ⟨geFirstOpen_of_w2OrdDepth_two hPar, w2OrdDepth_two_of_geFirstOpen⟩

/-- `[AS-18]` gives every rung. -/
theorem w2OrdDepth_of_w2OrdGe (hGe : Conj.W2OrdGe W Lp) (d : ℕ) : Conj.W2OrdDepth d W Lp := by
  intro f hf hL m hm _ hdm
  obtain ⟨g, hg, hgL, h⟩ := hGe
  obtain rfl := continuation_unique hf hL hg hgL
  rw [hm] at h
  exact le_trans (by exact_mod_cast hdm) h

/-! ### The ladder lemma -/

/-- **The ladder lemma.** Interpolation `[AS-19]`, parity `[AS-21]` and the rungs `D_j`
(`[AS-31]`) for `1 ≤ j ≤ d` give `κ_d(m, m mod 2) ≤ ord_{T=0} L_p` for `ord_{s=1} L(W,s) = m`.
The bound is optimal for these inputs (`FactorDepth.kappa_optimal`). -/
theorem kappa_le_order (hInt : Conj.W2OrdInterp W Lp) (hPar : Conj.W2OrdParity W Lp) {d : ℕ}
    (hD : ∀ j, 1 ≤ j → j ≤ d → Conj.W2OrdDepth j W Lp) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) {m : ℕ} (hm : analyticOrderAt f 1 = m) :
    (FactorDepth.κ d m (m % 2) : ℕ∞) ≤ Lp.order := by
  have h0 : Lp.order = 0 → m = 0 := fun h => by
    have := (hInt f hf hL).2 h
    rw [hm] at this
    exact_mod_cast this
  have hp : ∀ n : ℕ, Lp.order = n → m % 2 = n % 2 := fun n hn => hPar f hf hL m n hm hn
  have hs : ∀ j, 1 ≤ j → j ≤ d → j % 2 = m % 2 → j + 1 ≤ m → ((j + 1 : ℕ) : ℕ∞) ≤ Lp.order :=
    fun j h1 hj h2 h3 => hD j h1 hj f hf hL m hm h2.symm h3
  refine natCast_le_of_forall fun n hn => ?_
  exact FactorDepth.kappa_le_of_ladder d m n (fun h => h0 (by rw [hn, h, Nat.cast_zero]))
    (hp n hn) (fun j h1 hj h2 h3 => by
      have h := hs j h1 hj h2 h3
      rw [hn] at h
      exact_mod_cast h)

/-- **The ladder up to depth `d` gives `[AS-18]` for `ord_∞ ≤ d + 2`.** -/
theorem w2OrdGe_of_depth_ladder (hInt : Conj.W2OrdInterp W Lp) (hPar : Conj.W2OrdParity W Lp)
    {d : ℕ} (hD : ∀ j, 1 ≤ j → j ≤ d → Conj.W2OrdDepth j W Lp) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) {m : ℕ}
    (hm : analyticOrderAt f 1 = m) (hmd : m ≤ d + 2) : Conj.W2OrdGe W Lp := by
  refine ⟨f, hf, hL, ?_⟩
  have h := kappa_le_order hInt hPar hD hf hL hm
  rw [FactorDepth.kappa_eq_of_le d m hmd] at h
  rw [hm]
  exact h

/-- Consistency with L-08: the known theorems `[AS-19]`–`[AS-21]` are the ladder up to depth `1`,
and give `[AS-18]` for `ord_∞ ≤ 3` (`w2OrdGe_of_order_le_three`). -/
theorem w2OrdGe_of_order_le_three_via_ladder (hInt : Conj.W2OrdInterp W Lp)
    (hHeeg : Conj.W2OrdHeegner W Lp) (hPar : Conj.W2OrdParity W Lp) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) {m : ℕ}
    (hm : analyticOrderAt f 1 = m) (hm3 : m ≤ 3) : Conj.W2OrdGe W Lp :=
  w2OrdGe_of_depth_ladder (d := 1) hInt hPar
    (fun j h1 hj => by
      obtain rfl : j = 1 := by omega
      exact w2OrdDepth_one_of_heegner hHeeg) hf hL hm hm3

/-- Consistency with L-08: adding `[AS-23]` is the ladder up to depth `2`, and gives `[AS-18]`
for `ord_∞ ≤ 4` (`w2OrdGe_of_order_le_four`). -/
theorem w2OrdGe_of_order_le_four_via_ladder (hInt : Conj.W2OrdInterp W Lp)
    (hHeeg : Conj.W2OrdHeegner W Lp) (hPar : Conj.W2OrdParity W Lp)
    (hGe4 : Conj.W2OrdGeFirstOpen W Lp) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) {m : ℕ} (hm : analyticOrderAt f 1 = m)
    (hm4 : m ≤ 4) : Conj.W2OrdGe W Lp :=
  w2OrdGe_of_depth_ladder (d := 2) hInt hPar
    (fun j h1 hj => by
      rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
      · exact w2OrdDepth_one_of_heegner hHeeg
      · exact w2OrdDepth_two_of_geFirstOpen hGe4) hf hL hm hm4

/-! ### One curve: the ladder collapses to one rung -/

/-- **One rung suffices for one curve.** If `ord_∞ = m`, then `[AS-19]`, `[AS-21]` and the single
rung `D_{m-2}` give `[AS-18]` (for `m ≤ 2` the rung is not used). -/
theorem w2OrdGe_of_depth (hInt : Conj.W2OrdInterp W Lp) (hPar : Conj.W2OrdParity W Lp)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    {m : ℕ} (hm : analyticOrderAt f 1 = m) (hD : Conj.W2OrdDepth (m - 2) W Lp) :
    Conj.W2OrdGe W Lp := by
  refine ⟨f, hf, hL, ?_⟩
  rw [hm]
  have h0 : Lp.order = 0 → m = 0 := fun h => by
    have := (hInt f hf hL).2 h
    rw [hm] at this
    exact_mod_cast this
  have hp : ∀ n : ℕ, Lp.order = n → m % 2 = n % 2 := fun n hn => hPar f hf hL m n hm hn
  have hs : 3 ≤ m → ((m - 2 + 1 : ℕ) : ℕ∞) ≤ Lp.order := fun h3 =>
    hD f hf hL m hm (by omega) (by omega)
  refine natCast_le_of_forall fun n hn => ?_
  have h0' : n = 0 → m = 0 := fun h => h0 (by rw [hn, h, Nat.cast_zero])
  have hs' : 3 ≤ m → m - 2 + 1 ≤ n := fun h3 => by
    have h := hs h3
    rw [hn] at h
    exact_mod_cast h
  have := hp n hn
  omega

/-- **For one curve, `[AS-18]` is the single rung `D_{m-2}`** (given `[AS-19]` and `[AS-21]`).
So the ladder is a decomposition of `[AS-18]`, not a weakening; it has content uniformly in `W`. -/
theorem w2OrdGe_iff_depth (hInt : Conj.W2OrdInterp W Lp) (hPar : Conj.W2OrdParity W Lp)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    {m : ℕ} (hm : analyticOrderAt f 1 = m) :
    Conj.W2OrdGe W Lp ↔ Conj.W2OrdDepth (m - 2) W Lp :=
  ⟨fun h => w2OrdDepth_of_w2OrdGe h (m - 2), w2OrdGe_of_depth hInt hPar hf hL hm⟩

/-! ### The Selmer form (`[AS-27] ∧ [AS-28]`) -/

/-- **The ladder on the Selmer side.** With the Skinner–Urban divisibility `[AS-27]` and no Jordan
block at `T = 0` `[AS-28]`: `κ_d(m, m mod 2) ≤ r_p = dim V_p Sel_{p^∞}(W/ℚ)`. -/
theorem kappa_le_finrank_sel (hI : IwasawaInputs W p T charSeries kummer height)
    (hSU : Conj.SUDivisibility charSeries Lp) (hJ : Conj.SelmerNoJordan T)
    (hInt : Conj.W2OrdInterp W Lp) (hPar : Conj.W2OrdParity W Lp) {d : ℕ}
    (hD : ∀ j, 1 ≤ j → j ≤ d → Conj.W2OrdDepth j W Lp) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) {m : ℕ} (hm : analyticOrderAt f 1 = m) :
    FactorDepth.κ d m (m % 2) ≤ finrank ℚ_[p] Sel := by
  have h := (kappa_le_order hInt hPar hD hf hL hm).trans (order_le_finrank_sel hI hSU hJ)
  exact_mod_cast h

/-- The ladder up to depth `d`, `[AS-27]` and `[AS-28]` give `ord_∞ ≤ r_p` for `ord_∞ ≤ d + 2`. -/
theorem order_le_finrank_sel_of_depth_ladder (hI : IwasawaInputs W p T charSeries kummer height)
    (hSU : Conj.SUDivisibility charSeries Lp) (hJ : Conj.SelmerNoJordan T)
    (hInt : Conj.W2OrdInterp W Lp) (hPar : Conj.W2OrdParity W Lp) {d : ℕ}
    (hD : ∀ j, 1 ≤ j → j ≤ d → Conj.W2OrdDepth j W Lp) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) {m : ℕ} (hm : analyticOrderAt f 1 = m)
    (hmd : m ≤ d + 2) : m ≤ finrank ℚ_[p] Sel := by
  have h := kappa_le_finrank_sel hI hSU hJ hInt hPar hD hf hL hm
  rwa [FactorDepth.kappa_eq_of_le d m hmd] at h

/-- **Any rank, Selmer form, with every input named.** `ord_{s=1} L(W,s) = r` gives
`r ≤ dim V_p Sel_{p^∞}(W/ℚ)` from `[AS-19]`, `[AS-21]` (known), `[AS-27]` (known under
Skinner–Urban's hypotheses), `[AS-28]` (open, `p`-adic only) and the single rung `D_{r-2}`
(`[AS-31]`; known for `r ≤ 3`, open for `r ≥ 4`). -/
theorem order_le_finrank_sel_of_depth (hI : IwasawaInputs W p T charSeries kummer height)
    (hSU : Conj.SUDivisibility charSeries Lp) (hJ : Conj.SelmerNoJordan T)
    (hInt : Conj.W2OrdInterp W Lp) (hPar : Conj.W2OrdParity W Lp) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) {r : ℕ}
    (hr : analyticOrderAt f 1 = r) (hD : Conj.W2OrdDepth (r - 2) W Lp) :
    r ≤ finrank ℚ_[p] Sel := by
  obtain ⟨g, hg, hgL, h⟩ := w2OrdGe_of_depth hInt hPar hf hL hr hD
  obtain rfl := continuation_unique hf hL hg hgL
  rw [hr] at h
  have h' := h.trans (order_le_finrank_sel hI hSU hJ)
  exact_mod_cast h'

end BsdExp.PadicRoute
