import BsdExp.Conjectures

/-!
# X-12: `X₃⁻` from the `p`-converse and `p`-parity

I-09 (table row 12) and L-09 (`BsdExp.PadicRoute.three_le_finrank_sel_of_order_three`) derived
`X₃⁻` (`ord_{s=1} L(W,s) = 3 ⇒ r_p ≥ 3`, `r_p = dim V_p Sel_{p^∞}(W/ℚ)`) from the Skinner–Urban
divisibility `[AS-27]` and the open `p`-adic input `[AS-28]` (no Jordan block at `T = 0`).

X-12 shows that `[AS-27]` and `[AS-28]` are not needed. Two known theorems suffice:
* `[AS-30]` `p`-parity: `r_p ≡ ord_∞ mod 2` (Dokchitser–Dokchitser);
* `[AS-29]` the `p`-converse in Selmer form: `r_p ≤ 1 ⇒ ord_∞ = r_p`.

If `ord_∞ = m ≥ 2` and `r_p < 2 + (m mod 2)`, parity forces `r_p ≤ 1`, and then the `p`-converse
gives `ord_∞ = r_p < 2`, a contradiction. So the Selmer form of the known `(T)` range is
`r_p ≥ min(ord_∞, 2 + (ord_∞ mod 2))`. This is the same range as the `p`-adic form
`ord_p ≥ κ_1(ord_∞, ε)` (`BsdExp.FactorDepth`), and it also stops at depth `1`: for
`ord_∞ = 4` it gives only `r_p ≥ 2`. It is the route "through `∞` at depth `≤ 1`" of
I-09 §3.4 (b). It holds at every prime `p` where `[AS-29]` is known, so no "there exists `p`"
weakening of `[AS-28]` is needed.
-/

namespace BsdExp.SelmerConverse

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℚ} {Sel : Type*} [AddCommGroup Sel]
  [Module ℚ_[p] Sel]

/-- **The Selmer form of the known `(T)` range.** If `ord_{s=1} L(W,s) = m ≥ 2`, then
`r_p ≥ 2 + (m mod 2)`: `r_p ≥ 2` for even `m` and `r_p ≥ 3` for odd `m`. Assumes the known theorems
`[AS-29]` (`p`-converse, Selmer form) and `[AS-30]` (`p`-parity) at `p`. -/
theorem two_add_mod_le_finrank_sel (hC : Conj.PConverseSelmer p W Sel)
    (hP : Conj.SelmerParity p W Sel) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) {m : ℕ} (hm : analyticOrderAt f 1 = m)
    (h2 : 2 ≤ m) : 2 + m % 2 ≤ Module.finrank ℚ_[p] Sel := by
  have hpar := hP f hf hL m hm
  have hord : Module.finrank ℚ_[p] Sel ≤ 1 → m = Module.finrank ℚ_[p] Sel := fun hle => by
    have h := hC hle f hf hL
    rw [hm] at h
    exact_mod_cast h
  generalize Module.finrank ℚ_[p] Sel = r at hpar hord ⊢
  by_cases hle : r ≤ 1
  · have := hord hle
    omega
  · omega

/-- `ord_{s=1} L(W,s) = m ≤ 3 ⇒ m ≤ r_p`, from `[AS-29]` and `[AS-30]` at `p`. -/
theorem order_le_finrank_sel_of_order_le_three (hC : Conj.PConverseSelmer p W Sel)
    (hP : Conj.SelmerParity p W Sel) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) {m : ℕ} (hm : analyticOrderAt f 1 = m)
    (hm3 : m ≤ 3) : m ≤ Module.finrank ℚ_[p] Sel := by
  have hpar := hP f hf hL m hm
  have hord : Module.finrank ℚ_[p] Sel ≤ 1 → m = Module.finrank ℚ_[p] Sel := fun hle => by
    have h := hC hle f hf hL
    rw [hm] at h
    exact_mod_cast h
  generalize Module.finrank ℚ_[p] Sel = r at hpar hord ⊢
  by_cases hle : r ≤ 1
  · have := hord hle
    omega
  · omega

/-- **`X₃⁻` without `[AS-27]` and `[AS-28]`.** If `ord_{s=1} L(W,s) = 3`, then
`r_p = dim V_p Sel_{p^∞}(W/ℚ) ≥ 3`. Assumes only the known theorems `[AS-29]` (`p`-converse,
Selmer form; from a preprint, under its hypotheses such as `p ∤ 2N` good ordinary with `E[p]`
irreducible) and `[AS-30]` (`p`-parity). Compare `BsdExp.PadicRoute.three_le_finrank_sel_of_order_three`,
which uses `[AS-27]` and the open `[AS-28]`. -/
theorem three_le_finrank_sel_of_order_three (hC : Conj.PConverseSelmer p W Sel)
    (hP : Conj.SelmerParity p W Sel) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) (h3 : analyticOrderAt f 1 = 3) :
    3 ≤ Module.finrank ℚ_[p] Sel :=
  order_le_finrank_sel_of_order_le_three hC hP hf hL h3 le_rfl

/-- The depth-`1` ceiling of this route: for `m = 4` it gives only `2 ≤ r_p`. `X₄⁺`
(`ord_∞ = 4 ⇒ r_p ≥ 4`) needs a depth-`2` transfer (`[AS-23]`, A-26). -/
theorem two_le_finrank_sel_of_order_four (hC : Conj.PConverseSelmer p W Sel)
    (hP : Conj.SelmerParity p W Sel) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) (h4 : analyticOrderAt f 1 = 4) :
    2 ≤ Module.finrank ℚ_[p] Sel := by
  have h := two_add_mod_le_finrank_sel hC hP hf hL h4 (by norm_num)
  generalize Module.finrank ℚ_[p] Sel = r at h ⊢
  omega

end BsdExp.SelmerConverse
