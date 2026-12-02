import BsdExp.Conjectures

/-!
# Conjectures: the sides of a number-field higher Gross–Zagier formula (X-19)

Same rules as `BsdExp/Conjectures.lean` (kept in a separate file only to avoid edit collisions
with parallel campaigns): each conjecture is a `def … : Prop` in `BsdExp.Conj`, used only as a
hypothesis, with its ledger ID from `bsd-research/assumptions-ledger.md`.

**The object.** For a number field no `d`-legged analogue of the Heegner point is constructed for
`d ≥ 2` (Li, arXiv:2402.12159, Remark 4.4.4, per F-29: higher Siegel–Weil for number fields with
`r > 1` is not known). In the function-field case the analogue is the Heegner–Drinfeld cycle on
the moduli of shtukas with `d` legs (Yun–Zhang, Ann. of Math. 186 (2017), recalled from memory;
higher Siegel–Weil: Feng–Howard–Mkrtchyan, arXiv:2507.13473, per F-29). So the class is abstract
data here: `z : ℕ → Prop`, `z d` standing for "the `d`-legged class `z_d` is nonzero". Lean does not
know what `z_d` is; the conjectures below are the *relations* a higher Gross–Zagier package would
give between `z`, `ord_{s=1} L(W,s)` and `r_p = dim V_p Sel_{p^∞}(W/ℚ)` (`Sel`, abstract as in
`BsdExp.PadicRoute`). Each relation alone is satisfiable for every `Sel`: `[AS-38]`, `[AS-41]` by
`z ≡ True`, `[AS-39]`, `[AS-40]`, `[AS-42]` by `z ≡ False`
(`BsdExp.Witnesses.higherGZ_each_relation_satisfiable`; L-19 corrected "by `z d := (ord_∞ = d)`",
which gives `[AS-38]`, `[AS-39]` for every `Sel` but `[AS-40]`–`[AS-42]` only when `r_p = ord_∞`).
Only couplings of two relations carry content (`BsdExp.HigherGZRoute`).

The class is defined when the lower derivatives vanish: every relation carries the guard
`ord_∞ ≡ d mod 2` (root number `(-1)^d`) and `ord_∞ ≥ d`.

The split follows F-29 (`review/F-29-check.py` (a6)–(a8)): the formula `L^{(d)}(W,1) ∝ ⟨z_d, z_d⟩`
gives only `ord_∞ = d ⇒ z_d ≠ 0` (`[AS-38]`); the converse is non-isotropy (`[AS-39]`). The
Kolyvagin side is split into the bound `r_p ≤ d` (`[AS-40]`), the statement that `z_d` is a
nonzero element of `∧^d V_p Sel` (`r_p ≥ d`, `[AS-42]`), and the converse `r_p = d ⇒ z_d ≠ 0`
(`[AS-41]`).
-/

namespace BsdExp.Conj

open Module

/-- **[AS-38] Higher Gross–Zagier formula, formula side** (number field, all depths): for an
entire continuation `f` of `L(W,s)` with `ord_{s=1} f = d`, the `d`-legged class is nonzero
(`L^{(d)}(W,1) ∝ ⟨z_d, z_d⟩ ≠ 0 ⇒ z_d ≠ 0`). Depth `1`: Gross–Zagier (`z_1` the Heegner point,
over a suitable imaginary quadratic field). Depths `≥ 2`: open for number fields (no `z_d`;
Li 2402.12159 Rem. 4.4.4, per F-29); the function-field analogue is Yun–Zhang 2017 (memory).
Strength: open. -/
def HigherGZFormula (W : WeierstrassCurve ℚ) (z : ℕ → Prop) : Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → (∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) →
    ∀ d : ℕ, analyticOrderAt f 1 = d → z d

/-- **[AS-39] Non-isotropy of the higher Gross–Zagier class**: `z_d ≠ 0 ⇒ ⟨z_d, z_d⟩ ≠ 0`, read
through the formula as `z_d ≠ 0 ⇒ ord_{s=1} L(W,s) = d` (under the guard). Depth `1`: the
Néron–Tate height is positive definite. Depths `≥ 2`: the height pairing on `d`-legged classes
has no known sign; the function-field analogue is Yun–Zhang's conjecture on the semisimplicity of
Frobenius (YZ19 Conj. 1.6, per F-29, open also for function fields).
Strength: open. -/
def HigherGZNonIsotropy (W : WeierstrassCurve ℚ) (z : ℕ → Prop) : Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → (∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) →
    ∀ d m : ℕ, analyticOrderAt f 1 = m → m % 2 = d % 2 → d ≤ m → z d → m = d

/-- **[AS-40] Higher Kolyvagin bound**: `z_d ≠ 0 ⇒ r_p ≤ d` (under the guard). Depth `1`:
Kolyvagin (Heegner point of infinite order ⇒ Selmer corank `1`). Depths `≥ 2`: open (Kolyvagin
systems give structure theorems for every `r`, e.g. Burungale–Castella–Grossi–Skinner
arXiv:2312.09301, but no bound from a `d`-legged class; walls map, S-38 §3 (2)).
Strength: open. -/
def HigherKolyvaginUpper (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℚ) (Sel : Type*)
    [AddCommGroup Sel] [Module ℚ_[p] Sel] (z : ℕ → Prop) : Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → (∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) →
    ∀ d m : ℕ, analyticOrderAt f 1 = m → m % 2 = d % 2 → d ≤ m → z d →
      finrank ℚ_[p] Sel ≤ d

/-- **[AS-41] Higher Kolyvagin converse**: `r_p = d ⇒ z_d ≠ 0` (under the guard). Depth `≤ 1`:
the `p`-converse (`[AS-29]`). Depths `≥ 2`: open. Strength: open. -/
def HigherKolyvaginConverse (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℚ) (Sel : Type*)
    [AddCommGroup Sel] [Module ℚ_[p] Sel] (z : ℕ → Prop) : Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → (∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) →
    ∀ d m : ℕ, analyticOrderAt f 1 = m → m % 2 = d % 2 → d ≤ m → finrank ℚ_[p] Sel = d → z d

/-- **[AS-42] The class lies in `∧^d V_p Sel`**: `z_d ≠ 0 ⇒ r_p ≥ d` (under the guard; a nonzero
element of `∧^d` of a space forces dimension `≥ d`). Depth `1`: the Heegner point lies in the
Selmer group. Depths `≥ 2`: for number fields there is no `z_d`; in the function-field case the
realisation of the Heegner–Drinfeld class in `∧^r` of the Selmer group is recorded as
forthcoming work of Yun–Zhang (H-14, not checked). Strength: open. -/
def HigherSelmerClass (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℚ) (Sel : Type*)
    [AddCommGroup Sel] [Module ℚ_[p] Sel] (z : ℕ → Prop) : Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → (∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) →
    ∀ d m : ℕ, analyticOrderAt f 1 = m → m % 2 = d % 2 → d ≤ m → z d → d ≤ finrank ℚ_[p] Sel

/-- **The number-field higher Gross–Zagier package** (X-19 ticket (5)): the formula `[AS-38]`,
the Kolyvagin bound `[AS-40]` and the class in `∧^d V_p Sel` `[AS-42]`, at every depth `d`
(uniform in `d`). It gives `ord_{s=1} L(W,s) = r_p` (`BsdExp.HigherGZRoute.order_eq_finrank_of_hgz`)
and, with `[AS-14]`, `BSDTrackA.BSDRank W` (`BsdExp.HigherGZRoute.bsdRank_of_hgz_sha`).
Strength: BSD-hard (the conjunction). -/
def NumberFieldHigherGZ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℚ) (Sel : Type*)
    [AddCommGroup Sel] [Module ℚ_[p] Sel] (z : ℕ → Prop) : Prop :=
  HigherGZFormula W z ∧ HigherKolyvaginUpper p W Sel z ∧ HigherSelmerClass p W Sel z

end BsdExp.Conj
