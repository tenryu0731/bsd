import BsdExp.KnownClosure

/-!
# X-19: stage independence of the depth ladder, in the integer model

S-38 (`bsd-research/review/S-38-ladder.py`, z3) and I-13 (`trackI/i13/closure_i13.py`) checked
by a solver that the `D` side of the walls map (`[AS-23]`, `D_{r-2}`, the rows `#11`, `#13` of the
I-12 table) cannot be reached by inputs of *bounded depth*: adding every input of depth `d < k`
to the known closure leaves the symmetry `S1` (`ord_∞ ↦ ord_∞ ± 2`) intact on `ord_∞ ≥ k`. This
file makes those solver checks Lean theorems, uniformly in `k`.

**What this is.** As in `BsdExp.KnownClosure`, a `World` is a tuple of natural numbers standing
for numerical shadows of one curve (`R` rank, `m = ord_∞`, `gp` the `p^∞`-Selmer corank, `ap` the
order of `char_Λ`, `op = ord_{T=0} L_p`, …). A statement `¬ ∀ w, (constraints) → row` says the row
cannot be derived from the constraints *by reasoning that only uses these numbers*. It is a
statement about the model, not about `L(E,s)`. No world is claimed to come from a curve.

Contents.
* **Lemma `κ_k`** (`lemma_kappa`). `κ_k(m) = m` for `m < k` and `k + (m - k) mod 2` for `m ≥ k`.
  If a predicate reads `ord_∞` only through `κ_k` (`ReadsKappa k P`) and `k ≥ 2`, then
  `Known ∧ P` is invariant under `m ↦ m + 2` on `m ≥ k`. For even `k`, `κ_k(m) = min(m, k + m mod 2)`
  (S-38's formula, `kappaK_even`); for odd `k` S-38's formula is wrong (it identifies `m = k` and
  `m = k + 1`, `kappa_S38_odd_bad`), the definition here is the right one.
* **The closure of I-11–I-13 at `p`**: `NAt` (N1–N5 of I-11 and theorem A42 of I-12, with the
  extra `p`-adic variables `PAdicExtra`), `KnownT` (the shadows T1–T4 of the 2022–2026 theorems
  of I-13: Castella's `κ_p`, Banwait, the IMC equality, first derivative), and `PadicConj` (the
  `p`-adic conjectures `[AS-28]`, `[AS-13]`, `[AS-32]`, `[AS-14]`, MTT rank, IMC equality).
* **(1) No new variables are needed** (`knownT_iff_false`, `exists_class_iff`): Castella's class
  `κ_p` and `loc_p` are free and can be set to `False`; the `d`-legged class `z_d` of a
  hypothetical higher Gross–Zagier formula is eliminated by `z_d := (ord_∞ = d)`.
* **(3) `#11 ⇔ #13`** in the known closure (`pconverse2_iff_x4plus`), and I-13's equivalences of
  the depth-2 inputs, as corrected by F-29 (`nonIsoConverse_two_iff`: non-isotropy and the
  Kolyvagin converse are `#13`; `formulaUpper_two_iff`: the formula and the Kolyvagin bound give
  only `Sel(Σ)₂`; `depthInput_two_iff`: the full input is `#13 ∧ Sel(Σ)₂`).
* **(4) Stage independence, uniformly in `k`** (`stage_independence`, `stage_s1`): for every
  `k ≥ 2` there is a world satisfying the whole closure, every `p`-adic conjecture and every
  depth input of depth `d < k` (both parities), in which the rung `D_k` and the Selmer row `X_k`
  fail. The family of these worlds is the BSD world of rank `k` moved by `S1`.
* **Sharpness and the uniform input** (`x_of_converse`, `d_of_x`, `uniform_inputs_order_eq`):
  the Kolyvagin-converse side of the inputs of depth `≤ k` gives `X_k` and `D_k`; the inputs of
  every depth give `ord_∞ = r_p`, and with the `p`-adic conjectures `ord_∞ = R`.
* **Which sides give the `D` side** (F-29): at every depth, formula `∧` Selmer class
  (`order_le_of_formula_selClass`) or non-isotropy `∧` Kolyvagin converse
  (`order_le_of_nonIso_converse`) give `ord_∞ ≤ r_p`, hence every `D_k` (`xd_of_order_le`);
  formula `∧` Kolyvagin bound give only `r_p ≤ ord_∞` (`gp_le_of_formula_upper`) and not `D_k`,
  even with non-isotropy (`formula_upper_not_D`). Each side alone is satisfied by
  `z_d := (ord_∞ = d)`: only the couplings carry content.

Only Lean core (`Nat`, `omega`) is used.
-/

namespace BsdExp.DepthUniform

open BsdExp.KnownClosure

/-! ### Lemma `κ_k` -/

/-- `κ_k(m)`: the class of `ord_∞ = m` under `S1` restricted to `m ≥ k`. -/
def kappaK (k m : Nat) : Nat := if m < k then m else k + (m - k) % 2

theorem kappaK_of_lt {k m : Nat} (h : m < k) : kappaK k m = m := by
  unfold kappaK
  split <;> omega

theorem kappaK_of_ge {k m : Nat} (h : k ≤ m) : kappaK k m = k + (m - k) % 2 := by
  unfold kappaK
  split <;> omega

/-- For even `k` this is S-38's formula `κ_k(m) = min(m, k + m mod 2)`. -/
theorem kappaK_even (k m : Nat) (hk : k % 2 = 0) : kappaK k m = min m (k + m % 2) := by
  unfold kappaK
  split <;> omega

/-- `κ_2` is I-13's `κ(m) = min(m, 2 + m mod 2)`. -/
theorem kappaK_two (m : Nat) : kappaK 2 m = min m (2 + m % 2) := kappaK_even 2 m rfl

/-- S-38's formula `min(m, k + m mod 2)` is not the `S1` class for odd `k`: for `k = 3` it
identifies `m = 3` and `m = 4`, which have different parities (so different root numbers). -/
theorem kappa_S38_odd_bad : min 3 (3 + 3 % 2) = min 4 (3 + 4 % 2) ∧ 3 % 2 ≠ 4 % 2 := by decide

/-- Two orders have the same `κ_k` iff they are equal or both `≥ k` with the same parity. -/
theorem kappaK_eq_iff {k m n : Nat} :
    kappaK k m = kappaK k n ↔ m = n ∨ (k ≤ m ∧ k ≤ n ∧ m % 2 = n % 2) := by
  unfold kappaK
  split <;> split <;> omega

theorem kappaK_add_two {k m : Nat} (h : k ≤ m) : kappaK k (m + 2) = kappaK k m :=
  kappaK_eq_iff.2 (Or.inr ⟨by omega, h, by omega⟩)

/-- `P` reads `ord_∞` only through `κ_k`. -/
def ReadsKappa (k : Nat) (P : World → Prop) : Prop :=
  ∀ (w : World) (n : Nat), kappaK k w.m = kappaK k n → (P w ↔ P { w with m := n })

/-- A predicate not involving `ord_∞` reads it through every `κ_k`. -/
theorem readsKappa_of_forall {k : Nat} {P : World → Prop}
    (h : ∀ (w : World) (n : Nat), P w ↔ P { w with m := n }) : ReadsKappa k P :=
  fun w n _ => h w n

theorem ReadsKappa.and {k : Nat} {P Q : World → Prop} (hP : ReadsKappa k P)
    (hQ : ReadsKappa k Q) : ReadsKappa k (fun w => P w ∧ Q w) :=
  fun w n h => and_congr (hP w n h) (hQ w n h)

theorem ReadsKappa.forall {k : Nat} {ι : Sort _} {P : ι → World → Prop}
    (hP : ∀ i, ReadsKappa k (P i)) : ReadsKappa k (fun w => ∀ i, P i w) :=
  fun w n h => forall_congr' fun i => hP i w n h

/-- A coarser class reads less: `ReadsKappa k P → ReadsKappa k' P` for `k ≤ k'`. -/
theorem ReadsKappa.mono {k k' : Nat} {P : World → Prop} (hk : k ≤ k') (hP : ReadsKappa k P) :
    ReadsKappa k' P := by
  intro w n h
  apply hP w n
  rcases kappaK_eq_iff.1 h with h | ⟨h1, h2, h3⟩
  · rw [h]
  · exact kappaK_eq_iff.2 (Or.inr ⟨by omega, by omega, h3⟩)

/-- `S1` in one step: the known constraints at one prime hold at every `ord_∞ ≥ 2` of the same
parity once they hold at one. -/
theorem knownAt_move {R m g a o s n : Nat} (h : KnownAt R m g a o s) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hp : m % 2 = n % 2) : KnownAt R n g a o s := by
  obtain ⟨c1, c2, -, c4, c5, c6, c7, c8, c9, -, c11, c12⟩ := h
  have ho := c11 hm
  refine ⟨c1, c2, fun h => absurd h (by omega), fun hg => absurd (c4 hg) (by omega), by omega,
    c6, c7, c8, c9, ⟨fun h0 => absurd h0 (by omega), fun h0 => absurd h0 (by omega)⟩,
    fun _ => ho, by omega⟩

/-- The known closure of X-13 reads `ord_∞` through `κ_2` (X-13 §0.3, walls map 19 (7)). -/
theorem readsKappa_known : ReadsKappa 2 Known := by
  intro w n h
  rcases kappaK_eq_iff.1 h with h | ⟨h1, h2, h3⟩
  · subst h
    exact Iff.rfl
  · exact ⟨fun hw => ⟨knownAt_move hw.1 h1 h2 h3, knownAt_move hw.2 h1 h2 h3⟩,
      fun hw => ⟨knownAt_move hw.1 h2 h1 h3.symm, knownAt_move hw.2 h2 h1 h3.symm⟩⟩

/-- **Lemma `κ_k`** (S-38, I-13 §0): if `P` reads `ord_∞` only through `κ_k` and `k ≥ 2`, then
`Known ∧ P` is invariant under `S1` on `ord_∞ ≥ k`. -/
theorem lemma_kappa {k : Nat} (hk : 2 ≤ k) {P : World → Prop} (hP : ReadsKappa k P)
    (w : World) (hm : k ≤ w.m) :
    (Known w ∧ P w) ↔ (Known { w with m := w.m + 2 } ∧ P { w with m := w.m + 2 }) :=
  ((readsKappa_known.mono hk).and hP) w _ (kappaK_add_two hm).symm

/-- `S1` downward for `ord_∞ ≥ k + 2`. -/
theorem lemma_kappa_down {k : Nat} (hk : 2 ≤ k) {P : World → Prop} (hP : ReadsKappa k P)
    (w : World) (hm : k + 2 ≤ w.m) :
    (Known w ∧ P w) ↔ (Known { w with m := w.m - 2 } ∧ P { w with m := w.m - 2 }) :=
  ((readsKappa_known.mono hk).and hP) w _
    (kappaK_eq_iff.2 (Or.inr ⟨by omega, by omega, by omega⟩))

/-! ### The closure of I-11–I-13 at `p` -/

/-- The extra `p`-adic variables of I-11: `rho` (Jordan blocks of length `1` at `T = 0`), `j`
(longer blocks), `eta` (rank of the classical `p`-adic height on `E(ℚ)`), `n` (dimension of the
`p`-adic closure of `Γ` in `Lie G`, A-36), `h2` (B-29). -/
structure PAdicExtra where
  rho : Nat
  j : Nat
  eta : Nat
  n : Nat
  h2 : Nat
  deriving DecidableEq, Repr

/-- The constraints N1–N5 of I-11 (`trackI/i11/closure_i11.py`) and theorem A42 of I-12 at `p`.
N2's `η ≥ ρ - 2(g - R)` is written additively. -/
abbrev NAt (w : World) (e : PAdicExtra) : Prop :=
  (e.rho + e.j = w.gp ∧ e.rho + 2 * e.j ≤ w.ap ∧ (w.ap = w.gp ↔ e.j = 0)) ∧
  (e.eta ≤ w.R ∧ e.eta ≤ e.rho ∧ e.rho + 2 * w.R ≤ e.eta + 2 * w.gp) ∧
  (e.n ≤ e.eta + 1 ∧ e.eta ≤ e.n ∧ e.n ≤ w.R) ∧
  (3 ≤ w.R → w.R * (w.R + 1) ≤ e.n * (3 * w.R + 2)) ∧
  w.gp ≤ e.h2 + 1 ∧
  w.R ≤ 2 * e.n

/-- The shadows T1–T4 of I-13 (`trackI/i13/closure_i13.py`) at `p`. `kap` is Castella's
`κ_p ≠ 0`, `loc` is `loc_p κ_p ≠ 0` (arXiv:2204.09608 v3, `ε = +1`, `ord ≥ 2`); T2 is Banwait's
arXiv:2609.08431 in the worst reading ("rank 2" read as `ord_∞ = 2 ∧ R = 2`); T3 the IMC equality
(Bullach–Burns arXiv:2509.13894); T4 the first-derivative results. -/
abbrev KnownT (w : World) (e : PAdicExtra) (kap loc : Prop) : Prop :=
  ((w.m % 2 = 0 ∧ 2 ≤ w.m) → (kap → w.gp = 2) ∧ (w.gp = 2 → (kap ↔ loc))) ∧
  ((w.m = 2 ∧ w.R = 2) → (w.op = 2 ↔ e.eta = 2 ∧ w.gp = 2)) ∧
  w.ap = w.op ∧
  (w.m = 1 → w.R = 1 ∧ w.gp = 1)

/-- Banwait's other reading (T2a, "rank 2" read as `R = 2`) implies the worst reading. -/
theorem t2b_of_t2a (w : World) (e : PAdicExtra)
    (h : w.R = 2 → (w.op = 2 ↔ e.eta = 2 ∧ w.gp = 2)) :
    (w.m = 2 ∧ w.R = 2) → (w.op = 2 ↔ e.eta = 2 ∧ w.gp = 2) := fun h2 => h h2.2

/-- The whole known closure at `p` (X-13, I-11, A42, I-13). -/
abbrev Closure (w : World) (e : PAdicExtra) (kap loc : Prop) : Prop :=
  Known w ∧ NAt w e ∧ KnownT w e kap loc

/-- The `p`-adic conjectures of I-11 (`padic_conjectures`): `[AS-28]` (`j = 0`), `[AS-13]`
(`η = R`), `[AS-32]` (`n = R`), `[AS-14]` (`g = R`), the rank part of MTT (`o = R`), the IMC
equality (`o = a`). -/
abbrev PadicConj (w : World) (e : PAdicExtra) : Prop :=
  e.j = 0 ∧ e.eta = w.R ∧ e.n = w.R ∧ w.gp = w.R ∧ w.op = w.R ∧ w.op = w.ap

/-- **(1) Castella's class adds nothing to the model**: the shadow T1 holds for `κ_p = loc_p =
False`, so `∃ κ_p loc_p, KnownT` is `KnownT` with both `False`. -/
theorem knownT_iff_false (w : World) (e : PAdicExtra) :
    (∃ kap loc : Prop, KnownT w e kap loc) ↔ KnownT w e False False := by
  constructor
  · rintro ⟨kap, loc, -, h2, h3, h4⟩
    exact ⟨fun _ => ⟨False.elim, fun _ => Iff.rfl⟩, h2, h3, h4⟩
  · exact fun h => ⟨False, False, h⟩

theorem readsKappa_nAt (k : Nat) (e : PAdicExtra) : ReadsKappa k (fun w => NAt w e) :=
  readsKappa_of_forall fun _ _ => Iff.rfl

theorem readsKappa_padicConj (k : Nat) (e : PAdicExtra) :
    ReadsKappa k (fun w => PadicConj w e) :=
  readsKappa_of_forall fun _ _ => Iff.rfl

/-- The I-13 shadows read `ord_∞` through `κ_3` (T2 in its worst reading distinguishes `m = 2`
from `m = 4`, so not through `κ_2`; see `t2b_of_t2a` for why this does not matter in I-13). -/
theorem readsKappa_knownT (e : PAdicExtra) (kap loc : Prop) :
    ReadsKappa 3 (fun w => KnownT w e kap loc) := by
  intro w n h
  rcases kappaK_eq_iff.1 h with h | ⟨h1, h2, h3⟩
  · subst h
    exact Iff.rfl
  · obtain ⟨R, m, gp, ap, op, sp, gq, aq, oq, sq⟩ := w
    simp only at h1 h3 ⊢
    have hm2 : m ≠ 2 := by omega
    have hn2 : n ≠ 2 := by omega
    have hm1 : m ≠ 1 := by omega
    have hn1 : n ≠ 1 := by omega
    have hev : (m % 2 = 0 ∧ 2 ≤ m) ↔ (n % 2 = 0 ∧ 2 ≤ n) := by omega
    simp only [KnownT, hm2, hn2, hm1, hn1, false_and, false_implies, true_and, hev]

/-! ### Depth inputs and the classes of a higher Gross–Zagier formula -/

/-- The depth-`d` input with its class eliminated (S-38's `H3_d`, for both parities): for
`ord_∞ ≡ d mod 2` (root number `(-1)^d`) and `ord_∞ ≥ d`, `ord_∞ = d ⇔ r_p = d`. -/
abbrev DepthInput (d : Nat) (w : World) : Prop :=
  w.m % 2 = d % 2 → d ≤ w.m → (w.m = d ↔ w.gp = d)

/-! The sides of a hypothetical depth-`d` higher Gross–Zagier formula with class `z` (`z` stands
for "the `d`-legged class `z_d` is nonzero"). All carry the guard `ord_∞ ≡ d`, `ord_∞ ≥ d` (the
class is defined when the lower derivatives vanish). F-29 (`review/F-29-check.py` (a6)–(a8))
pointed out that I-13's "`ord_∞ = d ⇔ z_d ≠ 0`" packs two statements: the formula
`L^{(d)}(E,1) ∝ ⟨z_d, z_d⟩` gives only `ord_∞ = d ⇒ z_d ≠ 0`; the converse `z_d ≠ 0 ⇒ ord_∞ = d`
is the non-isotropy `⟨z_d, z_d⟩ ≠ 0`. Likewise the Kolyvagin side `z_d ≠ 0 ⇒ r_p = d` is split
into the Kolyvagin bound `r_p ≤ d` and the statement that `z_d` is a nonzero element of
`∧^d V_p Sel` (which gives `r_p ≥ d`). -/

/-- The formula: `L^{(d)}(E,1) ≠ 0 ⇒ z_d ≠ 0`. -/
abbrev HGZFormula (d : Nat) (w : World) (z : Prop) : Prop :=
  w.m % 2 = d % 2 → d ≤ w.m → w.m = d → z

/-- Non-isotropy: `z_d ≠ 0 ⇒ ⟨z_d, z_d⟩ ≠ 0 ⇒ L^{(d)}(E,1) ≠ 0`. -/
abbrev NonIsotropy (d : Nat) (w : World) (z : Prop) : Prop :=
  w.m % 2 = d % 2 → d ≤ w.m → z → w.m = d

/-- Kolyvagin bound: `z_d ≠ 0 ⇒ r_p ≤ d`. -/
abbrev KolUpper (d : Nat) (w : World) (z : Prop) : Prop :=
  w.m % 2 = d % 2 → d ≤ w.m → z → w.gp ≤ d

/-- The class lies in `∧^d V_p Sel`: `z_d ≠ 0 ⇒ r_p ≥ d`. -/
abbrev SelClass (d : Nat) (w : World) (z : Prop) : Prop :=
  w.m % 2 = d % 2 → d ≤ w.m → z → d ≤ w.gp

/-- Kolyvagin converse: `r_p = d ⇒ z_d ≠ 0`. -/
abbrev KolConverse (d : Nat) (w : World) (z : Prop) : Prop :=
  w.m % 2 = d % 2 → d ≤ w.m → w.gp = d → z

/-- **(1) The class `z_d` is eliminated**: some class satisfies the formula, the Kolyvagin bound
and lies in `∧^d Sel`, and satisfies non-isotropy and the converse, iff the depth input holds
(take `z_d := (ord_∞ = d)`). -/
theorem exists_class_iff (d : Nat) (w : World) :
    (∃ z : Prop, HGZFormula d w z ∧ NonIsotropy d w z ∧ KolUpper d w z ∧ SelClass d w z ∧
      KolConverse d w z) ↔ DepthInput d w := by
  constructor
  · rintro ⟨z, hF, hN, hU, hS, hC⟩ h1 h2
    exact ⟨fun h => Nat.le_antisymm (hU h1 h2 (hF h1 h2 h)) (hS h1 h2 (hF h1 h2 h)),
      fun h => hN h1 h2 (hC h1 h2 h)⟩
  · intro h
    exact ⟨w.m = d, fun _ _ hm => hm, fun _ _ hm => hm,
      fun h1 h2 hm => Nat.le_of_eq ((h h1 h2).1 hm), fun h1 h2 hm => Nat.le_of_eq ((h h1 h2).1 hm).symm,
      fun h1 h2 hg => (h h1 h2).2 hg⟩

/-- Formula and Kolyvagin bound, class eliminated: `ord_∞ = d ⇒ r_p ≤ d` (the `(Σ)` side). -/
theorem exists_formula_upper_iff (d : Nat) (w : World) :
    (∃ z : Prop, HGZFormula d w z ∧ KolUpper d w z) ↔
      (w.m % 2 = d % 2 → d ≤ w.m → w.m = d → w.gp ≤ d) := by
  constructor
  · rintro ⟨z, hF, hU⟩ h1 h2 hm
    exact hU h1 h2 (hF h1 h2 hm)
  · intro h
    exact ⟨w.m = d, fun _ _ hm => hm, h⟩

/-- Formula and Selmer class, class eliminated: `ord_∞ = d ⇒ r_p ≥ d`. -/
theorem exists_formula_selClass_iff (d : Nat) (w : World) :
    (∃ z : Prop, HGZFormula d w z ∧ SelClass d w z) ↔
      (w.m % 2 = d % 2 → d ≤ w.m → w.m = d → d ≤ w.gp) := by
  constructor
  · rintro ⟨z, hF, hS⟩ h1 h2 hm
    exact hS h1 h2 (hF h1 h2 hm)
  · intro h
    exact ⟨w.m = d, fun _ _ hm => hm, h⟩

/-- Non-isotropy and the converse, class eliminated: `r_p = d ⇒ ord_∞ = d`. -/
theorem exists_nonIso_converse_iff (d : Nat) (w : World) :
    (∃ z : Prop, NonIsotropy d w z ∧ KolConverse d w z) ↔
      (w.m % 2 = d % 2 → d ≤ w.m → w.gp = d → w.m = d) := by
  constructor
  · rintro ⟨z, hN, hC⟩ h1 h2 hg
    exact hN h1 h2 (hC h1 h2 hg)
  · intro h
    exact ⟨w.m = d, fun _ _ hm => hm, h⟩

/-- A depth input of depth `d < k` reads `ord_∞` through `κ_k`. -/
theorem readsKappa_depthInput {d k : Nat} (hd : d < k) : ReadsKappa k (DepthInput d) := by
  intro w n h
  rcases kappaK_eq_iff.1 h with h | ⟨h1, h2, h3⟩
  · subst h
    exact Iff.rfl
  · obtain ⟨R, m, gp, ap, op, sp, gq, aq, oq, sq⟩ := w
    simp only [DepthInput] at h1 h3 ⊢
    have hm : m ≠ d := by omega
    have hn : n ≠ d := by omega
    have hpar : m % 2 = d % 2 ↔ n % 2 = d % 2 := by omega
    have hle : d ≤ m ↔ d ≤ n := by omega
    simp only [hm, hn, false_iff, hpar, hle]

/-- The same with an explicit class (the class does not move with `ord_∞`). -/
theorem readsKappa_hgz {d k : Nat} (hd : d < k) (z : Prop) :
    ReadsKappa k (fun w => HGZFormula d w z ∧ NonIsotropy d w z ∧ KolUpper d w z ∧
      SelClass d w z ∧ KolConverse d w z) := by
  intro w n h
  rcases kappaK_eq_iff.1 h with h | ⟨h1, h2, h3⟩
  · subst h
    exact Iff.rfl
  · obtain ⟨R, m, gp, ap, op, sp, gq, aq, oq, sq⟩ := w
    simp only [HGZFormula, NonIsotropy, KolUpper, SelClass, KolConverse] at h1 h3 ⊢
    have hm : m ≠ d := by omega
    have hn : n ≠ d := by omega
    have hpar : m % 2 = d % 2 ↔ n % 2 = d % 2 := by omega
    have hle : d ≤ m ↔ d ≤ n := by omega
    simp only [hm, hn, hpar, hle]

/-! ### `#11 ⇔ #13` and the depth-2 input (I-13 §2) -/

/-- The consequences of the known closure at `p` used below (C03–C06, C08, C10, C12). -/
theorem known_facts (w : World) (hw : Known w) :
    (2 ≤ w.m ∨ (w.R = w.m ∧ w.gp = w.m)) ∧ (2 ≤ w.gp ∨ w.m = w.gp) ∧
      w.gp % 2 = w.m % 2 ∧ w.gp ≤ w.ap ∧ w.ap ≤ w.op ∧ w.op % 2 = w.m % 2 ∧
        (w.op = 0 ↔ w.m = 0) := by
  obtain ⟨⟨-, -, c3, c4, c5, ⟨c6, -⟩, -, c8, -, c10, -, c12⟩, -⟩ := hw
  refine ⟨?_, ?_, c5, c6, c8, c12, c10⟩
  · rcases Nat.lt_or_ge w.m 2 with h | h
    · exact Or.inr (c3 (by omega))
    · exact Or.inl h
  · rcases Nat.lt_or_ge w.gp 2 with h | h
    · exact Or.inr (c4 (by omega))
    · exact Or.inl h

/-- **(3) `#11 ⇔ #13` in the known closure** (I-13): `r_p = 2 ⇒ ord_∞ ≤ 2` (`p`-converse in
Selmer rank 2) iff `ord_∞ ≥ 4` even `⇒ r_p ≥ 4` (`X₄⁺`), world by world. -/
theorem pconverse2_iff_x4plus (w : World) (hw : Known w) :
    (w.gp = 2 → w.m ≤ 2) ↔ (w.m % 2 = 0 → 4 ≤ w.m → 4 ≤ w.gp) := by
  have := known_facts w hw
  omega

/-- I-13 (H1, H2) as corrected by F-29: at depth `2`, non-isotropy and the Kolyvagin converse,
with some class, are `#13` (`X₄⁺`) in the known closure. -/
theorem nonIsoConverse_two_iff (w : World) (hw : Known w) :
    (∃ z : Prop, NonIsotropy 2 w z ∧ KolConverse 2 w z) ↔
      (w.m % 2 = 0 → 4 ≤ w.m → 4 ≤ w.gp) := by
  rw [exists_nonIso_converse_iff]
  have := known_facts w hw
  omega

/-- F-29: at depth `2`, the formula and the Kolyvagin bound give only `Sel(Σ)₂`
(`ord_∞ = 2 ⇒ r_p ≤ 2`), not `#13`. -/
theorem formulaUpper_two_iff (w : World) :
    (∃ z : Prop, HGZFormula 2 w z ∧ KolUpper 2 w z) ↔ (w.m = 2 → w.gp ≤ 2) := by
  rw [exists_formula_upper_iff]
  omega

/-- At depth `2` the Selmer-class side adds nothing to the known closure (`r_p ≥ 2` is known for
`ord_∞ ≥ 2` even). -/
theorem formulaSelClass_two (w : World) (hw : Known w) :
    ∃ z : Prop, HGZFormula 2 w z ∧ SelClass 2 w z := by
  rw [exists_formula_selClass_iff]
  have := known_facts w hw
  omega

/-- I-13 (H3): the full depth-2 input is `#13 ∧ Sel(Σ)₂` (`ord_∞ = 2 ⇒ r_p ≤ 2`) in the known
closure. -/
theorem depthInput_two_iff (w : World) (hw : Known w) :
    DepthInput 2 w ↔ ((w.m % 2 = 0 → 4 ≤ w.m → 4 ≤ w.gp) ∧ (w.m = 2 → w.gp ≤ 2)) := by
  have := known_facts w hw
  simp only [DepthInput]
  omega

/-! ### The rungs and stage independence -/

/-- The rung `D_k` read on the model (`BsdExp.Conj.W2OrdDepth k`): `ord_∞ ≡ k`, `ord_∞ ≥ k + 1`
give `ord_p ≥ k + 1`. `D 2` is `KnownClosure.D2` given parity. -/
abbrev D (k : Nat) (w : World) : Prop := w.m % 2 = k % 2 → k + 1 ≤ w.m → k + 1 ≤ w.op

/-- The Selmer row `X_k`: `ord_∞ ≡ k`, `ord_∞ ≥ k + 1` give `r_p ≥ k + 1` (`X 2` is `#13`). -/
abbrev X (k : Nat) (w : World) : Prop := w.m % 2 = k % 2 → k + 1 ≤ w.m → k + 1 ≤ w.gp

theorem d_two_iff (w : World) (hw : Known w) : D 2 w ↔ D2 w := by
  have := known_facts w hw
  simp only [D, D2]
  omega

/-- `X_k ⇒ D_k` in the known closure (control and Kato: `r_p ≤ ord char ≤ ord L_p`). -/
theorem d_of_x {k : Nat} (w : World) (hw : Known w) (hX : X k w) : D k w := by
  have := known_facts w hw
  intro h1 h2
  have := hX h1 h2
  omega

/-- **The converse side of the inputs up to depth `k` gives `X_k`.** It is enough to know, for
each `d ≤ k`, that `r_p = d` with `ord_∞ ≡ d`, `ord_∞ ≥ d` forces `ord_∞ = d`. -/
theorem x_of_converse {k : Nat} (w : World) (hw : Known w)
    (hC : ∀ d, d ≤ k → w.m % 2 = d % 2 → d ≤ w.m → w.gp = d → w.m = d) : X k w := by
  intro hpar hk
  have c5 : w.gp % 2 = w.m % 2 := (known_facts w hw).2.2.1
  rcases Nat.lt_or_ge k w.gp with h | h
  · omega
  · have := hC w.gp h c5.symm
    omega

/-- The depth inputs up to depth `k` give `X_k` and `D_k`. -/
theorem xd_of_depthInputs {k : Nat} (w : World) (hw : Known w)
    (hI : ∀ d, d ≤ k → DepthInput d w) : X k w ∧ D k w := by
  have hX : X k w := x_of_converse w hw fun d hd h1 h2 hg => ((hI d hd) h1 h2).2 hg
  exact ⟨hX, d_of_x w hw hX⟩

/-- The counter-world of depth `k`: the BSD world of rank `k` with `ord_∞` moved to `k + 2`. -/
def counterWorld (k : Nat) : World := { bsdWorld k with m := k + 2 }

/-- Its `p`-adic extra variables (those of a `p`-adically perfect world of rank `k`). -/
def counterExtra (k : Nat) : PAdicExtra := ⟨k, 0, k, k, k⟩

theorem closure_counterWorld {k : Nat} (hk : 2 ≤ k) :
    Closure (counterWorld k) (counterExtra k) False False ∧
      PadicConj (counterWorld k) (counterExtra k) := by
  have h4 : k * (k + 1) ≤ k * (3 * k + 2) := Nat.mul_le_mul_left k (by omega)
  have hN : NAt (counterWorld k) (counterExtra k) := by
    show (k + 0 = k ∧ k + 2 * 0 ≤ k ∧ (k = k ↔ 0 = 0)) ∧
      (k ≤ k ∧ k ≤ k ∧ k + 2 * k ≤ k + 2 * k) ∧ (k ≤ k + 1 ∧ k ≤ k ∧ k ≤ k) ∧
      (3 ≤ k → k * (k + 1) ≤ k * (3 * k + 2)) ∧ k ≤ k + 1 ∧ k ≤ 2 * k
    exact ⟨⟨rfl, by omega, by omega⟩, ⟨Nat.le_refl k, Nat.le_refl k, Nat.le_refl _⟩,
      ⟨by omega, Nat.le_refl k, Nat.le_refl k⟩, fun _ => h4, by omega, by omega⟩
  have hT : KnownT (counterWorld k) (counterExtra k) False False := by
    show (((k + 2) % 2 = 0 ∧ 2 ≤ k + 2) → (False → k = 2) ∧ (k = 2 → (False ↔ False))) ∧
      ((k + 2 = 2 ∧ k = 2) → (k = 2 ↔ k = 2 ∧ k = 2)) ∧ k = k ∧ (k + 2 = 1 → k = 1 ∧ k = 1)
    exact ⟨fun _ => ⟨False.elim, fun _ => Iff.rfl⟩, fun h => absurd h.1 (by omega), rfl,
      fun h => absurd h (by omega)⟩
  exact ⟨⟨known_shift_up (bsdWorld k) (known_bsdWorld k).1 hk, hN, hT⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- **(4) Stage independence, uniformly in `k`** (S-38). For every `k ≥ 2` there is a world
satisfying the whole known closure (X-13, I-11, A42, I-13), every `p`-adic conjecture (`[AS-28]`,
`[AS-13]`, `[AS-32]`, `[AS-14]`, MTT rank, IMC equality) and the depth inputs of every depth
`d < k` (both parities), in which the rung `D_k` and the Selmer row `X_k` fail. The depth-`k`
input itself fails there, so the bound `d < k` is sharp (`xd_of_depthInputs`). -/
theorem stage_independence {k : Nat} (hk : 2 ≤ k) :
    ∃ w e, Closure w e False False ∧ PadicConj w e ∧ (∀ d, d < k → DepthInput d w) ∧
      ¬ D k w ∧ ¬ X k w ∧ ¬ DepthInput k w := by
  refine ⟨counterWorld k, counterExtra k, (closure_counterWorld hk).1,
    (closure_counterWorld hk).2, ?_, ?_, ?_, ?_⟩
  · intro d hd
    show (k + 2) % 2 = d % 2 → d ≤ k + 2 → (k + 2 = d ↔ k = d)
    intro _ _
    omega
  · show ¬ ((k + 2) % 2 = k % 2 → k + 1 ≤ k + 2 → k + 1 ≤ k)
    omega
  · show ¬ ((k + 2) % 2 = k % 2 → k + 1 ≤ k + 2 → k + 1 ≤ k)
    omega
  · show ¬ ((k + 2) % 2 = k % 2 → k ≤ k + 2 → (k + 2 = k ↔ k = k))
    omega

/-- Stage independence as a non-derivability statement. -/
theorem not_derivable_D_of_lower_depths {k : Nat} (hk : 2 ≤ k) :
    ¬ ∀ w e, Closure w e False False → PadicConj w e → (∀ d, d < k → DepthInput d w) → D k w :=
  fun h => by
    obtain ⟨w, e, h1, h2, h3, h4, -⟩ := stage_independence hk
    exact h4 (h w e h1 h2 h3)

/-- **`S1` survives the inputs of depth `< k` on `ord_∞ ≥ k`** (S-38's z3 check for `k = 4, 6, 8`,
here for every `k ≥ 3`): the closure, the `p`-adic conjectures and the depth inputs `d < k` are
invariant under `ord_∞ ↦ ord_∞ + 2` for `ord_∞ ≥ k`. -/
theorem stage_s1 {k : Nat} (hk : 3 ≤ k) (e : PAdicExtra) (kap loc : Prop) (w : World)
    (hm : k ≤ w.m) :
    (Known w ∧ (NAt w e ∧ KnownT w e kap loc ∧ PadicConj w e ∧ ∀ d, d < k → DepthInput d w)) ↔
      (Known { w with m := w.m + 2 } ∧ (NAt { w with m := w.m + 2 } e ∧
        KnownT { w with m := w.m + 2 } e kap loc ∧ PadicConj { w with m := w.m + 2 } e ∧
          ∀ d, d < k → DepthInput d { w with m := w.m + 2 })) := by
  have hP : ReadsKappa k (fun w => NAt w e ∧ KnownT w e kap loc ∧ PadicConj w e ∧
      ∀ d, d < k → DepthInput d w) :=
    (readsKappa_nAt k e).and (((readsKappa_knownT e kap loc).mono hk).and
      ((readsKappa_padicConj k e).and (ReadsKappa.forall fun d =>
        ReadsKappa.forall (P := fun (_ : d < k) => DepthInput d) fun hd =>
          readsKappa_depthInput hd)))
  exact lemma_kappa (by omega) hP w hm

/-- **The uniform input**: the depth inputs of every depth give `ord_∞ = r_p`; with the `p`-adic
conjectures (`[AS-14]`) also `ord_∞ = R` (the rank part of BSD in the model). -/
theorem uniform_inputs_order_eq (w : World) (hI : ∀ d, DepthInput d w) : w.m = w.gp :=
  ((hI w.m rfl (Nat.le_refl _)).1 rfl).symm

theorem uniform_inputs_bsd (w : World) (e : PAdicExtra) (hp : PadicConj w e)
    (hI : ∀ d, DepthInput d w) : w.m = w.R :=
  (uniform_inputs_order_eq w hI).trans hp.2.2.2.1

/-! ### Which sides of a uniform higher Gross–Zagier formula give the `D` side (F-29) -/

/-- Formula and Selmer class at every depth give `ord_∞ ≤ r_p`. -/
theorem order_le_of_formula_selClass (w : World) (z : Nat → Prop)
    (hF : ∀ d, HGZFormula d w (z d)) (hS : ∀ d, SelClass d w (z d)) : w.m ≤ w.gp :=
  hS w.m rfl (Nat.le_refl _) (hF w.m rfl (Nat.le_refl _) rfl)

/-- Non-isotropy and the Kolyvagin converse at every depth give `ord_∞ ≤ r_p` in the known
closure (F-29's route). -/
theorem order_le_of_nonIso_converse (w : World) (hw : Known w) (z : Nat → Prop)
    (hN : ∀ d, NonIsotropy d w (z d)) (hC : ∀ d, KolConverse d w (z d)) : w.m ≤ w.gp := by
  have hpar := (known_facts w hw).2.2.1
  rcases Nat.lt_or_ge w.gp w.m with h | h
  · have := hN w.gp hpar.symm (Nat.le_of_lt h) (hC w.gp hpar.symm (Nat.le_of_lt h) rfl)
    omega
  · exact h

/-- Formula and Kolyvagin bound at every depth give `r_p ≤ ord_∞` (the `(Σ)` side) only. -/
theorem gp_le_of_formula_upper (w : World) (z : Nat → Prop)
    (hF : ∀ d, HGZFormula d w (z d)) (hU : ∀ d, KolUpper d w (z d)) : w.gp ≤ w.m :=
  hU w.m rfl (Nat.le_refl _) (hF w.m rfl (Nat.le_refl _) rfl)

/-- `ord_∞ ≤ r_p` gives every row `X_k` and every rung `D_k` in the known closure. -/
theorem xd_of_order_le (w : World) (hw : Known w) (h : w.m ≤ w.gp) (k : Nat) :
    X k w ∧ D k w := by
  have hX : X k w := fun _ hk => Nat.le_trans hk h
  exact ⟨hX, d_of_x w hw hX⟩

/-- **F-29, formally**: the formula and the Kolyvagin bound at *every* depth (with non-isotropy
too) do not give the rung `D_k`: the counter-worlds of `stage_independence` satisfy them. -/
theorem formula_upper_not_D {k : Nat} (hk : 2 ≤ k) :
    ∃ w e, Closure w e False False ∧ PadicConj w e ∧
      (∀ d, HGZFormula d w (w.m = d) ∧ NonIsotropy d w (w.m = d) ∧ KolUpper d w (w.m = d)) ∧
        ¬ D k w := by
  refine ⟨counterWorld k, counterExtra k, (closure_counterWorld hk).1,
    (closure_counterWorld hk).2, fun d => ⟨fun _ _ hm => hm, fun _ _ hm => hm, ?_⟩, ?_⟩
  · show (k + 2) % 2 = d % 2 → d ≤ k + 2 → k + 2 = d → k ≤ d
    omega
  · show ¬ ((k + 2) % 2 = k % 2 → k + 1 ≤ k + 2 → k + 1 ≤ k)
    omega

end BsdExp.DepthUniform
