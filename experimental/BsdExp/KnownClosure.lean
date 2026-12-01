/-!
# The known closure as an integer model (L-11, from X-13 and S-25)

The walls map lists the "first open" statements of the `p`-adic route (I-09 table, `[AS-14]`,
`[AS-17]`–`[AS-18]`, `[AS-22]`–`[AS-24]`, `[AS-28]`, the depth-`d` transfers). X-13 checked by a
solver (`trackX/x13/closure.py`, project files) that none of them follows from the *known*
theorems, by exhibiting integer "worlds" that satisfy every known constraint and break the row.
This file makes that check a Lean theorem.

**What this is, and what it is not.** A `World` is a tuple of natural numbers standing for the
numerical shadows of one elliptic curve `E/ℚ` at two good ordinary primes `p, q`. `Known w` is
the conjunction of the known theorems *read on these numbers*. A theorem
`¬ ∀ w, Known w → row w` says: the row cannot be derived from the known theorems **by reasoning
that only uses these numerical consequences**. It is a statement about the model, not about
`L(E, s)`; it does not say that the row is false for any curve, and a proof of a row that uses
finer information (the actual Galois representation, heights, …) is not excluded. The worlds are
not claimed to come from curves.

Variables (X-13 §2, for `ℓ ∈ {p, q}`):
* `R` — the Mordell–Weil rank of `E(ℚ)`;
* `m` — `ord_{s=1} L(E, s)` (`ord_∞`);
* `g ℓ` — the `ℓ^∞`-Selmer corank `r_ℓ = dim V_ℓ Sel_{ℓ^∞}(E/ℚ)`;
* `a ℓ` — `ord_{T=0} char_Λ(X_∞)` for the cyclotomic `ℤ_ℓ`-extension;
* `o ℓ` — `ord_{T=0} L_ℓ` (the `ℓ`-adic L-function);
* `s ℓ` — `dim_{𝔽_ℓ} Sel(ℚ, E[ℓ])` (assuming `E(ℚ)[ℓ] = 0`).

The constraints of `KnownAt` (X-13 §1; the ledger IDs are those of
`bsd-research/assumptions-ledger.md` and `BsdExp.Conj`):

| constraint | source |
|---|---|
| C01 `R ≤ g` | Kummer map injective (standard) |
| C02 `g ≤ s`, `s ≡ g mod 2` | Cassels–Tate on `Ш[ℓ^∞]_fin`, `E(ℚ)[ℓ] = 0` |
| C03 `m ≤ 1 → R = m ∧ g = m` | Gross–Zagier, Kolyvagin, modularity (GZK) |
| C04 `g ≤ 1 → m = g` | `[AS-29]` `p`-converse in Selmer form |
| C05 `g ≡ m mod 2` | `[AS-30]` `p`-parity (Dokchitser–Dokchitser) |
| C06 `g ≤ a`, `g = 0 ↔ a = 0` | Mazur's control theorem (`IwasawaInputs`) |
| C07 `a ≡ g mod 2` | Jordan blocks of even length pair up (Howard arXiv:1202.6343 Cor. 4.3(d), per S-27) |
| C08 `a ≤ o` | `[AS-11]` Kato |
| C09 `o ≤ a` | `[AS-27]` Skinner–Urban (under their hypotheses) |
| C10 `o = 0 ↔ m = 0` | `[AS-19]` interpolation |
| C11 `2 ≤ m → 2 ≤ o` | `[AS-20]` Perrin-Riou (`ℓ` odd) |
| C12 `o ≡ m mod 2` | `[AS-21]` parity |

X-13's `a ≤ λ` (C06) has the free variable `λ` and its `k = g` (C13, the characteristic-0
Kurihara order) defines `k`; both are dropped here without loss. The layer over an imaginary
quadratic field `K` (C15–C20) and isogenies (C21) are not modelled: X-13 proved them conservative
(every `E`-only world extends), so they cannot derive a new row.

Main results:
* `not_derivable_*` — one countermodel for each open row (X-13 §3 table, the worlds of
  `closure.json`);
* `x3minus_of_known` and the `aux_*` theorems — the rows that *are* derivable (`X₃⁻`, I-09 #12,
  and X-13's auxiliary rows);
* `known_shift_up` / `known_shift_down` — the symmetry `S1` (`m ↦ m ± 2` for `m ≥ 2`): the known
  theorems see `ord_∞` only through `min(m, 2 + m mod 2)` (walls map, principle 19 (7));
* `kurihara_modp_not_of_bsd` — X-13 §0.4: the mod-`p` reading of the Kurihara order fails even in
  a world where BSD, `Ш` finite and `W2-ord` hold;
* `as24_of_as28`, `x4plus_of_as28_d2` … — what adding `[AS-28]` (and the depth-2 transfer
  `[AS-23]`) derives (S-27 check (10)), and `x5_not_of_as28_d2` — `X₅` still needs depth 3.

Only Lean core (`Nat`, `omega`, `decide`) is used.
-/

namespace BsdExp.KnownClosure

/-- An integer world: the numerical shadows of one curve at two primes `p, q` (see the module
docstring). -/
structure World where
  /-- Mordell–Weil rank. -/
  R : Nat
  /-- `ord_{s=1} L(E,s)`. -/
  m : Nat
  /-- Selmer corank, char. ideal order, `ord_{T=0} L_p`, `dim Sel(ℚ,E[p])` at `p`. -/
  gp : Nat
  ap : Nat
  op : Nat
  sp : Nat
  /-- The same at `q`. -/
  gq : Nat
  aq : Nat
  oq : Nat
  sq : Nat
  deriving DecidableEq, Repr

/-- The known theorems C01–C12 at one prime (module docstring table). -/
abbrev KnownAt (R m g a o s : Nat) : Prop :=
  R ≤ g ∧ (g ≤ s ∧ s % 2 = g % 2) ∧ (m ≤ 1 → R = m ∧ g = m) ∧ (g ≤ 1 → m = g) ∧
    g % 2 = m % 2 ∧ (g ≤ a ∧ (g = 0 ↔ a = 0)) ∧ a % 2 = g % 2 ∧ a ≤ o ∧ o ≤ a ∧
    (o = 0 ↔ m = 0) ∧ (2 ≤ m → 2 ≤ o) ∧ o % 2 = m % 2

/-- The known theorems at both primes. -/
abbrev Known (w : World) : Prop :=
  KnownAt w.R w.m w.gp w.ap w.op w.sp ∧ KnownAt w.R w.m w.gq w.aq w.oq w.sq

/-- A world where BSD (rank part), `Ш[ℓ^∞]` finite and `W2-ord` hold at both primes. -/
abbrev BSDWorld (w : World) : Prop :=
  w.R = w.m ∧ w.gp = w.R ∧ w.gq = w.R ∧ w.op = w.m ∧ w.oq = w.m

/-- The constant BSD world of rank `r` with `Ш[ℓ] = 0` at both primes. -/
def bsdWorld (r : Nat) : World := ⟨r, r, r, r, r, r, r, r, r, r⟩

/-- **Consistency**: the BSD worlds satisfy every known constraint (so `Known` is not vacuous and
does not contradict BSD). -/
theorem known_bsdWorld (r : Nat) : Known (bsdWorld r) ∧ BSDWorld (bsdWorld r) := by
  dsimp only [bsdWorld, Known, KnownAt, BSDWorld]
  omega

/-! ### Rows that do not follow from the known theorems (X-13 §3) -/

/-- I-09 #8 (`SI₂`): `r_p = 2 ⇒ r_q = 2` is not derivable. -/
theorem not_derivable_si2 : ¬ ∀ w, Known w → (w.gp = 2 → w.gq = 2) := fun h =>
  absurd (h ⟨0, 2, 2, 2, 2, 2, 4, 4, 4, 4⟩ (by decide) rfl) (by decide)

/-- I-09 #9 (parity `R ≡ ord_∞`): not derivable. -/
theorem not_derivable_parity : ¬ ∀ w, Known w → w.R % 2 = w.m % 2 := fun h =>
  absurd (h ⟨1, 2, 2, 2, 2, 2, 2, 2, 2, 2⟩ (by decide)) (by decide)

/-- I-09 #11 (`p`-converse in Selmer rank 2): `r_p = 2 ⇒ ord_∞ ≤ 2` is not derivable. -/
theorem not_derivable_pconverse2 : ¬ ∀ w, Known w → (w.gp = 2 → w.m ≤ 2) := fun h =>
  absurd (h ⟨0, 4, 2, 2, 2, 2, 2, 2, 2, 2⟩ (by decide) rfl) (by decide)

/-- I-09 #13 (`X₄⁺`): even `ord_∞ ≥ 4 ⇒ r_p ≥ 4` is not derivable. -/
theorem not_derivable_x4plus :
    ¬ ∀ w, Known w → (w.m % 2 = 0 → 4 ≤ w.m → 4 ≤ w.gp) := fun h =>
  absurd (h ⟨0, 4, 2, 2, 2, 2, 2, 2, 2, 2⟩ (by decide) rfl (by decide)) (by decide)

/-- I-09 #14 (`(Σ)₂`): `ord_∞ = 2 ⇒ R ≤ 2` is not derivable. -/
theorem not_derivable_sigma2 : ¬ ∀ w, Known w → (w.m = 2 → w.R ≤ 2) := fun h =>
  absurd (h ⟨3, 2, 4, 4, 4, 4, 4, 4, 4, 4⟩ (by decide) rfl) (by decide)

/-- I-09 #15 (`V₃^=`): `R = 3 ⇒ ord_∞ ≥ 3` is not derivable. -/
theorem not_derivable_v3 : ¬ ∀ w, Known w → (w.R = 3 → 3 ≤ w.m) := fun h =>
  absurd (h ⟨3, 2, 4, 4, 4, 4, 4, 4, 4, 4⟩ (by decide) rfl) (by decide)

/-- I-09 #16 (`(T)₂`): `ord_∞ = 2 ⇒ R ≥ 2` is not derivable. -/
theorem not_derivable_t2 : ¬ ∀ w, Known w → (w.m = 2 → 2 ≤ w.R) := fun h =>
  absurd (h ⟨0, 2, 2, 2, 2, 2, 2, 2, 2, 2⟩ (by decide) rfl) (by decide)

/-- `X₅`: `ord_∞ = 5 ⇒ r_p ≥ 5` is not derivable. -/
theorem not_derivable_x5 : ¬ ∀ w, Known w → (w.m = 5 → 5 ≤ w.gp) := fun h =>
  absurd (h ⟨0, 5, 3, 3, 3, 3, 3, 3, 3, 3⟩ (by decide) rfl) (by decide)

/-- `[AS-14]` (`Ш[p^∞]` finite, `r_p = R`) is not derivable. -/
theorem not_derivable_as14 : ¬ ∀ w, Known w → w.gp = w.R := fun h =>
  absurd (h ⟨0, 2, 2, 2, 2, 2, 2, 2, 2, 2⟩ (by decide)) (by decide)

/-- `[AS-17]` (the `(Σ)` half `ord_p ≤ ord_∞`) is not derivable. -/
theorem not_derivable_as17 : ¬ ∀ w, Known w → w.op ≤ w.m := fun h =>
  absurd (h ⟨1, 1, 1, 3, 3, 1, 1, 1, 1, 1⟩ (by decide)) (by decide)

/-- `[AS-18]` (the `(T)` half `ord_∞ ≤ ord_p`) is not derivable. -/
theorem not_derivable_as18 : ¬ ∀ w, Known w → w.m ≤ w.op := fun h =>
  absurd (h ⟨0, 4, 2, 2, 2, 2, 2, 2, 2, 2⟩ (by decide)) (by decide)

/-- `[AS-22]` (`ord_∞ = 2 ⇒ ord_p ≤ 2`) is not derivable. -/
theorem not_derivable_as22 : ¬ ∀ w, Known w → (w.m = 2 → w.op ≤ 2) := fun h =>
  absurd (h ⟨0, 2, 2, 4, 4, 2, 2, 2, 2, 2⟩ (by decide) rfl) (by decide)

/-- `[AS-23]` (even `ord_∞ ≥ 4 ⇒ ord_p ≥ 4`, the depth-2 transfer) is not derivable. -/
theorem not_derivable_as23 :
    ¬ ∀ w, Known w → (w.m % 2 = 0 → 4 ≤ w.m → 4 ≤ w.op) := fun h =>
  absurd (h ⟨0, 4, 2, 2, 2, 2, 2, 2, 2, 2⟩ (by decide) rfl (by decide)) (by decide)

/-- `[AS-24]` (`ord_∞ = 1 ⇒ ord_p ≤ 1`) is not derivable (a Jordan block of length 3). -/
theorem not_derivable_as24 : ¬ ∀ w, Known w → (w.m = 1 → w.op ≤ 1) := fun h =>
  absurd (h ⟨1, 1, 1, 3, 3, 1, 1, 1, 1, 1⟩ (by decide) rfl) (by decide)

/-- `[AS-28]` (no Jordan block at `T = 0`: `ord char = r_p`) is not derivable. -/
theorem not_derivable_as28 : ¬ ∀ w, Known w → w.ap = w.gp := fun h =>
  absurd (h ⟨1, 1, 1, 3, 3, 1, 1, 1, 1, 1⟩ (by decide)) (by decide)

/-- The auxiliary row `ord_p = 2 ⇒ ord_∞ = 2` is not derivable. -/
theorem not_derivable_aux_op_two : ¬ ∀ w, Known w → (w.op = 2 → w.m = 2) := fun h =>
  absurd (h ⟨0, 4, 2, 2, 2, 2, 2, 2, 2, 2⟩ (by decide) rfl) (by decide)

/-! ### Rows that are derivable -/

/-- **`X₃⁻`** (I-09 #12): `ord_∞ = 3 ⇒ r_p ≥ 3`, from C03–C05 only (`[AS-29]`, `[AS-30]`; the
route of X-12). The Lean theorem on the real data is
`BsdExp.PadicRoute.three_le_finrank_sel_of_order_three` (through `[AS-27]`, `[AS-28]`) and its
`p`-converse version in `BsdExp/SelmerConverse.lean`. -/
theorem x3minus_of_known (w : World) (hw : Known w) (h3 : w.m = 3) : 3 ≤ w.gp := by
  obtain ⟨⟨-, -, -, c4, c5, -, -, -, -, -, -, -⟩, -⟩ := hw
  rcases Nat.lt_or_ge w.gp 2 with hg | hg
  · have := c4 (by omega)
    omega
  · omega

/-- Auxiliary (X-13 §3): `ord_p ≤ 1 ⇒ ord_∞ = ord_p`, from C10–C12 (`[AS-19]`–`[AS-21]`). The
statement on the real data is `BsdExp.PadicRoute.order_eq_of_order_padic_le_one`. -/
theorem aux_op_le_one (w : World) (hw : Known w) (h : w.op ≤ 1) : w.m = w.op := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, c10, c11, c12⟩, -⟩ := hw
  rcases Nat.lt_or_ge w.m 2 with hm | hm
  · rcases Nat.eq_zero_or_pos w.op with ho | ho
    · rw [ho]
      exact c10.1 ho
    · have : w.m ≠ 0 := fun h0 => by have := c10.2 h0; omega
      omega
  · have := c11 hm
    omega

/-- Auxiliary: `r_p = 3 ⇒ ord_∞ ≥ 3` (C03, C05). -/
theorem aux_gp_three (w : World) (hw : Known w) (h : w.gp = 3) : 3 ≤ w.m := by
  obtain ⟨⟨-, -, c3, -, c5, -, -, -, -, -, -, -⟩, -⟩ := hw
  rcases Nat.lt_or_ge w.m 2 with hm | hm
  · have := (c3 (by omega)).2
    omega
  · omega

/-- Auxiliary: `dim Sel(ℚ, E[p]) ≤ 1 ⇒ ord_∞ = dim Sel(ℚ, E[p])` (C02, C04). -/
theorem aux_sp_le_one (w : World) (hw : Known w) (h : w.sp ≤ 1) : w.m = w.sp := by
  obtain ⟨⟨-, ⟨c2a, c2b⟩, -, c4, -, -, -, -, -, -, -, -⟩, -⟩ := hw
  have hg : w.gp = w.sp := by omega
  rw [← hg]
  exact c4 (by omega)

/-- Auxiliary (the corollary of X-12): `ord_∞ ≥ 2 ⇒ r_p ≥ 2 + (ord_∞ mod 2)`. -/
theorem aux_gp_ge (w : World) (hw : Known w) (h : 2 ≤ w.m) : 2 + w.m % 2 ≤ w.gp := by
  obtain ⟨⟨-, -, -, c4, c5, -, -, -, -, -, -, -⟩, -⟩ := hw
  rcases Nat.lt_or_ge w.gp 2 with hg | hg
  · have := c4 (by omega)
    omega
  · omega

/-! ### The symmetry `S1` (X-13 §0.3) -/

/-- `S1` at one prime, upward. -/
theorem knownAt_shift_up {R m g a o s : Nat} (h : KnownAt R m g a o s) (h2 : 2 ≤ m) :
    KnownAt R (m + 2) g a o s := by
  obtain ⟨c1, c2, -, c4, c5, c6, c7, c8, c9, -, c11, c12⟩ := h
  have ho := c11 h2
  refine ⟨c1, c2, fun h => absurd h (by omega), fun hg => absurd (c4 hg) (by omega), by omega,
    c6, c7, c8, c9, ⟨fun h0 => absurd h0 (by omega), fun h0 => absurd h0 (by omega)⟩,
    fun _ => ho, by omega⟩

/-- `S1` at one prime, downward. -/
theorem knownAt_shift_down {R m g a o s : Nat} (h : KnownAt R m g a o s) (h4 : 4 ≤ m) :
    KnownAt R (m - 2) g a o s := by
  obtain ⟨c1, c2, -, c4, c5, c6, c7, c8, c9, -, c11, c12⟩ := h
  have ho := c11 (by omega)
  refine ⟨c1, c2, fun h => absurd h (by omega), fun hg => absurd (c4 hg) (by omega), by omega,
    c6, c7, c8, c9, ⟨fun h0 => absurd h0 (by omega), fun h0 => absurd h0 (by omega)⟩,
    fun _ => ho, by omega⟩

/-- `S1`, upward: for `ord_∞ ≥ 2`, replacing `ord_∞` by `ord_∞ + 2` keeps every known constraint.
The known theorems see `ord_∞` only through `min(m, 2 + m mod 2)`. -/
theorem known_shift_up (w : World) (hw : Known w) (h2 : 2 ≤ w.m) :
    Known { w with m := w.m + 2 } :=
  ⟨knownAt_shift_up hw.1 h2, knownAt_shift_up hw.2 h2⟩

/-- `S1`, downward: for `ord_∞ ≥ 4`, replacing `ord_∞` by `ord_∞ - 2` keeps every known
constraint. -/
theorem known_shift_down (w : World) (hw : Known w) (h4 : 4 ≤ w.m) :
    Known { w with m := w.m - 2 } :=
  ⟨knownAt_shift_down hw.1 h4, knownAt_shift_down hw.2 h4⟩

/-- `S1` as an equivalence: for `m ≥ 2`, `Known` holds at `m` iff it holds at `m + 2`. -/
theorem known_iff_shift (w : World) (h2 : 2 ≤ w.m) :
    Known w ↔ Known { w with m := w.m + 2 } := by
  constructor
  · exact fun hw => known_shift_up w hw h2
  · intro hw
    have h := known_shift_down _ hw (by simp only; omega)
    simp only [Nat.add_sub_cancel] at h
    exact h

/-! ### The mod-`p` Kurihara reading fails in a BSD world (X-13 §0.4) -/

/-- The mod-`p` reading of walls-map principle 19 (2) (K1): `ord_∞ ≤ 1 ⇒` the mod-`p` Kurihara
order (`= dim Sel(ℚ, E[p])`, C14) equals `ord_∞`. It fails in a world where BSD, `Ш` finite and
`W2-ord` hold (`Ш[p] ≠ 0`: `dim Sel(ℚ, E[p]) = 2`, rank `0`; X-13's curve 1058d1, `p = 5`, is of
this shape). The characteristic-0 reading (`k = g`, C13) is fine. -/
theorem kurihara_modp_not_of_bsd :
    ∃ w, Known w ∧ BSDWorld w ∧ w.m ≤ 1 ∧ w.sp ≠ w.m := by
  refine ⟨⟨0, 0, 0, 0, 0, 2, 0, 0, 0, 0⟩, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ### Adding `[AS-28]` and the depth-2 transfer (S-27 check (10)) -/

/-- `[AS-28]` at `p` (no Jordan block: `a_p = g_p`) gives `[AS-24]`. -/
theorem as24_of_as28 (w : World) (hw : Known w) (h28 : w.ap = w.gp) (h1 : w.m = 1) :
    w.op ≤ 1 := by
  obtain ⟨⟨-, -, c3, -, -, -, -, -, c9, -, -, -⟩, -⟩ := hw
  have := (c3 (by omega)).2
  omega

/-- The depth-2 transfer `[AS-23]` at `p`, read on the model. -/
abbrev D2 (w : World) : Prop := w.m % 2 = 0 → 4 ≤ w.m → 4 ≤ w.op

/-- `[AS-28] ∧ [AS-23]` at `p` give `X₄⁺` (I-09 #13). -/
theorem x4plus_of_as28_d2 (w : World) (hw : Known w) (h28 : w.ap = w.gp) (hD : D2 w)
    (he : w.m % 2 = 0) (h4 : 4 ≤ w.m) : 4 ≤ w.gp := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, c9, -, -, -⟩, -⟩ := hw
  have := hD he h4
  omega

/-- `[AS-28] ∧ [AS-23]` at `p` give the auxiliary row `ord_p = 2 ⇒ ord_∞ = 2`. -/
theorem aux_op_two_of_d2 (w : World) (hw : Known w) (hD : D2 w) (h : w.op = 2) : w.m = 2 := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, c10, -, c12⟩, -⟩ := hw
  have hm0 : w.m ≠ 0 := fun h0 => by have := c10.2 h0; omega
  have : ¬ (w.m % 2 = 0 ∧ 4 ≤ w.m) := fun ⟨he, h4⟩ => by have := hD he h4; omega
  omega

/-- `[AS-28] ∧ [AS-23]` at `p` give I-09 #11 (`r_p = 2 ⇒ ord_∞ ≤ 2`). -/
theorem pconverse2_of_as28_d2 (w : World) (hw : Known w) (h28 : w.ap = w.gp) (hD : D2 w)
    (h : w.gp = 2) : w.m ≤ 2 := by
  obtain ⟨⟨-, -, c3, -, c5, -, -, -, c9, -, -, -⟩, -⟩ := hw
  have hm : ¬ w.m ≤ 1 := fun h1 => by have := (c3 h1).2; omega
  have : ¬ (w.m % 2 = 0 ∧ 4 ≤ w.m) := fun ⟨he, h4⟩ => by have := hD he h4; omega
  omega

/-- `X₅` is still not derivable with `[AS-28]` at both primes and the depth-2 transfer at both
primes: it needs depth 3 (`BsdExp.Conj.W2OrdDepth 3`). -/
theorem x5_not_of_as28_d2 :
    ¬ ∀ w, Known w → w.ap = w.gp → w.aq = w.gq → D2 w →
      (w.m % 2 = 0 → 4 ≤ w.m → 4 ≤ w.oq) → (w.m = 5 → 5 ≤ w.gp) := fun h =>
  absurd (h ⟨0, 5, 3, 3, 3, 3, 3, 3, 3, 3⟩ (by decide) rfl rfl (by decide) (by decide) rfl)
    (by decide)

end BsdExp.KnownClosure
