
/-!
# The factorization lemma for depth transfer (A-26, F-18)

**Setting (not checked by Lean; the lemma below is pure arithmetic).** For a self-dual motive `M`
over `ℚ` with root number `ε_M`, write `ord_∞ M = ord_{s=1} L(M,s)` and `ord_p M = ord_{T=0} L_p(M)`
(good ordinary `p`), and `par_M = (1 - ε_M)/2 ∈ {0, 1}`, which is the parity of both orders
(`[AS-21]` for elliptic curves). Suppose the `∞ → p` transfer of vanishing is known up to depth `d`
for every self-dual `M`: then the best known lower bound for `ord_p M` in terms of
`k = ord_∞ M` is

  `κ_d(k, par_M) = min(k, (min(k, d+1) rounded up to the parity par_M))`.

Today `d = 1` (interpolation, Perrin-Riou's `p`-adic Gross–Zagier and parity, `[AS-19]`–`[AS-21]`):
`κ_1(k, 0) = min(k, 2)` and `κ_1(k, 1) = min(k, 3)` (`kappa_one_even`, `kappa_one_odd`), the known
range of the `(T)` half (`BsdExp.PadicRoute.w2OrdGe_of_order_le_three`).

**The lemma** (A-26 §2, strengthened by F-18 §2). Let `L(M) = L(E) · L(N)` with `N` self-dual
(e.g. `M = E/K`, `N = E^K`, `L_p(E/K) = L_p(E) L_p(E^K)`, Perrin-Riou (1.1)). Then
`ord_∞ M = m + n` (`m = ord_∞ E`, `n = ord_∞ N`), `par_M ≡ par_E + par_N` and `par_N ≡ n`. Using
the known bound on `M` and any known value `x ≥ κ_d(n, par_N)` of `ord_p N`, the bound obtained for
`E` is `κ_d(m+n, par_M) - x`, rounded up to `par_E`. `factorDepth` says it never exceeds the direct
bound `κ_d(m, par_E)`: **a self-dual factorization does not improve the known depth.** In
particular `ord_p N = n` (the best case) gives nothing either (`factorDepth_simple`).

Consequence used in A-26: going through `K` (`L_p(E/K) = L_p(E) L_p(E^K)`) raises the depth
needed for `[AS-23]` from `2` to `3`, since the forced zero of `E^K` uses up the first derivative.

These are lemmas about natural numbers only (Lean core, no Mathlib import; `omega` after naming
the three `min`s). They carry no hypothesis, so they are not registered
in `tools/experimental-targets.txt`; they live in the experimental zone because their reading is
about conjectural depth transfers (A-26, ledger `[AS-23]`).
-/

namespace BsdExp.FactorDepth

/-- Round `x` up to the parity `par ∈ {0, 1}`. -/
def roundUp (x par : Nat) : Nat := if x % 2 = par then x else x + 1

/-- `κ_d(k, par)`: the lower bound for `ord_p M` from `ord_∞ M = k` when the `∞ → p` transfer is
known to depth `d`: `min(k, d+1)` rounded up to the parity `par`, capped at `k`. -/
def κ (d k par : Nat) : Nat :=
  min (if min k (d + 1) % 2 = par then min k (d + 1) else min k (d + 1) + 1) k

/-- Depth `1`, even parity (`ε = +1`): `κ_1(k, 0) = min(k, 2)`. -/
theorem kappa_one_even (k : Nat) (hk : k % 2 = 0) : κ 1 k 0 = min k 2 := by
  simp only [κ]
  split <;> omega

/-- Depth `1`, odd parity (`ε = -1`): `κ_1(k, 1) = min(k, 3)`. -/
theorem kappa_one_odd (k : Nat) (hk : k % 2 = 1) : κ 1 k 1 = min k 3 := by
  simp only [κ]
  split <;> omega

/-- `κ_d(k, par) ≤ k`: the bound never exceeds the analytic order. -/
theorem kappa_le (d k par : Nat) : κ d k par ≤ k :=
  Nat.min_le_right _ _

/-- **The factorization lemma** (A-26 §2 in the form fixed by F-18 §2). For `ord_∞ E = m` with
parity `pe` (`m ≡ pe`), `ord_∞ N = n`, any value `x` of `ord_p N` at least its known bound
`κ_d(n, n mod 2)`, the bound `κ_d(m+n, pe+n) - x` for `ord_p E`, rounded up to `pe`, is at most
the direct bound `κ_d(m, pe)`. -/
theorem factorDepth (d m n x pe : Nat) (hpe : pe < 2) (hm : m % 2 = pe)
    (hx : κ d n (n % 2) ≤ x) :
    roundUp (κ d (m + n) ((pe + n) % 2) - x) pe ≤ κ d m pe := by
  simp only [κ] at hx ⊢
  generalize hb1 : min (m + n) (d + 1) = b1 at *
  generalize hb2 : min m (d + 1) = b2 at *
  generalize hb3 : min n (d + 1) = b3 at *
  have h1 : b1 ≤ m + n ∧ b1 ≤ d + 1 ∧ (b1 = m + n ∨ b1 = d + 1) := by omega
  have h2 : b2 ≤ m ∧ b2 ≤ d + 1 ∧ (b2 = m ∨ b2 = d + 1) := by omega
  have h3 : b3 ≤ n ∧ b3 ≤ d + 1 ∧ (b3 = n ∨ b3 = d + 1) := by omega
  clear hb1 hb2 hb3
  split at hx <;> split <;> split <;> simp only [roundUp] <;> split <;> omega

/-- The form of the S-22 ticket (`ord_p N = n`, no rounding, no parity hypothesis on `m`; it holds
for every `pe`). -/
theorem factorDepth_simple (d m n pe : Nat) :
    κ d (m + n) ((pe + n) % 2) - n ≤ κ d m pe := by
  simp only [κ]
  generalize hb1 : min (m + n) (d + 1) = b1
  generalize hb2 : min m (d + 1) = b2
  have h1 : b1 ≤ m + n ∧ b1 ≤ d + 1 ∧ (b1 = m + n ∨ b1 = d + 1) := by omega
  have h2 : b2 ≤ m ∧ b2 ≤ d + 1 ∧ (b2 = m ∨ b2 = d + 1) := by omega
  clear hb1 hb2
  split <;> split <;> omega

/-- The parity hypothesis `m % 2 = pe` of `factorDepth` cannot be dropped (F-18 §2, item 4):
for `d = m = n = x = 0` and `pe = 1` the rounded bound is `1 > 0 = κ_0(0, 1)`. -/
theorem factorDepth_needs_parity :
    ¬ (roundUp (κ 0 (0 + 0) ((1 + 0) % 2) - 0) 1 ≤ κ 0 0 1) := by
  decide

/-! ### The depth ladder (L-10)

The lemmas below read `κ_d` as the bound obtained from a *ladder* of depth transfers: `n = ord_p`,
`m = ord_∞`, `[AS-19]` (`n = 0 → m = 0`), `[AS-21]` (`m ≡ n mod 2`) and, for each depth
`1 ≤ j ≤ d`, the transfer `[AS-31]` at depth `j`, which is only needed for the parity
`m ≡ j mod 2` (for the other parity it follows from depth `j - 1` and parity). They are used in
`BsdExp.PadicRoute.kappa_le_order` (file `BsdExp/DepthLadder.lean`). -/

/-- **`κ_d` is the bound given by the depth ladder.** Interpolation, parity and the depth-`j`
transfers for `1 ≤ j ≤ d` (each only in the parity `j ≡ m`) give `κ_d(m, m mod 2) ≤ n`. -/
theorem kappa_le_of_ladder (d m n : Nat) (h0 : n = 0 → m = 0) (hpar : m % 2 = n % 2)
    (hstep : ∀ j, 1 ≤ j → j ≤ d → j % 2 = m % 2 → j + 1 ≤ m → j + 1 ≤ n) :
    κ d m (m % 2) ≤ n := by
  have hle : κ d m (m % 2) ≤ m := Nat.min_le_right _ _
  by_cases hm : m ≤ d + 2
  · suffices m ≤ n by omega
    by_cases hm2 : m ≤ 2
    · omega
    · have := hstep (m - 2) (by omega) (by omega) (by omega) (by omega)
      omega
  · have hA : d % 2 = m % 2 → 1 ≤ d → d + 1 ≤ n := fun h h1 =>
      hstep d h1 (Nat.le_refl d) h (by omega)
    have hB : d % 2 ≠ m % 2 → 2 ≤ d → d ≤ n := fun h h2 => by
      have := hstep (d - 1) (by omega) (by omega) (by omega) (by omega)
      omega
    simp only [κ]
    rw [Nat.min_eq_right (by omega : d + 1 ≤ m)]
    split <;> omega

/-- **`κ_d` is optimal for the ladder**: `n = κ_d(m, m mod 2)` satisfies every hypothesis of
`kappa_le_of_ladder`, so interpolation, parity and the transfers up to depth `d` give no better
lower bound for `ord_p`. -/
theorem kappa_optimal (d m : Nat) :
    let n := κ d m (m % 2)
    (n = 0 → m = 0) ∧ m % 2 = n % 2 ∧
      ∀ j, 1 ≤ j → j ≤ d → j % 2 = m % 2 → j + 1 ≤ m → j + 1 ≤ n := by
  simp only [κ]
  generalize hb : min m (d + 1) = b
  have h : b ≤ m ∧ b ≤ d + 1 ∧ (b = m ∨ b = d + 1) := by omega
  clear hb
  refine ⟨?_, ?_, ?_⟩ <;> split <;> omega

/-- The ladder up to depth `d` gives the full order `ord_∞ = m` exactly when `m ≤ d + 2`:
`κ_d(m, m mod 2) = m` for `m ≤ d + 2`. -/
theorem kappa_eq_of_le (d m : Nat) (hm : m ≤ d + 2) : κ d m (m % 2) = m := by
  simp only [κ]
  generalize hb : min m (d + 1) = b
  have h : b ≤ m ∧ b ≤ d + 1 ∧ (b = m ∨ b = d + 1) := by omega
  clear hb
  split <;> omega

/-- ... and not beyond: for `m ≥ d + 3`, `κ_d(m, m mod 2) < m`. -/
theorem kappa_lt_of_lt (d m : Nat) (hm : d + 2 < m) : κ d m (m % 2) < m := by
  simp only [κ]
  rw [Nat.min_eq_right (by omega : d + 1 ≤ m)]
  split <;> omega

end BsdExp.FactorDepth
