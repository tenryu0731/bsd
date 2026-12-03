import Mathlib

/-!
# Fine Selmer and point-control hypotheses `[AS-58]`–`[AS-60]` (L-25)

Ledger entries of `bsd-research/assumptions-ledger.md` registered by L-25 (ticket
`review/S-60-tickets.md` §5 (2)(3)). As everywhere in the experimental zone they are definitions
used as hypotheses (never `axiom`s), stated on abstract data standing for the Iwasawa-theoretic
objects (Mathlib has no Selmer group or Iwasawa module; see `BsdExp.PadicRoute`).

* `[AS-58]` `FineSelmerNoJordan` — `Sch_0(E,p)` (A-61).
* `[AS-59]` `LocPOneBit` — the `loc_p`-direction bit (A-61).
* `[AS-60]` `PointControl` — point control over the anticyclotomic tower (I-23).
* `ShaFiniteK`, `RankParityK` — the `K`-forms of `[AS-14]` and `[AS-54]` used by the I-23
  worlds (`BsdExp.PointControl`). They are not new ledger numbers.
-/

namespace BsdExp.Conj

/-- **[AS-58] `Sch_0(E,p)`**: the fine Selmer module has no Jordan block at `T = 0`. Here `V0`
stands for `Sel_0(ℚ_∞, E[p^∞])^∨ ⊗ ℚ_p` and `T0` for `γ - 1` on it (Kim, arXiv:2203.12159v6,
(1.3): all `m_i = 1`; A-61). Strength: open (`p`-adic only). Implied by `[AS-28]`
(`BsdExp.FineSelmer.fineSelmerNoJordan_of_selmerNoJordan`, proposition A61 (a)); not BSD-hard.
With Kato's inequality it is equivalent to Kim's conjecture 1.14 (`[AS-57]`) modulo `IMC_X`
(A-61, recalled from memory for `IMC_X ⇐ [AS-11] ∧ [AS-27]`). Empty when `rank = 1`. -/
def FineSelmerNoJordan {K : Type*} [Field K] {V0 : Type*} [AddCommGroup V0] [Module K V0]
    (T0 : Module.End K V0) : Prop :=
  ∀ v : V0, T0 (T0 v) = 0 → T0 v = 0

/-- **[AS-59] The `loc_p`-direction bit**: the image `C ⊂ X_Sel ⊗ ℚ_p` of the Poitou–Tate map
`H¹_{/f,Iw}(ℚ_p, T) → X_Sel` (a cyclic module, `C ≅ R/X^k` after localisation at `X`) has no Jordan
block at `T = 0`, i.e. its `X`-length is `k ≤ 1`. For `rank E(ℚ) ≥ 1` one has `k ≥ 1` (non-vanishing
of `loc_p`, A61 (e)), so this is `k = 1`. Strength: open; for `rank = 1` it is `[AS-28]` itself, so
(with `Ш` finite) `h_p(P,P) ≠ 0`, the rank-one Schneider conjecture (A-61 T9). -/
def LocPOneBit {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (T : Module.End K V) (C : Submodule K V) : Prop :=
  ∀ v ∈ C, T (T v) = 0 → T v = 0

/-- **[AS-60] Point control `PC(E,p,K)`**: `c_n = #H¹(Gal(K_n/K), E(K_n))` is bounded in `n`, for
the anticyclotomic `ℤ_p`-extension `K_∞/K` of an imaginary quadratic `K` satisfying the Heegner
hypothesis (I-23, `review/I-23-descent.md` §2). Here `c` is abstract data standing for `n ↦ c_n`.
Strength: open; strictly weaker than `Ш(E/K)[p^∞]` finite (`BsdExp.PointControl.t12_sha_world`);
does not imply the rank parity over `K` (`BsdExp.PointControl.t12_parity_world`); implies
`rank E(K) ≥ 1` (`BsdExp.PointControl.one_le_rank_of_pointControl`). -/
def PointControl (c : ℕ → ℕ) : Prop := ∃ B : ℕ, ∀ n, c n ≤ B

/-- **`[AS-14]` over `K`**: `Ш(E/K)[p^∞]` is finite, i.e. `rank E(K) = corank Sel_{p^∞}(E/K)`.
`r` and `s` are abstract data standing for these two numbers. Strength: open (BSD-hard for
`rank ≥ 2`). -/
def ShaFiniteK (r s : ℕ) : Prop := r = s

/-- **`[AS-54]` over `K`** (Heegner hypothesis, so the root number of `E/K` is `-1`): the rank
parity conjecture for `E/K` says `rank E(K)` is odd. `r` stands for `rank E(K)`. Strength: open. -/
def RankParityK (r : ℕ) : Prop := Odd r

end BsdExp.Conj
