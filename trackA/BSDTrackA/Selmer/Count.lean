import BSDTrackA.Selmer.Elliptic
import BSDTrackA.ConditionalRank

/-!
# Counting the genuine Selmer group (L-30, M3)

From the descent sequence `0 → E(K)/n → Sel_n(E/K) → Ш(E/K)[n] → 0`
(`BSDSelmer.Elliptic.descent_exact_sequence`):

* `card_selmer` : `#Sel_n(E/K) = [E(K) : nE(K)] · #Ш(E/K)[n]` (number fields).
* `card_selmer_rat` : `#Sel_n(E/ℚ) = n^rank · #E(ℚ)[n] · #Ш(E/ℚ)[n]` (Mordell–Weil, proved).
* `selmer_bound_iff` : with `rank ≥ r` and `Sel_n` finite, `#Sel_n ≤ n^r · #E(ℚ)[n]` iff
  `rank = r ∧ Ш[n] = 0` — the genuine form of the statement that `L-21`/`ConditionalRank` use
  with an abstract or descent-level Selmer bound.
* `bsdRank_of_genuine_selmer_bound` : `BSDTrackA.bsdRank_of_selmer_bound` with the hypothesis
  stated on the genuine `Sel_n(E/ℚ)` (a reduction; walls do not move).

Hypotheses beyond those of the descent sequence: finiteness of `Sel_n` where the statement needs
it (known theorem, not formalised for general `n` here).
-/

set_option linter.unusedSectionVars false

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine

namespace BSDSelmer.Count

/-- Cardinality in a short exact piece `A →f B →g C` (exact at `B`):
`#B = #(A / ker f) · #(im g)`, with `Nat.card` (so `0` for infinite groups). -/
theorem card_middle {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) (hfg : Function.Exact f g) :
    Nat.card B = Nat.card (A ⧸ f.ker) * Nat.card g.range := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup g.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange g).toEquiv, mul_comm]
  congr 1
  have hker : g.ker = f.range := by
    ext y; rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]; exact hfg y
  rw [hker]
  exact Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv.symm

open BSDSelmer.Kummer BSDSelmer.Elliptic

section numberField

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] (W : Affine K) (n : ℤ)

/-- `Ш(E/K)[n]`. -/
def shaTors : AddSubgroup W.tateShafarevich := (zsmulAddGroupHom (α := W.tateShafarevich) n).ker

variable (hdiv : ∀ P : W.galoisRepresentation, ∃ Q, n • Q = P)

lemma ker_kummerE : (kummerE W n hdiv).ker = (zsmulAddGroupHom (α := W.Point) n).range := by
  ext P
  rw [AddMonoidHom.mem_ker, kummerE_eq_zero_iff, AddMonoidHom.mem_range]
  rfl

include hdiv in
lemma range_shaMap : (shaMap W n).range = shaTors W n := by
  ext t
  rw [AddMonoidHom.mem_range, shaTors, AddMonoidHom.mem_ker, zsmulAddGroupHom_apply]
  constructor
  · rintro ⟨x, rfl⟩
    exact Subtype.ext (smul_shaMap W n x)
  · intro ht
    exact shaMap_surjective W n hdiv t (congrArg Subtype.val ht)

include hdiv in
/-- **`#Sel_n(E/K) = [E(K) : nE(K)] · #Ш(E/K)[n]`** for the genuine Selmer and Tate–Shafarevich
groups (with `Nat.card`, so both sides are `0` when one of the groups is infinite). -/
theorem card_selmer :
    Nat.card (selmerOf n W.tateShafarevich) =
      (zsmulAddGroupHom (α := W.Point) n).range.index * Nat.card (shaTors W n) := by
  rw [Count.card_middle _ _ (exact_kummerE_shaMap W n hdiv), ker_kummerE W n hdiv,
    range_shaMap W n hdiv]
  rfl

end numberField

section rat

open BSDTrackA

variable (W : WeierstrassCurve ℚ) [W.IsElliptic] (n : ℕ)
  (hdiv : ∀ P : W.toAffine.galoisRepresentation, ∃ Q, (n : ℤ) • Q = P)

lemma zsmul_range_eq :
    (zsmulAddGroupHom (α := W.toAffine.Point) (n : ℤ)).range =
      (nsmulAddMonoidHom n : W.toAffine.Point →+ W.toAffine.Point).range := by
  ext P
  simp only [AddMonoidHom.mem_range, zsmulAddGroupHom_apply, nsmulAddMonoidHom_apply, natCast_zsmul]

include hdiv in
/-- **`#Sel_n(E/ℚ) = n^rank · #E(ℚ)[n] · #Ш(E/ℚ)[n]`** for the genuine `n`-Selmer group
(`n ≠ 0`, `Nat.card`). -/
theorem card_selmer_rat (hn : n ≠ 0) :
    Nat.card (selmerOf (n : ℤ) W.toAffine.tateShafarevich) =
      n ^ mwRank W * Nat.card (nsmulAddMonoidHom n : W.toAffine.Point →+ W.toAffine.Point).ker *
        Nat.card (shaTors W.toAffine n) := by
  have : AddGroup.FG W.toAffine.Point := mordellWeil_rat W
  rw [card_selmer W.toAffine (n : ℤ) hdiv, zsmul_range_eq, index_nsmul_eq _ hn]
  rfl

include hdiv in
/-- If `Sel_n` is finite then so is `Ш[n]`, and `#Ш[n] ≥ 1`. -/
lemma card_shaTors_pos [Finite (selmerOf (n : ℤ) W.toAffine.tateShafarevich)] :
    0 < Nat.card (shaTors W.toAffine n) := by
  have hsurj : Function.Surjective
      (fun x => (⟨shaMap W.toAffine n x, by
        rw [← range_shaMap W.toAffine n hdiv]; exact ⟨x, rfl⟩⟩ : shaTors W.toAffine n)) := by
    rintro ⟨t, ht⟩
    rw [← range_shaMap W.toAffine n hdiv] at ht
    obtain ⟨x, rfl⟩ := ht
    exact ⟨x, rfl⟩
  have : Finite (shaTors W.toAffine n) := Finite.of_surjective _ hsurj
  exact Nat.card_pos

include hdiv in
/-- **The genuine form of the Selmer bound** (M3 of L-30): if `W(ℚ)` has rank at least `r` and
`Sel_n` is finite (`n ≥ 2`), then `#Sel_n(E/ℚ) ≤ n^r · #E(ℚ)[n]` iff `rank E(ℚ) = r` and
`Ш(E/ℚ)[n] = 0`. -/
theorem selmer_bound_iff [Finite (selmerOf (n : ℤ) W.toAffine.tateShafarevich)] (hn : 2 ≤ n)
    (r : ℕ) (hr : r ≤ mwRank W) :
    Nat.card (selmerOf (n : ℤ) W.toAffine.tateShafarevich) ≤
        n ^ r * Nat.card (nsmulAddMonoidHom n : W.toAffine.Point →+ W.toAffine.Point).ker ↔
      mwRank W = r ∧ shaTors W.toAffine n = ⊥ := by
  have : AddGroup.FG W.toAffine.Point := mordellWeil_rat W
  have he := card_ker_nsmul_pos W.toAffine.Point (n := n) (by omega)
  have hs := card_shaTors_pos W n hdiv
  rw [card_selmer_rat W n hdiv (by omega)]
  set e := Nat.card (nsmulAddMonoidHom n : W.toAffine.Point →+ W.toAffine.Point).ker
  set s := Nat.card (shaTors W.toAffine n)
  have hpow : n ^ r ≤ n ^ mwRank W := Nat.pow_le_pow_right (by omega) hr
  constructor
  · intro h
    have h1 : n ^ mwRank W * s ≤ n ^ r := by
      have : n ^ mwRank W * s * e ≤ n ^ r * e := by
        calc n ^ mwRank W * s * e = n ^ mwRank W * e * s := by ring
          _ ≤ n ^ r * e := h
      exact Nat.le_of_mul_le_mul_right this he
    have hs1 : s = 1 := by
      have : n ^ mwRank W * s ≤ n ^ mwRank W * 1 := by rw [mul_one]; exact h1.trans hpow
      have := Nat.le_of_mul_le_mul_left this (by positivity)
      omega
    have hrk : n ^ mwRank W ≤ n ^ r := by rw [hs1, mul_one] at h1; exact h1
    refine ⟨le_antisymm ((Nat.pow_le_pow_iff_right hn).1 hrk) hr, ?_⟩
    have : Finite (shaTors W.toAffine n) := Nat.finite_of_card_ne_zero (by omega)
    exact (AddSubgroup.eq_bot_iff_card _).2 hs1
  · rintro ⟨hrk, hbot⟩
    have hs1 : s = 1 := by
      show Nat.card (shaTors W.toAffine n) = 1
      rw [hbot]; exact AddSubgroup.card_bot
    rw [hs1, hrk, mul_one]

include hdiv in
/-- **Conditional rank part of BSD from a bound on the genuine `n`-Selmer group.** Same as
`BSDTrackA.bsdRank_of_selmer_bound`, with the descent hypothesis replaced by a bound on the
genuine `Sel_n(E/ℚ) ⊆ H¹(G_ℚ, E[n])` (cut out by local conditions at every place,
`ellSelmer_eq`). Hypotheses: analytic continuation (known theorem: modularity), `ord = r`
(analytic input), `r` independent points, `Sel_n` finite (known theorem), `n`-divisibility of
`E(ℚ̄)` (known theorem), and the Selmer bound (equivalent to `rank = r ∧ Ш[n] = 0` by
`selmer_bound_iff`; open for `r ≥ 2`). This is a reduction, not a result beyond analytic rank ≤ 1. -/
theorem bsdRank_of_genuine_selmer_bound (r : ℕ) (hn : 2 ≤ n)
    [Finite (selmerOf (n : ℤ) W.toAffine.tateShafarevich)]
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    (hord : analyticOrderAt f 1 = (r : ℕ∞))
    (hpts : ∃ P : Fin r → W.toAffine.Point, LinearIndependent ℤ P)
    (hsel : Nat.card (selmerOf (n : ℤ) W.toAffine.tateShafarevich) ≤
        n ^ r * Nat.card (nsmulAddMonoidHom n : W.toAffine.Point →+ W.toAffine.Point).ker) :
    BSDRank W := by
  refine bsdRank_of_selmer_bound W r f hf hL hord hpts ⟨n, hn, ?_⟩
  have : AddGroup.FG W.toAffine.Point := mordellWeil_rat W
  rw [index_nsmul_eq _ (by omega)]
  have hs := card_shaTors_pos W n hdiv
  rw [card_selmer_rat W n hdiv (by omega)] at hsel
  calc n ^ Module.finrank ℤ W.toAffine.Point * _ ≤ n ^ mwRank W * _ * Nat.card (shaTors W.toAffine n) :=
        Nat.le_mul_of_pos_right _ hs
    _ ≤ _ := hsel

end rat

end BSDSelmer.Count
