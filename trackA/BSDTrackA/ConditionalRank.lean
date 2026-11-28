import BSDTrackA.RankFormula
import BSDTrackA.Statement

/-!
# `|G / nG| = n^rank · |G[n]|` for every `n ≠ 0`, and a conditional rank-`r` BSD theorem

`RankFormula.lean` proves the formula for `n = 2`. Here it is proved for every `n ≠ 0`,
so that an `n`-descent (or a `p`-Selmer bound for any prime `p`) can be turned into a rank bound.

The conditional theorem `bsdRank_of_selmer_bound` isolates exactly what is missing for the rank
part of BSD in analytic rank `r`. Its hypotheses are stated as hypotheses of the theorem, not as
axioms, and every one of them is used:

* `hf`, `hL`, `hord`: the L-series has an entire continuation whose order of vanishing at `1`
  is `r`. This is the analytic input; it is part of the conclusion `BSDRank` as well.
* `hpts`: `r` points of `W(ℚ)` that are `ℤ`-linearly independent, so `rank ≥ r`.
* `hsel`: for some `n ≥ 1`, `[W(ℚ) : nW(ℚ)] ≤ n^r · |W(ℚ)[n]|`, so `rank ≤ r`.

How `hsel` would be supplied (methods-log A33–A41). For a prime `p`, the image of
`W(ℚ)/pW(ℚ)` lies in the `p`-Selmer group. Kim's structure theorem says the Selmer group has
`ℤ/p`-dimension `r + dim W(ℚ)[p]` as soon as some Kurihara number of depth `r` is nonzero mod `p`.
The Archimedean–Kurihara comparison (AKC, checked numerically for `r ≤ 4`) predicts that such a
Kurihara number exists whenever `L^{(r)}(1) ≠ 0` and `p` does not divide the rational number
`L^{(r)}(1)/(r!·Ω·Reg)`. Neither Kim's theorem nor AKC is formalised here, and AKC is open for
`r ≥ 2`. That is why `hsel` is a hypothesis.
-/

open Module

namespace BSDTrackA

/-- For a finite abelian group, `[T : nT] = |T[n]|`. -/
lemma index_nsmul_eq_card_ker_of_finite (T : Type*) [AddCommGroup T] [Finite T] (n : ℕ) :
    (nsmulAddMonoidHom n : T →+ T).range.index = Nat.card (nsmulAddMonoidHom n : T →+ T).ker := by
  set f := (nsmulAddMonoidHom n : T →+ T)
  have h1 := f.ker.card_mul_index
  have h2 := f.range.card_mul_index
  rw [AddSubgroup.index_ker] at h1
  have hpos : 0 < Nat.card f.range := Nat.card_pos
  have : Nat.card f.range * f.range.index = Nat.card f.range * Nat.card f.ker := by
    rw [h2, ← h1, mul_comm]
  exact Nat.eq_of_mul_eq_mul_left hpos this

lemma range_nsmul_prod (A B : Type*) [AddCommGroup A] [AddCommGroup B] (n : ℕ) :
    (nsmulAddMonoidHom n : A × B →+ A × B).range =
      (nsmulAddMonoidHom n : A →+ A).range.prod (nsmulAddMonoidHom n : B →+ B).range := by
  ext ⟨a, b⟩
  simp only [AddMonoidHom.mem_range, nsmulAddMonoidHom_apply, AddSubgroup.mem_prod,
    Prod.exists, Prod.smul_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨x, y, hx, hy⟩; exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩; exact ⟨x, y, hx, hy⟩

lemma card_ker_nsmul_prod (A B : Type*) [AddCommGroup A] [AddCommGroup B] (n : ℕ) :
    Nat.card (nsmulAddMonoidHom n : A × B →+ A × B).ker =
      Nat.card (nsmulAddMonoidHom n : A →+ A).ker *
        Nat.card (nsmulAddMonoidHom n : B →+ B).ker := by
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun x => (⟨x.1.1, ?_⟩, ⟨x.1.2, ?_⟩)
      invFun := fun y => ⟨(y.1.1, y.2.1), ?_⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  · have := x.2; simp only [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] at this ⊢
    exact congrArg Prod.fst this
  · have := x.2; simp only [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] at this ⊢
    exact congrArg Prod.snd this
  · have h1 := y.1.2; have h2 := y.2.2
    simp only [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] at h1 h2 ⊢
    exact Prod.ext h1 h2

lemma index_nsmul_congr {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) (n : ℕ) :
    (nsmulAddMonoidHom n : G →+ G).range.index = (nsmulAddMonoidHom n : H →+ H).range.index := by
  have : (nsmulAddMonoidHom n : G →+ G).range.map (e : G →+ H) =
      (nsmulAddMonoidHom n : H →+ H).range := by
    ext h
    simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range, nsmulAddMonoidHom_apply]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨e x, by simp⟩
    · rintro ⟨y, rfl⟩; exact ⟨n • e.symm y, ⟨e.symm y, rfl⟩, by simp⟩
  rw [← this]
  exact (AddSubgroup.index_map_equiv _ e).symm

lemma card_ker_nsmul_congr {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H)
    (n : ℕ) :
    Nat.card (nsmulAddMonoidHom n : G →+ G).ker = Nat.card (nsmulAddMonoidHom n : H →+ H).ker := by
  refine Nat.card_congr
    { toFun := fun x => ⟨e x.1, ?_⟩
      invFun := fun y => ⟨e.symm y.1, ?_⟩
      left_inv := fun x => by simp
      right_inv := fun y => by simp }
  · have := x.2; simp only [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] at this ⊢
    rw [← map_nsmul, this, map_zero]
  · have := y.2; simp only [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] at this ⊢
    rw [← map_nsmul, this, map_zero]

/-- On a free group `ℤ^(k)`, multiplication by `n ≠ 0` is injective. -/
lemma card_ker_nsmul_free (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    Nat.card (nsmulAddMonoidHom n : (Fin k →₀ ℤ) →+ (Fin k →₀ ℤ)).ker = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => Subtype.ext ?_⟩, inferInstance⟩
  have ha := a.2; have hb := b.2
  simp only [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] at ha hb
  have h0 : ∀ x : Fin k →₀ ℤ, n • x = 0 → x = 0 := fun x hx => by
    ext i
    have := congrArg (· i) hx
    simp only [Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply, nsmul_eq_mul] at this
    simpa [hn] using this
  rw [h0 _ ha, h0 _ hb]

/-- For a finitely generated abelian group, `G[n]` is finite and nonempty: `0 < |G[n]|`. -/
lemma card_ker_nsmul_pos (G : Type*) [AddCommGroup G] [AddGroup.FG G] {n : ℕ} (hn : n ≠ 0) :
    0 < Nat.card (nsmulAddMonoidHom n : G →+ G).ker := by
  obtain ⟨k, ι, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  set T := DirectSum ι fun i => ZMod (p i ^ e i)
  have : Finite T := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  rw [card_ker_nsmul_congr f, card_ker_nsmul_prod, card_ker_nsmul_free k hn, one_mul]
  exact Nat.card_pos

/-- **`|G/nG| = n^rank(G) · |G[n]|`** for a finitely generated abelian group `G` and `n ≠ 0`. -/
theorem index_nsmul_eq (G : Type*) [AddCommGroup G] [AddGroup.FG G] {n : ℕ} (hn : n ≠ 0) :
    (nsmulAddMonoidHom n : G →+ G).range.index =
      n ^ finrank ℤ G * Nat.card (nsmulAddMonoidHom n : G →+ G).ker := by
  obtain ⟨k, ι, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  set T := DirectSum ι fun i => ZMod (p i ^ e i)
  have : Finite T := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  have hrank : finrank ℤ G = k := by
    rw [f.toIntLinearEquiv.finrank_eq, finrank_prod_finite, finrank_finsupp_self,
      Fintype.card_fin]
  rw [index_nsmul_congr f, card_ker_nsmul_congr f, range_nsmul_prod, AddSubgroup.index_prod,
    card_ker_nsmul_prod, AddSubgroup.index_range_nsmul, index_nsmul_eq_card_ker_of_finite T, hrank,
    Module.finrank_finsupp_self, Fintype.card_fin]
  rw [card_ker_nsmul_free k hn, one_mul]

/-- An `n`-descent bound `[G : nG] ≤ n^r · |G[n]|` with `n ≥ 2` gives `rank G ≤ r`. -/
theorem finrank_le_of_index_nsmul_le (G : Type*) [AddCommGroup G] [AddGroup.FG G] {n r : ℕ}
    (hn : 2 ≤ n) (h : (nsmulAddMonoidHom n : G →+ G).range.index ≤
      n ^ r * Nat.card (nsmulAddMonoidHom n : G →+ G).ker) :
    finrank ℤ G ≤ r := by
  rw [index_nsmul_eq G (by omega)] at h
  have hk := card_ker_nsmul_pos G (n := n) (by omega)
  have := Nat.le_of_mul_le_mul_right h hk
  exact (Nat.pow_le_pow_iff_right hn).1 this

/-- Converse of `finrank_le_of_index_nsmul_le`: if `rank G ≤ r` then the `n`-descent bound holds
for every `n ≠ 0`. So the hypothesis `hsel` of `bsdRank_of_selmer_bound` is *equivalent* to
`mwRank W ≤ r`. Its point is the form: it is exactly the shape in which a `p`-Selmer bound
(Kolyvagin, Kim, or AKC for `r ≥ 2`) arrives. -/
theorem index_nsmul_le_of_finrank_le (G : Type*) [AddCommGroup G] [AddGroup.FG G] {n r : ℕ}
    (hn : n ≠ 0) (h : finrank ℤ G ≤ r) :
    (nsmulAddMonoidHom n : G →+ G).range.index ≤
      n ^ r * Nat.card (nsmulAddMonoidHom n : G →+ G).ker := by
  rw [index_nsmul_eq G hn]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hn) h)

/-- **Conditional rank part of BSD in analytic rank `r`.**

If the L-series of `W` has an entire continuation vanishing to order exactly `r` at `s = 1`,
`W(ℚ)` contains `r` independent points, and some `n`-descent gives `[W(ℚ) : nW(ℚ)] ≤ n^r·|W(ℚ)[n]|`,
then `BSDRank W` holds. The last hypothesis is what a Selmer bound supplies (see the module
docstring); it is the only input that is open for `r ≥ 2`. By `index_nsmul_le_of_finrank_le`
it is equivalent to `mwRank W ≤ r`, so the theorem does not hide anything: what remains open is
the Selmer bound itself. -/
theorem bsdRank_of_selmer_bound (W : WeierstrassCurve ℚ) [W.IsElliptic] (r : ℕ)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    (hord : analyticOrderAt f 1 = (r : ℕ∞))
    (hpts : ∃ P : Fin r → W.toAffine.Point, LinearIndependent ℤ P)
    (hsel : ∃ n : ℕ, 2 ≤ n ∧
      (nsmulAddMonoidHom n : W.toAffine.Point →+ W.toAffine.Point).range.index ≤
        n ^ r * Nat.card (nsmulAddMonoidHom n : W.toAffine.Point →+ W.toAffine.Point).ker) :
    BSDRank W := by
  have hfg : AddGroup.FG W.toAffine.Point := mordellWeil_rat W
  have : Module.Finite ℤ W.toAffine.Point := moduleFinite_point W
  have hle : mwRank W ≤ r := by
    obtain ⟨n, hn, h⟩ := hsel
    exact finrank_le_of_index_nsmul_le _ hn h
  have hge : r ≤ mwRank W := by
    obtain ⟨P, hP⟩ := hpts
    simpa [mwRank] using hP.fintype_card_le_finrank
  refine ⟨f, hf, hL, ?_⟩
  rw [hord, le_antisymm hle hge]

end BSDTrackA

