import Mathlib
import BSDTrackA.SplittingPencil
import BSDTrackA.HeightLinAlg
import BsdExp.Conjectures

/-!
# X-17: Schneider's conjecture = Leopoldt_G + one bit

Campaign X-17 (experimental zone; review `bsd-research/review/X-17-leopoldtG.md`, log `X220`–).

**Setting (A-36, proposition A).** `E/ℚ`, `p` good ordinary, `P_1, …, P_r` a basis of
`E(ℚ) ⊗ ℚ`, `G` the extension of `E` by `G_m^r` with classes `P_j`, `P̃_i ∈ G(ℚ)` Néron-integral
lifts. In a `ℚ`-rational splitting `Lie G = Lie E ⊕ K^r` the logarithm of `P̃_i` is the vector
`v_i = (ℓ_i, X_i)` (`ℓ_i = log_E P_i`), the unit-root splitting is `σ₀ + c`, and the cyclotomic
`p`-adic height matrix is `h = X - ℓ cᵀ`. Here `K` stands for `ℚ_p` and all data are abstract.

**What is proved (pure linear algebra, no hypotheses).**
* `det_ne_zero_iff`: `det (X - ℓ cᵀ) ≠ 0 ↔ LeopoldtG ℓ X ∧ UnitRootTransverse ℓ X c`.
  The height is the projection of `log_G` along the unit-root line `K·(1, c)`, so it is
  nondegenerate iff the `v_i` are independent and their span misses that line.
* `bad_slope_subsingleton`: if `X` is symmetric, at most one slope `κ` puts `(1, κ ℓ)` in the span.
  So for `c = κ ℓ` (the ordinary case, `κ` the unit-root value of Katz's `p`-adic `E₂`), given
  Leopoldt_G the bit excludes one value `κ*` of `κ` (`det_ne_zero_of_ne_badSlope`).
* `leopoldtG_of_unique`: for `r = 1` Leopoldt_G holds as soon as `ℓ_1 ≠ 0`; the bit is all of
  rank-one Schneider.
* `not_leopoldtG_of_weightOne`: if `X = x ℓᵀ + ℓ xᵀ + κ ℓ ℓᵀ` (the part of the height that comes
  from the weight `-1` periods alone, X-15 lemma R2) and `r ≥ 3`, Leopoldt_G fails: the
  weight `-2` (biextension) periods are needed (procedure 8, the dimension test).
* `leopoldtG_of_det_ne_zero`: `det X ≠ 0` (for one rational splitting) implies Leopoldt_G.

**Conditional (experimental) statements.**
* `schneider_det_of_leopoldtG`: Leopoldt_G `[AS-32]` and the bit `[AS-33]` give `det h ≠ 0`.
* `schneider_det_of_leopoldtG_of_transcendental`: Leopoldt_G `[AS-32]` and "`κ` transcendental
  over the field `K` of the entries of `ℓ, X`" give `det h ≠ 0` for every `r` (X-06 stated only
  `corank X ≤ 1` from the transcendence of `κ`; `BSDTrackA.SplittingPencil`).

These are statements about matrices, not about a curve; the identification of `h` with the
`p`-adic height is A-36 proposition A (on paper).
-/

open Matrix

namespace BsdExp.LeopoldtG

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! The assumption-free lemmas of X-17 live in the main line since L-13
(`BSDTrackA.HeightLinAlg`); here they are restated with the names `Conj.LeopoldtG` `[AS-32]` and
`Conj.UnitRootTransverse` `[AS-33]` (definitionally the same statements). -/

/-- **Schneider = Leopoldt_G + one bit** (no hypotheses; `BSDTrackA.HeightLinAlg.det_ne_zero_iff`). -/
theorem det_ne_zero_iff (ℓ c : ι → K) (X : Matrix ι ι K) :
    (X - vecMulVec ℓ c).det ≠ 0 ↔ Conj.LeopoldtG ℓ X ∧ Conj.UnitRootTransverse ℓ X c :=
  BSDTrackA.HeightLinAlg.det_ne_zero_iff ℓ c X

omit [DecidableEq ι] in
/-- Membership in the span of the `(ℓ_i, X_i)`, in coordinates. -/
theorem mem_span_iff (ℓ : ι → K) (X : Matrix ι ι K) (p : K × (ι → K)) :
    p ∈ Submodule.span K (Set.range fun i => (ℓ i, X i)) ↔
      ∃ b : ι → K, ∑ i, b i * ℓ i = p.1 ∧ ∀ j, ∑ i, b i * X i j = p.2 j :=
  BSDTrackA.HeightLinAlg.mem_span_iff ℓ X p

omit [DecidableEq ι] in
/-- **At most one bad slope.** If `X` is symmetric, at most one `κ` puts `(1, κ ℓ)` in the span of
the `(ℓ_i, X_i)`. (If `b, b'` realise `κ₁, κ₂`, then `b'ᵀ X b` equals `κ₁` one way and `κ₂` the
other.) -/
theorem bad_slope_subsingleton (ℓ : ι → K) (X : Matrix ι ι K) (hX : Xᵀ = X) :
    Set.Subsingleton {κ : K | ((1 : K), κ • ℓ) ∈
      Submodule.span K (Set.range fun i => (ℓ i, X i))} :=
  BSDTrackA.HeightLinAlg.bad_slope_subsingleton ℓ X hX

omit [Fintype ι] [DecidableEq ι] in
theorem vecMulVec_smul_right (ℓ : ι → K) (κ : K) :
    vecMulVec ℓ (κ • ℓ) = κ • vecMulVec ℓ ℓ :=
  BSDTrackA.HeightLinAlg.vecMulVec_smul_right ℓ κ

/-- **Given Leopoldt_G, the bit excludes one slope.** For symmetric `X` with Leopoldt_G, two
different slopes cannot both make `X - κ ℓℓᵀ` degenerate. -/
theorem det_ne_zero_of_ne_badSlope (ℓ : ι → K) (X : Matrix ι ι K) (hX : Xᵀ = X)
    (hG : Conj.LeopoldtG ℓ X) {κ₁ κ₂ : K} (hne : κ₁ ≠ κ₂) :
    (X - κ₁ • vecMulVec ℓ ℓ).det ≠ 0 ∨ (X - κ₂ • vecMulVec ℓ ℓ).det ≠ 0 := by
  by_contra hcon
  simp only [not_or, ne_eq, not_not] at hcon
  obtain ⟨h₁, h₂⟩ := hcon
  have m₁ : ((1 : K), κ₁ • ℓ) ∈ Submodule.span K (Set.range fun i => (ℓ i, X i)) := by
    by_contra hm
    have := (det_ne_zero_iff ℓ (κ₁ • ℓ) X).2 ⟨hG, hm⟩
    rw [vecMulVec_smul_right] at this
    exact this h₁
  have m₂ : ((1 : K), κ₂ • ℓ) ∈ Submodule.span K (Set.range fun i => (ℓ i, X i)) := by
    by_contra hm
    have := (det_ne_zero_iff ℓ (κ₂ • ℓ) X).2 ⟨hG, hm⟩
    rw [vecMulVec_smul_right] at this
    exact this h₂
  exact hne (bad_slope_subsingleton ℓ X hX m₁ m₂)

omit [Fintype ι] [DecidableEq ι] in
/-- **Rank one.** For `r = 1`, Leopoldt_G holds as soon as `ℓ_1 = log_E P_1 ≠ 0` (true for a
non-torsion point). So rank-one Schneider is exactly the unit-root bit. -/
theorem leopoldtG_of_unique [Unique ι] (ℓ : ι → K) (X : Matrix ι ι K) (hℓ : ℓ default ≠ 0) :
    Conj.LeopoldtG ℓ X := by
  unfold Conj.LeopoldtG
  refine linearIndependent_unique_iff.2 ?_
  intro h
  exact hℓ (congrArg Prod.fst h)

/-- `det X ≠ 0` for one rational splitting implies Leopoldt_G. -/
theorem leopoldtG_of_det_ne_zero (ℓ : ι → K) (X : Matrix ι ι K)
    (h : X.det ≠ 0) : Conj.LeopoldtG ℓ X := by
  have hrows : LinearIndependent K (fun i => X i) :=
    (Matrix.linearIndependent_row_iff_isUnit (A := X) :
      LinearIndependent K (fun i => X i) ↔ IsUnit X).2
      ((Matrix.isUnit_iff_isUnit_det X).2 (isUnit_iff_ne_zero.mpr h))
  have hcomp : (LinearMap.snd K K (ι → K)) ∘ (fun i => (ℓ i, X i)) = fun i => X i := by
    funext i
    simp
  unfold Conj.LeopoldtG
  exact LinearIndependent.of_comp (LinearMap.snd K K (ι → K)) (hcomp ▸ hrows)

omit [DecidableEq ι] in
/-- **The dimension test (weight `-1` only).** If the rational-splitting matrix is built from the
weight `-1` periods alone, `X = x ℓᵀ + ℓ xᵀ + κ ℓℓᵀ`, then every `(ℓ_i, X_i)` lies in the span of
`(1, x + κ ℓ)` and `(0, ℓ)`, so Leopoldt_G fails for `r ≥ 3`
(`BSDTrackA.HeightLinAlg.not_linearIndependent_weightOne`). -/
theorem not_leopoldtG_of_weightOne (ℓ x : ι → K) (κ : K) (h3 : 3 ≤ Fintype.card ι) :
    ¬ Conj.LeopoldtG ℓ (vecMulVec x ℓ + vecMulVec ℓ x + κ • vecMulVec ℓ ℓ) :=
  BSDTrackA.HeightLinAlg.not_linearIndependent_weightOne ℓ x κ h3

/-- **Leopoldt_G = Schneider for a generic splitting.** For symmetric `X` over an infinite field,
Leopoldt_G holds iff `X - t ℓℓᵀ` is nondegenerate for some slope `t` (and then for all but at most
one `t`, by `det_ne_zero_of_ne_badSlope`). So `[AS-13]` says: the height is nondegenerate for a
generic splitting of `H¹_dR`, and the unit-root splitting is not the exceptional one. -/
theorem leopoldtG_iff_exists_slope (ℓ : ι → K) (X : Matrix ι ι K) (hX : Xᵀ = X) :
    Conj.LeopoldtG ℓ X ↔ ∃ t : K, (X - t • vecMulVec ℓ ℓ).det ≠ 0 := by
  constructor
  · intro hG
    rcases det_ne_zero_of_ne_badSlope ℓ X hX hG (zero_ne_one (α := K)) with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  · rintro ⟨t, ht⟩
    rw [← vecMulVec_smul_right] at ht
    exact ((det_ne_zero_iff ℓ (t • ℓ) X).1 ht).1

/-! ### Conditional statements (experimental) -/

/-- **Leopoldt_G `[AS-32]` and the unit-root bit `[AS-33]` give Schneider** (the nondegeneracy of
`h = X - ℓ cᵀ`). The converse holds too (`det_ne_zero_iff`). -/
theorem schneider_det_of_leopoldtG (ℓ c : ι → K) (X : Matrix ι ι K)
    (hG : Conj.LeopoldtG ℓ X) (hbit : Conj.UnitRootTransverse ℓ X c) :
    (X - vecMulVec ℓ c).det ≠ 0 :=
  (det_ne_zero_iff ℓ c X).2 ⟨hG, hbit⟩

/-- **Leopoldt_G `[AS-32]` and a transcendental slope give Schneider, for every `r`.** If the
entries of `ℓ, X` lie in an infinite field `K` (for instance the field they generate over `ℚ`), `X`
is symmetric and the unit-root slope `e ∈ L` is transcendental over `K`, then
`X - e ℓℓᵀ` is nondegenerate. -/
theorem schneider_det_of_leopoldtG_of_transcendental [Infinite K] {L : Type*} [CommRing L]
    [Algebra K L] (ℓ : ι → K) (X : Matrix ι ι K) (hX : Xᵀ = X) (hG : Conj.LeopoldtG ℓ X)
    {e : L} (he : Transcendental K e) :
    (X.map (algebraMap K L) + e • (-vecMulVec ℓ ℓ).map (algebraMap K L)).det ≠ 0 := by
  rw [BSDTrackA.SplittingPencil.det_ne_zero_at_transcendental_iff X _ he]
  have hform : ∀ t : K, X + t • -vecMulVec ℓ ℓ = X - t • vecMulVec ℓ ℓ := by
    intro t
    rw [smul_neg, ← sub_eq_add_neg]
  rcases det_ne_zero_of_ne_badSlope ℓ X hX hG (zero_ne_one (α := K)) with h | h
  · exact ⟨0, by rw [hform]; exact h⟩
  · exact ⟨1, by rw [hform]; exact h⟩

end BsdExp.LeopoldtG
