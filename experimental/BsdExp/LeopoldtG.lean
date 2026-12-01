import Mathlib
import BSDTrackA.SplittingPencil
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

/-- The projection of `Lie G = K × K^r` along the unit-root line `K · (1, c)`:
`(a, w) ↦ w - a • c`. -/
def unitRootProj (c : ι → K) : (K × (ι → K)) →ₗ[K] (ι → K) :=
  LinearMap.snd K K (ι → K) - (LinearMap.fst K K (ι → K)).smulRight c

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem unitRootProj_apply (c : ι → K) (a : K) (w : ι → K) :
    unitRootProj c (a, w) = w - a • c := by
  simp [unitRootProj]

omit [Fintype ι] [DecidableEq ι] in
/-- Row `i` of the height matrix `X - ℓ cᵀ` is the projection of `(ℓ_i, X_i)`. -/
theorem row_eq (ℓ c : ι → K) (X : Matrix ι ι K) :
    (fun i => (X - vecMulVec ℓ c) i) = unitRootProj c ∘ (fun i => (ℓ i, X i)) := by
  funext i j
  simp [vecMulVec_apply]

/-- **Schneider = Leopoldt_G + one bit** (no hypotheses). -/
theorem det_ne_zero_iff (ℓ c : ι → K) (X : Matrix ι ι K) :
    (X - vecMulVec ℓ c).det ≠ 0 ↔ Conj.LeopoldtG ℓ X ∧ Conj.UnitRootTransverse ℓ X c := by
  have hrows : (X - vecMulVec ℓ c).det ≠ 0 ↔
      LinearIndependent K (fun i => (X - vecMulVec ℓ c) i) := by
    have h := (Matrix.linearIndependent_row_iff_isUnit (A := X - vecMulVec ℓ c) :
      LinearIndependent K (fun i => (X - vecMulVec ℓ c) i) ↔ IsUnit (X - vecMulVec ℓ c))
    rw [h, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [hrows, row_eq]
  set v : ι → K × (ι → K) := fun i => (ℓ i, X i) with hv_def
  constructor
  · intro hli
    have hv : LinearIndependent K v := LinearIndependent.of_comp _ hli
    refine ⟨hv, ?_⟩
    intro hmem
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hmem
    have hsum : ∑ i, a i • (unitRootProj c ∘ v) i = 0 := by
      have : unitRootProj c (∑ i, a i • v i) = 0 := by
        rw [ha, unitRootProj_apply, one_smul, sub_self]
      simpa [map_sum, map_smul] using this
    have hzero := Fintype.linearIndependent_iff.1 hli a hsum
    have h0 : ((1 : K), c) = 0 := by
      rw [← ha]
      simp [hzero]
    exact one_ne_zero (congrArg Prod.fst h0)
  · rintro ⟨hv, hc⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg
    set x : K × (ι → K) := ∑ i, g i • v i with hx_def
    have hx : unitRootProj c x = 0 := by
      simpa [hx_def, map_sum, map_smul] using hg
    have hxmem : x ∈ Submodule.span K (Set.range v) :=
      Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    have hx2 : x.2 = x.1 • c := by
      have h : unitRootProj c (x.1, x.2) = 0 := hx
      rw [unitRootProj_apply] at h
      exact sub_eq_zero.mp h
    by_cases h1 : x.1 = 0
    · have hx0 : x = 0 := by
        refine Prod.ext h1 ?_
        rw [hx2, h1, zero_smul]
        rfl
      rw [hx_def] at hx0
      exact Fintype.linearIndependent_iff.1 hv g hx0
    · exfalso
      apply hc
      have : ((1 : K), c) = x.1⁻¹ • x := by
        refine Prod.ext ?_ ?_
        · simp [inv_mul_cancel₀ h1]
        · funext j
          simp [hx2, inv_mul_cancel_left₀ h1]
      rw [this]
      exact Submodule.smul_mem _ _ hxmem

omit [DecidableEq ι] in
/-- Membership in the span of the `(ℓ_i, X_i)`, in coordinates. -/
theorem mem_span_iff (ℓ : ι → K) (X : Matrix ι ι K) (p : K × (ι → K)) :
    p ∈ Submodule.span K (Set.range fun i => (ℓ i, X i)) ↔
      ∃ b : ι → K, ∑ i, b i * ℓ i = p.1 ∧ ∀ j, ∑ i, b i * X i j = p.2 j := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨b, hb⟩
    subst hb
    refine ⟨b, ?_, fun j => ?_⟩
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Finset.sum_apply]
  · rintro ⟨b, h1, h2⟩
    refine ⟨b, Prod.ext ?_ ?_⟩
    · rw [Prod.fst_sum]
      simpa using h1
    · funext j
      rw [Prod.snd_sum, Finset.sum_apply]
      simpa using h2 j

omit [DecidableEq ι] in
/-- **At most one bad slope.** If `X` is symmetric, at most one `κ` puts `(1, κ ℓ)` in the span of
the `(ℓ_i, X_i)`. (If `b, b'` realise `κ₁, κ₂`, then `b'ᵀ X b` equals `κ₁` one way and `κ₂` the
other.) -/
theorem bad_slope_subsingleton (ℓ : ι → K) (X : Matrix ι ι K) (hX : Xᵀ = X) :
    Set.Subsingleton {κ : K | ((1 : K), κ • ℓ) ∈
      Submodule.span K (Set.range fun i => (ℓ i, X i))} := by
  intro κ₁ h₁ κ₂ h₂
  obtain ⟨b, hb1, hb2⟩ := (mem_span_iff ℓ X _).1 h₁
  obtain ⟨b', hb'1, hb'2⟩ := (mem_span_iff ℓ X _).1 h₂
  have e1 : ∑ i, b i * ℓ i = 1 := hb1
  have e2 : ∀ j, ∑ i, b i * X i j = κ₁ * ℓ j := hb2
  have e1' : ∑ i, b' i * ℓ i = 1 := hb'1
  have e2' : ∀ j, ∑ i, b' i * X i j = κ₂ * ℓ j := hb'2
  have hsym : ∀ i j, X i j = X j i := fun i j => by
    have := congrFun (congrFun hX j) i
    simpa [Matrix.transpose_apply] using this
  -- `∑_j b_j (∑_i b'_i X_ij) = ∑_i b'_i (∑_j b_j X_ji)`
  have key : ∑ j, b j * (∑ i, b' i * X i j) = ∑ i, b' i * (∑ j, b j * X j i) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [hsym i j]
    ring
  have lhs : ∑ j, b j * (∑ i, b' i * X i j) = κ₂ := by
    simp_rw [e2']
    calc ∑ j, b j * (κ₂ * ℓ j) = κ₂ * ∑ j, b j * ℓ j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
      _ = κ₂ := by rw [e1, mul_one]
  have rhs : ∑ i, b' i * (∑ j, b j * X j i) = κ₁ := by
    simp_rw [e2]
    calc ∑ i, b' i * (κ₁ * ℓ i) = κ₁ * ∑ i, b' i * ℓ i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = κ₁ := by rw [e1', mul_one]
  rw [lhs, rhs] at key
  exact key.symm

omit [Fintype ι] [DecidableEq ι] in
theorem vecMulVec_smul_right (ℓ : ι → K) (κ : K) :
    vecMulVec ℓ (κ • ℓ) = κ • vecMulVec ℓ ℓ := by
  ext i j
  simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  ring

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
`(1, x + κ ℓ)` and `(0, ℓ)`, so Leopoldt_G fails for `r ≥ 3`. -/
theorem not_leopoldtG_of_weightOne (ℓ x : ι → K) (κ : K) (h3 : 3 ≤ Fintype.card ι) :
    ¬ Conj.LeopoldtG ℓ (vecMulVec x ℓ + vecMulVec ℓ x + κ • vecMulVec ℓ ℓ) := by
  intro hG
  unfold Conj.LeopoldtG at hG
  set X := vecMulVec x ℓ + vecMulVec ℓ x + κ • vecMulVec ℓ ℓ with hX
  let w : Fin 2 → K × (ι → K) := ![((1 : K), x + κ • ℓ), ((0 : K), ℓ)]
  have hsub : Submodule.span K (Set.range fun i => (ℓ i, X i)) ≤
      Submodule.span K (Set.range w) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have : (ℓ i, X i) = ℓ i • w 0 + x i • w 1 := by
      ext j
      · simp [w]
      · simp [w, X, vecMulVec_apply]
        ring
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have h1 := finrank_span_eq_card hG
  have h2 := Submodule.finrank_mono hsub
  have h3' : Module.finrank K (Submodule.span K (Set.range w)) ≤ 2 := by
    have := finrank_range_le_card (R := K) w
    simpa [Set.finrank] using this
  omega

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
