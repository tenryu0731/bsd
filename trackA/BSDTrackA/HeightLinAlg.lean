import Mathlib

/-!
# Linear algebra of the `p`-adic height matrix (L-13, absorbing L-12)

Assumption-free lemmas collected from the campaigns X-15, X-17, A-36, A-38 and H-26. Everything
here is **abstract linear algebra over a field**; nothing is a statement about a curve, a `p`-adic
height or an `L`-function. The dictionary below says which matrix stands for which object; the
identification is on paper in the review files named.

**Dictionary.** `K` stands for `ℚ_p` (or a field of definition), `ι` indexes a basis
`P_1, …, P_r` of `E(ℚ) ⊗ ℚ`, `ℓ_i = log_E P_i`, and `X` is the matrix of the `G_m`-coordinates of
`log_G P̃_i` in a `ℚ`-rational splitting of `Lie G` (`G` the extension of `E` by `G_m^r` with
classes `P_j`). The cyclotomic height is `h = X - ℓ cᵀ` with `c` the unit-root correction
(A-36 proposition A, `bsd-research/review/A-36-linear-subgroup.md` §1).

1. **Schneider = independence + transversality** (X-17; moved here from the experimental zone,
   where `BsdExp.Conj.LeopoldtG` `[AS-32]` and `BsdExp.Conj.UnitRootTransverse` `[AS-33]` are the
   two conditions): `det_ne_zero_iff`, `bad_slope_subsingleton`, `not_linearIndependent_weightOne`.
2. **A-36 proposition A, abstract form**: with `n = dim span{(ℓ_i, X_i)}`,
   `rank [ℓ | h] = n` (`finrank_span_shear`) and `n - 1 ≤ rank h ≤ n` (`rank_sub_le`,
   `le_rank_sub_add_one`).
3. **A-38, the linear algebra of `r = 2`**: if `ℓ ≠ 0`, `X` is symmetric and `n ≤ 1`, then
   `X = b ℓℓᵀ` (`eq_smul_vecMulVec_of_finrank_le_one`); for `c = αℓ`,
   `h = 0 ↔ n ≤ 1 ∧ h(P_{i₀}, P_{i₀}) = 0` (`sub_smul_eq_zero_iff`).
4. **X-15, the two lemmas**: if the entries of a symmetric `S` are algebraically independent over
   `K` and `Q` is a symmetric matrix over `K`, then `det (S + Q) ≠ 0`
   (`det_add_ne_zero_of_algebraicIndependent`); the weight `-1` part
   `x yᵀ + y xᵀ - κ y yᵀ` has rank `≤ 2`, so its determinant is `0` for `r ≥ 3`
   (`det_sym_sub_eq_zero`, lemma R2).
5. **H-26, general form** (the germ `V = X_∞ ⊗ ℚ_p` at `T = 0`, `N = γ - 1`, Howard's form `Q`,
   `U = E(ℚ) ⊗ ℚ_p ⊆ ker N`): for a `Q`-skew `N`, `ker N ∩ im N` lies in the radical of
   `Q|ker N` (`ker_inf_range_radical`); if `Q|U` is nondegenerate, `U ∩ (ker N ∩ im N) = 0` and
   `dim U + dim (ker N ∩ im N) ≤ dim ker N` (`disjoint_ker_inf_range`, `finrank_add_le_finrank_ker`;
   the lemma `j ≤ t`). For a reflexive `Q` on a finite-dimensional space and `U ≤ W`:
   `Q|(W ∩ U^⊥)` nondegenerate `↔` `Q|U` nondegenerate `∧` `Q|W` nondegenerate
   (`nondegOn_inf_orthogonal_iff`). With `W = ker N` this reads
   **`Sch^Ш ↔ [AS-13] ∧ Sch^Sel`** (`schSha_iff`). The form "`Sch^Sel ↔ [AS-13] ∧ Sch^Ш`"
   used in the walls map (S-30) holds only under `[AS-13]` (`schSel_iff_schSha`): `Sch^Sel` does
   not imply `[AS-13]` in general (`hyp_nondegOn_top`, `hyp_not_nondegOn_line`: a hyperbolic plane
   with an isotropic line, the germ with `N = 0`, rank `1`, `Ш` of corank `1`).
-/

open Matrix Module

namespace BSDTrackA.HeightLinAlg

/-! ## 1. Schneider = independence + transversality (X-17) -/

section Split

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

/-- **Schneider = independence + one bit** (no hypotheses): `det (X - ℓ cᵀ) ≠ 0` iff the vectors
`(ℓ_i, X_i)` are independent (Leopoldt_G, `[AS-32]`) and `(1, c)` is not in their span (the
unit-root bit, `[AS-33]`). -/
theorem det_ne_zero_iff (ℓ c : ι → K) (X : Matrix ι ι K) :
    (X - vecMulVec ℓ c).det ≠ 0 ↔ LinearIndependent K (fun i => (ℓ i, X i)) ∧
      ((1 : K), c) ∉ Submodule.span K (Set.range fun i => (ℓ i, X i)) := by
  have hrows : (X - vecMulVec ℓ c).det ≠ 0 ↔
      LinearIndependent K (fun i => (X - vecMulVec ℓ c) i) := by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
    exact (Matrix.linearIndependent_row_iff_isUnit (A := X - vecMulVec ℓ c)).symm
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
the `(ℓ_i, X_i)`. -/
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

omit [DecidableEq ι] in
/-- **The dimension test (weight `-1` only).** If `X = x ℓᵀ + ℓ xᵀ + κ ℓℓᵀ`, every `(ℓ_i, X_i)`
lies in the span of `(1, x + κ ℓ)` and `(0, ℓ)`, so the `(ℓ_i, X_i)` are dependent for `r ≥ 3`. -/
theorem not_linearIndependent_weightOne (ℓ x : ι → K) (κ : K) (h3 : 3 ≤ Fintype.card ι) :
    ¬ LinearIndependent K
      (fun i => (ℓ i, (vecMulVec x ℓ + vecMulVec ℓ x + κ • vecMulVec ℓ ℓ) i)) := by
  intro hG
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
    show (ℓ i, X i) ∈ (Submodule.span K (Set.range w) : Set (K × (ι → K)))
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have h1 := finrank_span_eq_card hG
  have h2 := Submodule.finrank_mono hsub
  have h3' : Module.finrank K (Submodule.span K (Set.range w)) ≤ 2 := by
    have := finrank_range_le_card (R := K) w
    simpa [Set.finrank] using this
  omega

end Split

/-! ## 2. A-36 proposition A, abstract form -/

section PropA

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The shear `(a, w) ↦ (a, w - a • c)` of `K × K^r` (change of splitting). -/
def shear (c : ι → K) : (K × (ι → K)) ≃ₗ[K] (K × (ι → K)) where
  toFun x := (x.1, x.2 - x.1 • c)
  invFun x := (x.1, x.2 + x.1 • c)
  map_add' x y := by
    refine Prod.ext rfl ?_
    simp only [Prod.snd_add, Prod.fst_add, add_smul]
    abel
  map_smul' a x := by
    refine Prod.ext rfl ?_
    simp only [Prod.smul_snd, Prod.smul_fst, RingHom.id_apply, smul_sub, smul_eq_mul, mul_smul]
  left_inv x := by simp
  right_inv x := by simp

omit [DecidableEq ι] in
@[simp] theorem shear_apply (c : ι → K) (x : K × (ι → K)) :
    shear c x = (x.1, x.2 - x.1 • c) := rfl

omit [DecidableEq ι] in
/-- **`rank [ℓ | h] = n`** (A-36 proposition A, first half): replacing `X` by `h = X - ℓ cᵀ` is a
column operation on `[ℓ | X]` and does not change the dimension of the row span. -/
theorem finrank_span_shear (ℓ c : ι → K) (X : Matrix ι ι K) :
    finrank K (Submodule.span K (Set.range fun i => (ℓ i, (X - vecMulVec ℓ c) i))) =
      finrank K (Submodule.span K (Set.range fun i => (ℓ i, X i))) := by
  have hcomp : (fun i => (ℓ i, (X - vecMulVec ℓ c) i)) =
      (shear c : (K × (ι → K)) →ₗ[K] (K × (ι → K))) ∘ (fun i => (ℓ i, X i)) := by
    funext i
    refine Prod.ext (by simp) ?_
    funext j
    simp [vecMulVec_apply]
  rw [hcomp, Set.range_comp, ← Submodule.map_span]
  exact LinearEquiv.finrank_map_eq (shear c) _

/-- **`rank h ≤ n`** (A-36 proposition A): the rows of `h` are the projections of the
`(ℓ_i, X_i)` along the unit-root line. -/
theorem rank_sub_le (ℓ c : ι → K) (X : Matrix ι ι K) :
    (X - vecMulVec ℓ c).rank ≤ finrank K (Submodule.span K (Set.range fun i => (ℓ i, X i))) := by
  rw [← Matrix.finrank_span_range_row]
  have hrow : (X - vecMulVec ℓ c).row = unitRootProj c ∘ (fun i => (ℓ i, X i)) :=
    row_eq ℓ c X
  rw [hrow, Set.range_comp, ← Submodule.map_span]
  exact Submodule.finrank_map_le _ _

/-- **`n ≤ rank h + 1`** (A-36 proposition A): the rows `(ℓ_i, h_i)` of `[ℓ | h]` lie in
`K·(1, 0) + (0 × rowspan h)`. With `finrank_span_shear`: `corank h ∈ {r - n, r - n + 1}`. -/
theorem le_rank_sub_add_one (ℓ c : ι → K) (X : Matrix ι ι K) :
    finrank K (Submodule.span K (Set.range fun i => (ℓ i, X i))) ≤
      (X - vecMulVec ℓ c).rank + 1 := by
  set h := X - vecMulVec ℓ c with hh
  rw [← finrank_span_shear ℓ c X, ← Matrix.finrank_span_range_row, ← hh]
  set R := Submodule.span K (Set.range h.row) with hR
  set A := (K ∙ ((1 : K), (0 : ι → K))) ⊔ R.map (LinearMap.inr K K (ι → K)) with hA
  have hle : Submodule.span K (Set.range fun i => (ℓ i, h i)) ≤ A := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hdec : (ℓ i, h i) = ℓ i • ((1 : K), (0 : ι → K)) + LinearMap.inr K K (ι → K) (h i) := by
      refine Prod.ext ?_ ?_ <;> simp
    show (ℓ i, h i) ∈ (A : Set (K × (ι → K)))
    rw [hdec]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _))) (Submodule.mem_sup_right ?_)
    exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, rfl⟩)
  have h1 := Submodule.finrank_mono hle
  have h2 : finrank K A ≤ finrank K ↥(K ∙ ((1 : K), (0 : ι → K))) +
      finrank K ↥(R.map (LinearMap.inr K K (ι → K))) :=
    Submodule.finrank_add_le_finrank_add_finrank _ _
  have h3 : finrank K (K ∙ ((1 : K), (0 : ι → K))) = 1 :=
    finrank_span_singleton (by simp)
  have h4 := Submodule.finrank_map_le (LinearMap.inr K K (ι → K)) R
  omega

end PropA

/-! ## 3. A-38: the linear algebra of `r = 2` -/

section RankOne

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- **`n ≤ 1` and `X` symmetric force `X = b ℓℓᵀ`** (A-38 §(b)): if some `ℓ_{i₀} ≠ 0`, the
`(ℓ_i, X_i)` span a line and `X` is symmetric, then `X = (X_{i₀i₀} / ℓ_{i₀}²) ℓℓᵀ`. -/
theorem eq_smul_vecMulVec_of_finrank_le_one (ℓ : ι → K) (X : Matrix ι ι K) (hX : Xᵀ = X)
    {i₀ : ι} (h0 : ℓ i₀ ≠ 0)
    (hn : finrank K (Submodule.span K (Set.range fun i => (ℓ i, X i))) ≤ 1) :
    X = (X i₀ i₀ / ℓ i₀ ^ 2) • vecMulVec ℓ ℓ := by
  set S := Submodule.span K (Set.range fun i => (ℓ i, X i)) with hS
  have hv0 : ((ℓ i₀, X i₀) : K × (ι → K)) ≠ 0 := fun h => h0 (congrArg Prod.fst h)
  have hle : K ∙ ((ℓ i₀, X i₀) : K × (ι → K)) ≤ S :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.subset_span ⟨i₀, rfl⟩)
  have heq : K ∙ ((ℓ i₀, X i₀) : K × (ι → K)) = S :=
    Submodule.eq_of_le_of_finrank_le hle (by rw [finrank_span_singleton hv0]; exact hn)
  have hmem : ∀ i, ∃ a : K, a • ((ℓ i₀, X i₀) : K × (ι → K)) = (ℓ i, X i) := fun i =>
    (Submodule.mem_span_singleton).1 (by rw [heq]; exact Submodule.subset_span ⟨i, rfl⟩)
  choose a ha using hmem
  have hℓ : ∀ i, ℓ i = a i * ℓ i₀ := fun i => by
    have := congrArg Prod.fst (ha i)
    simpa using this.symm
  have hXr : ∀ i j, X i j = a i * X i₀ j := fun i j => by
    have := congrFun (congrArg Prod.snd (ha i)) j
    simpa using this.symm
  have hsym : ∀ i j, X i j = X j i := fun i j => by
    have := congrFun (congrFun hX j) i
    simpa [Matrix.transpose_apply] using this
  have hai : ∀ i, a i = ℓ i / ℓ i₀ := fun i => by
    rw [hℓ i, mul_div_assoc, div_self h0, mul_one]
  ext i j
  rw [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, hXr i j, hsym i₀ j, hXr j i₀, hai i, hai j]
  ring

omit [DecidableEq ι] in
/-- **`h ≡ 0 ⇔ n ≤ 1 ∧ h(P_{i₀}, P_{i₀}) = 0`** (A-38 §(b), `c = αℓ`): for symmetric `X` and
`ℓ_{i₀} ≠ 0`, the height `X - α ℓℓᵀ` vanishes identically iff the `(ℓ_i, X_i)` span at most a line
and the height of the one point `P_{i₀}` is `0`. (`n ≥ 1` holds automatically since `ℓ ≠ 0`.) -/
theorem sub_smul_eq_zero_iff (ℓ : ι → K) (X : Matrix ι ι K) (hX : Xᵀ = X) {i₀ : ι}
    (h0 : ℓ i₀ ≠ 0) (α : K) :
    X - α • vecMulVec ℓ ℓ = 0 ↔
      finrank K (Submodule.span K (Set.range fun i => (ℓ i, X i))) ≤ 1 ∧
        (X - α • vecMulVec ℓ ℓ) i₀ i₀ = 0 := by
  constructor
  · intro hz
    have hXe : X = α • vecMulVec ℓ ℓ := sub_eq_zero.1 hz
    refine ⟨?_, by rw [hz]; rfl⟩
    set w : K × (ι → K) := ((1 : K), α • ℓ) with hw
    have hw0 : w ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
    have hle : Submodule.span K (Set.range fun i => (ℓ i, X i)) ≤ K ∙ w := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine Submodule.mem_span_singleton.2 ⟨ℓ i, ?_⟩
      refine Prod.ext (by simp [hw]) ?_
      funext j
      rw [hXe]
      simp only [hw, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
        vecMulVec_apply]
      ring
    calc finrank K (Submodule.span K (Set.range fun i => (ℓ i, X i)))
        ≤ finrank K (K ∙ w) := Submodule.finrank_mono hle
      _ = 1 := finrank_span_singleton hw0
  · rintro ⟨hn, hd⟩
    have hXe := eq_smul_vecMulVec_of_finrank_le_one ℓ X hX h0 hn
    have hb : X i₀ i₀ / ℓ i₀ ^ 2 = α := by
      have : X i₀ i₀ - α * (ℓ i₀ * ℓ i₀) = 0 := by
        simpa [Matrix.sub_apply, vecMulVec_apply] using hd
      field_simp
      linear_combination this
    rw [hXe, hb, sub_self]

end RankOne

/-! ## 4. X-15: the two lemmas -/

section X15

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Algebraically independent symmetric part ⇒ nondegenerate** (X-15 §2, the step
`AU_p ⇒ [AS-13]`). If the `r(r+1)/2` entries `s_{ij} = s_{ji}` of a symmetric matrix `S` over a
`K`-algebra `L` are algebraically independent over `K` and `Q` is a symmetric matrix over `K`, then
`det (S + Q) ≠ 0`. (The determinant is a polynomial in the `s_{ij}` over `K`, nonzero because its
value at `S = 1 - Q` is `1`.) -/
theorem det_add_ne_zero_of_algebraicIndependent {L : Type*} [CommRing L] [Algebra K L]
    (s : Sym2 ι → L) (hs : AlgebraicIndependent K s) (Q : Matrix ι ι K) (hQ : Qᵀ = Q) :
    (Matrix.of (fun i j => s s(i, j)) + Q.map (algebraMap K L)).det ≠ 0 := by
  have hsym : ∀ i j, Q i j = Q j i := fun i j => by
    have := congrFun (congrFun hQ j) i
    simpa [Matrix.transpose_apply] using this
  set M : Matrix ι ι (MvPolynomial (Sym2 ι) K) :=
    Matrix.of (fun i j => MvPolynomial.X s(i, j)) + Q.map MvPolynomial.C with hM
  have hev : MvPolynomial.aeval s M.det =
      (Matrix.of (fun i j => s s(i, j)) + Q.map (algebraMap K L)).det := by
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp [hM, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
  have hQ1 : ∀ i j, (1 - Q) i j = (1 - Q) j i := fun i j => by
    by_cases h : i = j
    · subst h; rfl
    · simp [Matrix.sub_apply, Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h), hsym i j]
  let e : Sym2 ι → K := Sym2.lift ⟨fun i j => (1 - Q) i j, hQ1⟩
  have he : MvPolynomial.eval e M.det = 1 := by
    rw [RingHom.map_det]
    have : (MvPolynomial.eval e).mapMatrix M = 1 := by
      ext i j
      simp [hM, e, Sym2.lift_mk]
    rw [this, det_one]
  have hM0 : M.det ≠ 0 := by
    intro h
    rw [h, map_zero] at he
    exact zero_ne_one he
  rw [← hev]
  intro h
  exact hM0 (hs.eq_zero_of_aeval_eq_zero _ h)

/-- **Lemma R2 (two layers)** (X-15 §3): the weight `-1` part of the height,
`sym(x yᵀ) - κ y yᵀ = x yᵀ + y xᵀ - κ y yᵀ`, has rank `≤ 2`, so its determinant vanishes for
`r ≥ 3`. Transcendence inputs that do not involve the weight `-2` (biextension) periods cannot give
Schneider for `r ≥ 3`. -/
theorem det_sym_sub_eq_zero (x y : ι → K) (κ : K) (h3 : 3 ≤ Fintype.card ι) :
    (vecMulVec x y + vecMulVec y x - κ • vecMulVec y y).det = 0 := by
  by_contra hdet
  set M := vecMulVec x y + vecMulVec y x - κ • vecMulVec y y with hM
  have hli : LinearIndependent K (fun i => M i) :=
    (Matrix.linearIndependent_row_iff_isUnit (A := M)).2
      ((Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.mpr hdet))
  let w : Fin 2 → (ι → K) := ![x - κ • y, y]
  have hsub : Submodule.span K (Set.range fun i => M i) ≤ Submodule.span K (Set.range w) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have : M i = y i • w 0 + x i • w 1 := by
      funext j
      simp [w, hM, vecMulVec_apply]
      ring
    show M i ∈ (Submodule.span K (Set.range w) : Set (ι → K))
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have h1 := finrank_span_eq_card hli
  have h2 := Submodule.finrank_mono hsub
  have h3' : Module.finrank K (Submodule.span K (Set.range w)) ≤ 2 := by
    have := finrank_range_le_card (R := K) w
    simpa [Set.finrank] using this
  omega

end X15

/-! ## 5. H-26, general form: the Selmer form, the point part and the `Ш` part -/

section Germ

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- `Q` restricted to the subspace `W` is nondegenerate (its radical `W ∩ W^⊥` is `0`). For a
reflexive `Q` this is `(Q.restrict W).Nondegenerate` (`nondegOn_iff_restrict`). -/
def NondegOn (Q : LinearMap.BilinForm K V) (W : Submodule K V) : Prop :=
  ∀ w ∈ W, (∀ w' ∈ W, Q w w' = 0) → w = 0

theorem nondegOn_iff_restrict {Q : LinearMap.BilinForm K V} (hQ : Q.IsRefl)
    (W : Submodule K V) : NondegOn Q W ↔ (Q.restrict W).Nondegenerate := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · refine (Submodule.coe_eq_zero).1 (h x x.2 fun w' hw' => ?_)
      have := hx ⟨w', hw'⟩
      first
        | exact this
        | simpa [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict₁₂_apply] using this
    · refine (Submodule.coe_eq_zero).1 (h y y.2 fun w' hw' => ?_)
      have := hy ⟨w', hw'⟩
      refine hQ _ _ ?_
      first
        | exact this
        | simpa [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict₁₂_apply] using this
  · intro h w hw hw'
    have := h.1 ⟨w, hw⟩ (fun y => by
      first
        | exact hw' y y.2
        | simpa [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict₁₂_apply] using hw' y y.2)
    exact congrArg Subtype.val this

/-- For a `Q`-skew endomorphism `N`, `ker N ∩ im N` lies in the radical of `Q|ker N`:
`Q(N v, k) = -Q(v, N k) = 0` for `k ∈ ker N`. (No nilpotency or nondegeneracy needed.) -/
theorem ker_inf_range_radical {Q : LinearMap.BilinForm K V} {N : Module.End K V}
    (hskew : ∀ x y, Q (N x) y = -Q x (N y)) {w : V}
    (hw : w ∈ LinearMap.ker N ⊓ LinearMap.range N) {k : V} (hk : k ∈ LinearMap.ker N) :
    Q w k = 0 ∧ Q k w = 0 := by
  obtain ⟨-, hr⟩ := Submodule.mem_inf.1 hw
  obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hr
  rw [LinearMap.mem_ker] at hk
  constructor
  · rw [hskew, hk, map_zero, neg_zero]
  · have := hskew k v
    rw [hk, map_zero, LinearMap.zero_apply] at this
    exact (neg_eq_zero.1 this.symm)

/-- **The radical avoids the points** (H-26): if `U ≤ ker N` and `Q|U` is nondegenerate
(`[AS-13]`), then `U ∩ (ker N ∩ im N) = 0`. -/
theorem disjoint_ker_inf_range {Q : LinearMap.BilinForm K V} {N : Module.End K V}
    (hskew : ∀ x y, Q (N x) y = -Q x (N y)) {U : Submodule K V} (hU : U ≤ LinearMap.ker N)
    (hnd : NondegOn Q U) : Disjoint U (LinearMap.ker N ⊓ LinearMap.range N) := by
  rw [Submodule.disjoint_def]
  intro x hxU hx
  exact hnd x hxU fun u hu => (ker_inf_range_radical hskew hx (hU hu)).1

/-- **The lemma `j ≤ t`** (H-26): `dim U + dim (ker N ∩ im N) ≤ dim ker N`. With
`U = E(ℚ) ⊗ ℚ_p` and `ker N ≅ V_p Sel`, the number `j = dim (ker N ∩ im N)` of Jordan blocks of
length `≥ 2` at `T = 0` is at most the corank `t` of `Ш[p^∞]`. -/
theorem finrank_add_le_finrank_ker [FiniteDimensional K V] {Q : LinearMap.BilinForm K V}
    {N : Module.End K V} (hskew : ∀ x y, Q (N x) y = -Q x (N y)) {U : Submodule K V}
    (hU : U ≤ LinearMap.ker N) (hnd : NondegOn Q U) :
    finrank K U + finrank K ↥(LinearMap.ker N ⊓ LinearMap.range N) ≤
      finrank K (LinearMap.ker N) := by
  have hdis := disjoint_ker_inf_range hskew hU hnd
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq U (LinearMap.ker N ⊓ LinearMap.range N)
  rw [disjoint_iff.1 hdis, finrank_bot] at h1
  have h2 : U ⊔ (LinearMap.ker N ⊓ LinearMap.range N) ≤ LinearMap.ker N :=
    sup_le hU inf_le_left
  have h3 := Submodule.finrank_mono h2
  omega

section Split

variable [FiniteDimensional K V] {Q : LinearMap.BilinForm K V}

/-- If `Q|U` is nondegenerate (`Q` reflexive), every vector is `u + z` with `u ∈ U`,
`z ∈ U^⊥`. -/
theorem exists_sub_mem_orthogonal (hQ : Q.IsRefl) {U : Submodule K V} (hU : NondegOn Q U)
    (w : V) : ∃ u ∈ U, w - u ∈ Q.orthogonal U := by
  have hc := LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hQ
    ((nondegOn_iff_restrict hQ U).1 hU)
  have hw : w ∈ U ⊔ Q.orthogonal U := by
    rw [hc.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.1 hw
  exact ⟨u, hu, by simpa using hz⟩

/-- **`Q|(W ∩ U^⊥)` nondegenerate ⇔ `Q|U` and `Q|W` nondegenerate** (for `U ≤ W`, `Q` reflexive,
finite dimension). -/
theorem nondegOn_inf_orthogonal_iff (hQ : Q.IsRefl) {U W : Submodule K V} (hUW : U ≤ W) :
    NondegOn Q (W ⊓ Q.orthogonal U) ↔ NondegOn Q U ∧ NondegOn Q W := by
  constructor
  · intro hS
    have hU : NondegOn Q U := by
      intro u hu hu'
      refine hS u ⟨hUW hu, ?_⟩ fun y hy => ?_
      · rw [LinearMap.BilinForm.mem_orthogonal_iff]
        exact fun n hn => hQ _ _ (hu' n hn)
      · exact (LinearMap.BilinForm.mem_orthogonal_iff.1 hy.2) u hu
    refine ⟨hU, fun x hx hx' => ?_⟩
    obtain ⟨u, hu, hz⟩ := exists_sub_mem_orthogonal hQ hU x
    have hu0 : u = 0 := by
      refine hU u hu fun u' hu' => ?_
      have h1 : Q x u' = 0 := hx' u' (hUW hu')
      have h2 : Q (x - u) u' = 0 :=
        hQ _ _ ((LinearMap.BilinForm.mem_orthogonal_iff.1 hz) u' hu')
      rw [map_sub, LinearMap.sub_apply, h1, zero_sub, neg_eq_zero] at h2
      exact h2
    rw [hu0, sub_zero] at hz
    exact hS x ⟨hx, hz⟩ fun y hy => hx' y hy.1
  · rintro ⟨hU, hW⟩ x hx hx'
    refine hW x hx.1 fun w hw => ?_
    obtain ⟨u, hu, hz⟩ := exists_sub_mem_orthogonal hQ hU w
    have hdec : w = u + (w - u) := by abel
    rw [hdec, map_add]
    have h1 : Q x u = 0 := hQ _ _ ((LinearMap.BilinForm.mem_orthogonal_iff.1 hx.2) u hu)
    have h2 : Q x (w - u) = 0 := hx' (w - u) ⟨W.sub_mem hw (hUW hu), hz⟩
    rw [h1, h2, add_zero]

/-- **`Sch^Ш ⇔ [AS-13] ∧ Sch^Sel`** (H-26, abstract form): with `U = E(ℚ) ⊗ ℚ_p ≤ ker N`,
`Q|(ker N ∩ U^⊥)` nondegenerate iff `Q|U` and `Q|ker N` are. -/
theorem schSha_iff (hQ : Q.IsRefl) {N : Module.End K V} {U : Submodule K V}
    (hU : U ≤ LinearMap.ker N) :
    NondegOn Q (LinearMap.ker N ⊓ Q.orthogonal U) ↔
      NondegOn Q U ∧ NondegOn Q (LinearMap.ker N) :=
  nondegOn_inf_orthogonal_iff hQ hU

/-- **Under `[AS-13]`, `Sch^Sel ⇔ Sch^Ш`.** This is the precise form of the S-30 split
"`Sch^Sel = [AS-13] ∧ Sch^Ш`": the implication `Sch^Sel ⇒ [AS-13]` is not available in general
(`hyp_nondegOn_top`, `hyp_not_nondegOn_line`). -/
theorem schSel_iff_schSha (hQ : Q.IsRefl) {N : Module.End K V} {U : Submodule K V}
    (hU : U ≤ LinearMap.ker N) (h13 : NondegOn Q U) :
    NondegOn Q (LinearMap.ker N) ↔ NondegOn Q (LinearMap.ker N ⊓ Q.orthogonal U) := by
  rw [schSha_iff hQ hU]
  exact ⟨fun h => ⟨h13, h⟩, fun h => h.2⟩

end Split

end Germ

/-! ### The counterexample: `Sch^Sel` without `[AS-13]` -/

/-- The hyperbolic form `Q(x, y) = x₀ y₁ + x₁ y₀` on `ℚ²` (the germ with `N = 0`, `ker N = ℚ²`,
Jordan type `(1, 1)`). -/
def hyp : LinearMap.BilinForm ℚ (Fin 2 → ℚ) :=
  LinearMap.mk₂ ℚ (fun x y => x 0 * y 1 + x 1 * y 0)
    (fun x x' y => by simp only [Pi.add_apply]; ring)
    (fun c x y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y y' => by simp only [Pi.add_apply]; ring)
    (fun c x y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem hyp_apply (x y : Fin 2 → ℚ) : hyp x y = x 0 * y 1 + x 1 * y 0 := rfl

theorem hyp_isRefl : hyp.IsRefl := fun x y h => by
  rw [hyp_apply] at h ⊢
  linarith

/-- `Sch^Sel` holds in the model: `Q` is nondegenerate on `ker N = ℚ²`. -/
theorem hyp_nondegOn_top : NondegOn hyp ⊤ := by
  intro x _ hx
  have h0 := hx ![1, 0] Submodule.mem_top
  have h1 := hx ![0, 1] Submodule.mem_top
  simp [hyp_apply] at h0 h1
  funext i
  fin_cases i <;> simp [h0, h1]

/-- `[AS-13]` fails in the model: the point line `U = ℚ e₀` is isotropic. -/
theorem hyp_not_nondegOn_line : ¬ NondegOn hyp (ℚ ∙ (![1, 0] : Fin 2 → ℚ)) := by
  intro h
  have := h ![1, 0] (Submodule.mem_span_singleton_self _) fun w hw => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
    simp [hyp_apply]
  have h0 := congrFun this 0
  simp at h0

end BSDTrackA.HeightLinAlg
