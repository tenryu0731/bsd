import Mathlib
import BsdExp.Conjectures
import BsdExp.LeopoldtG

/-!
# A-45: the matrix coefficient conjecture transported to `G`

Campaign A-45 (experimental zone; review `bsd-research/review/A-45-mccg.md`, log `A480`–).

**Setting** (A-36, X-17, A-41). Row `i` of `X` is the torus part of `log_G P̃_i` in a
`ℚ`-rational splitting, `ℓ_i = log_E P_i`, and `c` is a splitting for which the height
`X - ℓ cᵀ` is symmetric (`BsdExp.LeopoldtG`). All data are abstract.

**Results.**
* `leopoldtG_of_mccG_brumerG` (experimental): `MCC_G(r)` `[AS-36]` and Brumer_G `[AS-37]` give
  `det X ≠ 0`, hence Leopoldt_G `[AS-32]` (I-12's reduction; there the matrix used is `X`).
* `not_mccG_three` (experimental, a no-go): if the height `X - ℓ cᵀ` is symmetric, then
  `X - Xᵀ = ℓ cᵀ - c ℓᵀ` has rank `≤ 2`; with six distinct indices the `3 × 3` block
  `(X - Xᵀ)[e, f]` is singular, while Brumer_G makes its nine entries `ℚ`-independent, so no
  rational `w, v` kill it. Hence the Dasgupta–Kakde form of the conjecture (`∀ n, MCCG n`) is
  false for `r ≥ 6` (`not_mccG_three_fin`). The structural rank conjecture cannot be transported
  either: the coordinates satisfy polynomial relations (Roy's equivalence with Schanuel needs
  their absence), so Dasgupta–Kakde Thm 2.1 gives nothing for `G`.

These are statements about matrices, not about a curve.
-/

open Matrix

namespace BsdExp.MCCG

variable {K : Type*} [Field K] [CharZero K]

/-- The `X`-part of Brumer_G. -/
theorem linearIndependent_X {ι : Type*} {ℓ : ι → K} {X : Matrix ι ι K}
    (hB : Conj.BrumerG ℓ X) : LinearIndependent ℚ (fun p : ι × ι => X p.1 p.2) := by
  have h : LinearIndependent ℚ (Sum.elim ℓ (fun p : ι × ι => X p.1 p.2)) := hB
  simpa [Function.comp_def] using h.comp Sum.inr Sum.inr_injective

/-- **I-12's reduction** (experimental): `MCC_G(r)` `[AS-36]` and Brumer_G `[AS-37]` give
`det X ≠ 0`. -/
theorem det_ne_zero_of_mccG_brumerG {r : ℕ} (ℓ : Fin r → K) (X : Matrix (Fin r) (Fin r) K)
    (hM : Conj.MCCG r X) (hB : Conj.BrumerG ℓ X) : X.det ≠ 0 := by
  intro hdet
  obtain ⟨w, v, hw, hv, hsum⟩ :=
    hM X (fun a b => Submodule.subset_span ⟨(a, b), rfl⟩) hdet
  have hli := (Fintype.linearIndependent_iff).1 (linearIndependent_X hB)
    (fun p => w p.1 * v p.2) (by rw [Fintype.sum_prod_type]; exact hsum)
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hw
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hv
  exact mul_ne_zero ha hb (hli (a, b))

/-- **I-12's reduction, Leopoldt_G form** (experimental): `MCC_G(r)` `[AS-36]` and Brumer_G
`[AS-37]` give Leopoldt_G `[AS-32]`. -/
theorem leopoldtG_of_mccG_brumerG {r : ℕ} (ℓ : Fin r → K) (X : Matrix (Fin r) (Fin r) K)
    (hM : Conj.MCCG r X) (hB : Conj.BrumerG ℓ X) : Conj.LeopoldtG ℓ X :=
  BsdExp.LeopoldtG.leopoldtG_of_det_ne_zero ℓ X (det_ne_zero_of_mccG_brumerG ℓ X hM hB)

/-- The antisymmetric part of `X` when the height `X - ℓ cᵀ` is symmetric (no hypotheses). -/
theorem sub_transpose_apply {ι : Type*} (ℓ c : ι → K) (X : Matrix ι ι K)
    (hs : (X - vecMulVec ℓ c)ᵀ = X - vecMulVec ℓ c) (i j : ι) :
    X i j - X j i = ℓ i * c j - ℓ j * c i := by
  have h := congrFun (congrFun hs j) i
  simp only [transpose_apply, Matrix.sub_apply, Matrix.vecMulVec_apply] at h
  linear_combination h

/-- The `3 × 3` block of `X - Xᵀ` on rows `e` and columns `f` is singular when the height is
symmetric (no hypotheses): `X - Xᵀ = ℓ cᵀ - c ℓᵀ` has rank `≤ 2`. -/
theorem det_block_eq_zero {ι : Type*} (ℓ c : ι → K) (X : Matrix ι ι K)
    (hs : (X - vecMulVec ℓ c)ᵀ = X - vecMulVec ℓ c) (e f : Fin 3 → ι) :
    (Matrix.of fun a b => X (e a) (f b) - X (f b) (e a)).det = 0 := by
  have h := sub_transpose_apply ℓ c X hs
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, h]
  ring

/-- **No-go** (experimental): with six distinct indices, a symmetric height and Brumer_G
`[AS-37]`, the `3 × 3` form of the matrix coefficient conjecture fails for `X`. -/
theorem not_mccG_three {ι : Type*} (ℓ c : ι → K) (X : Matrix ι ι K)
    (hs : (X - vecMulVec ℓ c)ᵀ = X - vecMulVec ℓ c) (hB : Conj.BrumerG ℓ X)
    (e f : Fin 3 → ι) (he : Function.Injective e) (hf : Function.Injective f)
    (hef : ∀ a b, e a ≠ f b) : ¬ Conj.MCCG 3 X := by
  intro hM
  set M : Matrix (Fin 3) (Fin 3) K :=
    Matrix.of fun a b => X (e a) (f b) - X (f b) (e a) with hMdef
  have hspan : ∀ a b, M a b ∈ Submodule.span ℚ (Set.range fun p : ι × ι => X p.1 p.2) := by
    intro a b
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨(e a, f b), rfl⟩)
      (Submodule.subset_span ⟨(f b, e a), rfl⟩)
  obtain ⟨w, v, hw, hv, hsum⟩ := hM M hspan (det_block_eq_zero ℓ c X hs e f)
  let ψ : (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3) → ι × ι :=
    Sum.elim (fun ab => (e ab.1, f ab.2)) (fun ab => (f ab.2, e ab.1))
  have hψ : Function.Injective ψ := by
    rintro (⟨a, b⟩ | ⟨a, b⟩) (⟨a', b'⟩ | ⟨a', b'⟩) h <;>
      simp only [ψ, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
    · rw [he h.1, hf h.2]
    · exact absurd h.1 (hef a b')
    · exact absurd h.1.symm (hef a' b)
    · rw [hf h.1, he h.2]
  have hli := (Fintype.linearIndependent_iff).1 ((linearIndependent_X hB).comp ψ hψ)
    (Sum.elim (fun ab => w ab.1 * v ab.2) (fun ab => -(w ab.1 * v ab.2))) (by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [ψ, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, neg_smul,
        Finset.sum_neg_distrib]
      rw [← sub_eq_add_neg]
      simpa only [hMdef, Matrix.of_apply, smul_sub, Finset.sum_sub_distrib] using hsum)
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hw
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hv
  exact mul_ne_zero ha hb (by simpa using hli (Sum.inl (a, b)))

/-- **No-go for `r ≥ 6`** (experimental): for `ι = Fin r` with `6 ≤ r`, a symmetric height and
Brumer_G `[AS-37]` refute `MCCG 3`, hence the Dasgupta–Kakde form `∀ n, MCCG n`. -/
theorem not_mccG_three_fin {r : ℕ} (hr : 6 ≤ r) (ℓ c : Fin r → K) (X : Matrix (Fin r) (Fin r) K)
    (hs : (X - vecMulVec ℓ c)ᵀ = X - vecMulVec ℓ c) (hB : Conj.BrumerG ℓ X) :
    ¬ Conj.MCCG 3 X := by
  refine not_mccG_three ℓ c X hs hB (fun a => ⟨a.val, by have := a.isLt; omega⟩)
    (fun b => ⟨b.val + 3, by have := b.isLt; omega⟩) ?_ ?_ ?_
  · intro a a' h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro b b' h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro a b h
    have h1 := congrArg Fin.val h
    have h2 := a.isLt
    simp only at h1
    omega

end BsdExp.MCCG
