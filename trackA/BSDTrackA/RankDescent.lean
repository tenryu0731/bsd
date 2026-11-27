import BSDTrackA.NFDescent
import BSDTrackA.RankFormula

/-!
# The rank from a complete 2-descent

For an elliptic curve `W` over a number field `K` with full rational 2-torsion
(`IsRoots W e₁ e₂ e₃`, distinct `eᵢ`):
* `card_ker_two`: `#W(K)[2] = 4`;
* `ker_descentHom_eq`: `ker (δ_{e₁}, δ_{e₂}) = 2W(K)`;
* `two_pow_rank_add_two`: `2 ^ (rank W(K) + 2) = #(image of (δ_{e₁}, δ_{e₂}))`.

So the Mordell–Weil rank is read off exactly from the image of the descent map, and any finite
set known to contain the image gives an upper bound for the rank (`rank_le_of_range_subset`).
-/

open Module WeierstrassCurve WeierstrassCurve.Affine

namespace BSDTrackA

variable {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve F} {e₁ e₂ e₃ : F}

/-- The 2-torsion point `(e, -(a₁e + a₃)/2)` attached to a root `e`. -/
noncomputable def twoTorsionPt (h : IsRoots W e₁ e₂ e₃) (h2 : (2 : F) ≠ 0) (h₁₂ : e₁ ≠ e₂)
    (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) (e : F) (he : e = e₁ ∨ e = e₂ ∨ e = e₃) :
    W.toAffine.Point :=
  .some e (-(W.a₁ * e + W.a₃) / 2)
    ((W.toAffine.equation_iff_nonsingular_of_Δ_ne_zero (h.Δ_ne_zero h2 h₁₂ h₁₃ h₂₃)).1 (by
      rw [h.equation_iff h2]
      rcases he with rfl | rfl | rfl <;> field_simp <;> ring))

/-- The four points of `W[2]`, indexed by `Option (Fin 3)`. -/
noncomputable def twoTorsionFun (h : IsRoots W e₁ e₂ e₃) (h2 : (2 : F) ≠ 0) (h₁₂ : e₁ ≠ e₂)
    (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) : Option (Fin 3) → W.toAffine.Point
  | none => 0
  | some 0 => twoTorsionPt h h2 h₁₂ h₁₃ h₂₃ e₁ (Or.inl rfl)
  | some 1 => twoTorsionPt h h2 h₁₂ h₁₃ h₂₃ e₂ (Or.inr (Or.inl rfl))
  | some 2 => twoTorsionPt h h2 h₁₂ h₁₃ h₂₃ e₃ (Or.inr (Or.inr rfl))

omit [DecidableEq F] in
lemma twoTorsionFun_injective (h : IsRoots W e₁ e₂ e₃) (h2 : (2 : F) ≠ 0) (h₁₂ : e₁ ≠ e₂)
    (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) : Function.Injective (twoTorsionFun h h2 h₁₂ h₁₃ h₂₃) := by
  intro a b hab
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · fin_cases b <;> simp [twoTorsionFun, twoTorsionPt, Point.zero_def] at hab
  · fin_cases a <;> simp [twoTorsionFun, twoTorsionPt, Point.zero_def] at hab
  · fin_cases a <;> fin_cases b <;>
      simp only [twoTorsionFun, twoTorsionPt, Point.some.injEq] at hab <;>
      first
        | rfl
        | exact absurd hab.1 h₁₂ | exact absurd hab.1 h₁₃ | exact absurd hab.1 h₂₃
        | exact absurd hab.1.symm h₁₂ | exact absurd hab.1.symm h₁₃
        | exact absurd hab.1.symm h₂₃

lemma mem_ker_two_iff (h : IsRoots W e₁ e₂ e₃) (h2 : (2 : F) ≠ 0) (h₁₂ : e₁ ≠ e₂)
    (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) (P : W.toAffine.Point) :
    P ∈ (nsmulAddMonoidHom 2 : W.toAffine.Point →+ W.toAffine.Point).ker ↔
      P ∈ Set.range (twoTorsionFun h h2 h₁₂ h₁₃ h₂₃) := by
  rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, two_nsmul]
  constructor
  · intro hP
    rcases P with _ | ⟨x, y, hxy⟩
    · exact ⟨none, rfl⟩
    have hy : y = W.toAffine.negY x y := by
      by_contra hne
      rw [Point.add_self_of_Y_ne hne] at hP
      exact Point.some_ne_zero _ hP
    have hy' : y = -(W.a₁ * x + W.a₃) / 2 := by
      rw [Affine.negY] at hy; field_simp; linear_combination hy
    have heq := (h.equation_iff h2 x y).1 hxy.1
    have h0 : (x - e₁) * (x - e₂) * (x - e₃) = 0 := by
      have h4 : (4 : F) ≠ 0 := four_ne_zero' h2
      have : 4 * ((x - e₁) * (x - e₂) * (x - e₃)) = 0 := by
        rw [← heq, hy']; field_simp; ring
      exact (mul_eq_zero.1 this).resolve_left h4
    rcases mul_eq_zero.1 h0 with h0 | h0
    · rcases mul_eq_zero.1 h0 with h0 | h0
      · refine ⟨some 0, ?_⟩
        simp only [twoTorsionFun, twoTorsionPt, Point.some.injEq]
        have := sub_eq_zero.1 h0; subst this; exact ⟨rfl, hy'.symm⟩
      · refine ⟨some 1, ?_⟩
        simp only [twoTorsionFun, twoTorsionPt, Point.some.injEq]
        have := sub_eq_zero.1 h0; subst this; exact ⟨rfl, hy'.symm⟩
    · refine ⟨some 2, ?_⟩
      simp only [twoTorsionFun, twoTorsionPt, Point.some.injEq]
      have := sub_eq_zero.1 h0; subst this; exact ⟨rfl, hy'.symm⟩
  · rintro ⟨a, rfl⟩
    have key : ∀ (e : F) (he : e = e₁ ∨ e = e₂ ∨ e = e₃),
        twoTorsionPt h h2 h₁₂ h₁₃ h₂₃ e he + twoTorsionPt h h2 h₁₂ h₁₃ h₂₃ e he = 0 := by
      intro e he
      refine Point.add_self_of_Y_eq ?_
      simp only [Affine.negY]; field_simp; ring
    rcases a with _ | a
    · rfl
    fin_cases a
    · exact key _ (Or.inl rfl)
    · exact key _ (Or.inr (Or.inl rfl))
    · exact key _ (Or.inr (Or.inr rfl))

lemma card_ker_two (h : IsRoots W e₁ e₂ e₃) (h2 : (2 : F) ≠ 0) (h₁₂ : e₁ ≠ e₂)
    (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) :
    Nat.card (nsmulAddMonoidHom 2 : W.toAffine.Point →+ W.toAffine.Point).ker = 4 := by
  have hset : ((nsmulAddMonoidHom 2 : W.toAffine.Point →+ W.toAffine.Point).ker :
      Set W.toAffine.Point) = Set.range (twoTorsionFun h h2 h₁₂ h₁₃ h₂₃) := by
    ext P; exact mem_ker_two_iff h h2 h₁₂ h₁₃ h₂₃ P
  rw [← SetLike.coe_sort_coe, hset, Nat.card_range_of_injective
    (twoTorsionFun_injective h h2 h₁₂ h₁₃ h₂₃)]
  simp

lemma ker_descentHom_eq (h : IsRoots W e₁ e₂ e₃) (h2 : (2 : F) ≠ 0) (h₁₂ : e₁ ≠ e₂)
    (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) :
    (descentHom W e₁ e₂ e₃ h h2 h₁₂ h₁₃ h₂₃).ker =
      (nsmulAddMonoidHom 2 : W.toAffine.Point →+ W.toAffine.Point).range := by
  refine le_antisymm (ker_descentHom_le h h2 h₁₂ h₁₃ h₂₃) ?_
  rintro _ ⟨R, rfl⟩
  rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, two_nsmul, map_add]
  ext
  · simp only [Prod.fst_add, Prod.fst_zero, descentHom, AddMonoidHom.prod_apply]
    exact congrArg Additive.ofMul (SqClass.mul_self _)
  · simp only [Prod.snd_add, Prod.snd_zero, descentHom, AddMonoidHom.prod_apply]
    exact congrArg Additive.ofMul (SqClass.mul_self _)

/-- **Rank from 2-descent**: `2 ^ (rank W(K) + 2) = #(image of the complete 2-descent map)`. -/
theorem two_pow_rank_add_two {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    {W : WeierstrassCurve K} {e₁ e₂ e₃ : K} (h : IsRoots W e₁ e₂ e₃) (h₁₂ : e₁ ≠ e₂)
    (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) :
    2 ^ (finrank ℤ W.toAffine.Point + 2) =
      Nat.card (descentHom W e₁ e₂ e₃ h two_ne_zero h₁₂ h₁₃ h₂₃).range := by
  have := NF.mordellWeil h h₁₂ h₁₃ h₂₃
  rw [← AddSubgroup.index_ker, ker_descentHom_eq, index_two_eq, card_ker_two h two_ne_zero h₁₂ h₁₃ h₂₃,
    pow_add]
  norm_num

/-- **Rank bound**: if the image of the descent map is contained in a finite set `A`, then
`2 ^ (rank + 2) ≤ #A`. -/
theorem rank_le_of_range_subset {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    {W : WeierstrassCurve K} {e₁ e₂ e₃ : K} (h : IsRoots W e₁ e₂ e₃) (h₁₂ : e₁ ≠ e₂)
    (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    (A : Finset (Additive (SqClass K) × Additive (SqClass K)))
    (hA : ∀ P, descentHom W e₁ e₂ e₃ h two_ne_zero h₁₂ h₁₃ h₂₃ P ∈ A) :
    2 ^ (finrank ℤ W.toAffine.Point + 2) ≤ A.card := by
  rw [two_pow_rank_add_two h h₁₂ h₁₃ h₂₃, ← Nat.card_eq_finsetCard]
  refine Nat.card_mono A.finite_toSet ?_
  rintro _ ⟨P, rfl⟩
  exact hA P

end BSDTrackA
