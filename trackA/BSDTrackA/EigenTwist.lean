import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.FieldTheory.Finite.Basic

/-!
# The quadratic twist weight `χ_p(x² + y²)` is a Fourier eigenvector

For an odd prime `p`, `ψ` a primitive additive character of `ZMod p`, and
`f(x) = χ_p(x₁² + x₂²)` (quadratic character), the 2D Fourier transform
`f̂(y) = Σ_x f(x) ψ(x · y)` equals `p · f(y)`.

Proof (no Gauss sums): `Σ_x f(x) = 0` because `x ↦ (a x₁ - b x₂, b x₁ + a x₂)` with
`a² + b² = c` a nonsquare multiplies the form by `c`; `f` is invariant under scaling, so averaging
`f̂` over scalings collapses it, by orthogonality of `ψ`, onto the line `x · y = 0`, which is
`F_p · (-y₂, y₁)` and carries `f(y)` on each nonzero point.
-/

open Finset

namespace BSDTrackA.EigenTwist

variable {p : ℕ} [hp : Fact p.Prime]

/-- The twist weight `χ_p(x₁² + x₂²)`. -/
noncomputable def ftw (x : ZMod p × ZMod p) : ℂ := (quadraticChar (ZMod p) (x.1 ^ 2 + x.2 ^ 2) : ℂ)

/-- 2D Fourier transform over `ZMod p` with the dot-product pairing. -/
noncomputable def dft (ψ : AddChar (ZMod p) ℂ) (f : ZMod p × ZMod p → ℂ) (y : ZMod p × ZMod p) :
    ℂ := ∑ x, f x * ψ (x.1 * y.1 + x.2 * y.2)

lemma sum_ftw (hp2 : p ≠ 2) : ∑ x : ZMod p × ZMod p, ftw x = 0 := by
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  obtain ⟨c, hc'⟩ := FiniteField.exists_nonsquare hc
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p c
  have hc0 : c ≠ 0 := by rintro rfl; exact hc' ⟨0, by simp⟩
  let R : ZMod p × ZMod p → ZMod p × ZMod p := fun x ↦ (a * x.1 - b * x.2, b * x.1 + a * x.2)
  have hRinj : Function.Injective R := by
    intro x y hxy
    simp only [R, Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := hxy
    have e1 : c * x.1 = c * y.1 := by rw [← hab]; linear_combination a * h1 + b * h2
    have e2 : c * x.2 = c * y.2 := by rw [← hab]; linear_combination -b * h1 + a * h2
    exact Prod.ext (mul_left_cancel₀ hc0 e1) (mul_left_cancel₀ hc0 e2)
  have hRbij : Function.Bijective R := Finite.injective_iff_bijective.mp hRinj
  have hQ : ∀ x, (R x).1 ^ 2 + (R x).2 ^ 2 = c * (x.1 ^ 2 + x.2 ^ 2) := by
    intro x; simp only [R]; rw [← hab]; ring
  have hS : ∑ x : ZMod p × ZMod p, ftw (R x) = ∑ x : ZMod p × ZMod p, ftw x :=
    hRbij.sum_comp (ftw (p := p))
  have hχ : (quadraticChar (ZMod p) c : ℂ) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare.2 hc']; simp
  have hneg : ∑ x : ZMod p × ZMod p, ftw (R x) = -∑ x : ZMod p × ZMod p, ftw x := by
    simp only [ftw, hQ, map_mul, Int.cast_mul, hχ, neg_one_mul, sum_neg_distrib]
  have h2 : (2 : ℂ) * ∑ x : ZMod p × ZMod p, ftw x = 0 := by linear_combination hS.symm.trans hneg
  simpa using h2

lemma ftw_smul (μ : ZMod p) (x : ZMod p × ZMod p) :
    ftw (μ * x.1, μ * x.2) = (if μ = 0 then 0 else 1) * ftw x := by
  simp only [ftw]
  rw [show (μ * x.1) ^ 2 + (μ * x.2) ^ 2 = μ ^ 2 * (x.1 ^ 2 + x.2 ^ 2) by ring, map_mul]
  split_ifs with h
  · simp [h]
  · rw [quadraticChar_sq_one' h]; simp

lemma ftw_rot (y : ZMod p × ZMod p) : ftw (-y.2, y.1) = ftw y := by
  simp only [ftw]; congr 2; ring

/-- Points orthogonal to `y ≠ 0` are the multiples of `(-y₂, y₁)`. -/
lemma sum_orth (g : ZMod p × ZMod p → ℂ) {y : ZMod p × ZMod p} (hy : y ≠ 0) :
    ∑ x, (if x.1 * y.1 + x.2 * y.2 = 0 then g x else 0) = ∑ μ : ZMod p, g (μ * -y.2, μ * y.1) := by
  rw [← sum_filter]
  have hinj : Set.InjOn (fun μ : ZMod p ↦ (μ * -y.2, μ * y.1)) (univ : Finset (ZMod p)) := by
    intro μ _ ν _ h
    simp only [Prod.mk.injEq] at h
    by_cases h1 : y.1 = 0
    · have h2 : y.2 ≠ 0 := fun h2 ↦ hy (Prod.ext h1 h2)
      have := h.1; rw [mul_neg, mul_neg, neg_inj] at this
      exact mul_right_cancel₀ h2 this
    · exact mul_right_cancel₀ h1 h.2
  rw [← sum_image hinj]
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and, mem_image]
  constructor
  · intro hx
    by_cases h1 : y.1 = 0
    · have h2 : y.2 ≠ 0 := fun h2 ↦ hy (Prod.ext h1 h2)
      refine ⟨-(x.1 / y.2), ?_⟩
      rw [h1] at hx
      have hx2 : x.2 = 0 := by
        have : x.2 * y.2 = 0 := by linear_combination hx
        exact (mul_eq_zero.1 this).resolve_right h2
      ext
      · simp only; field_simp
      · simp [h1, hx2]
    · refine ⟨x.2 / y.1, ?_⟩
      ext
      · simp only; field_simp; linear_combination -hx
      · simp only; field_simp
  · rintro ⟨μ, rfl⟩
    ring

/-- **`χ_p(x₁² + x₂²)` is an eigenvector of the 2D Fourier transform, eigenvalue `p`.** -/
theorem dft_ftw (hp2 : p ≠ 2) {ψ : AddChar (ZMod p) ℂ} (hψ : ψ.IsPrimitive)
    (y : ZMod p × ZMod p) : dft ψ ftw y = p * ftw y := by
  set D := dft ψ ftw y
  -- scaling invariance
  have key : ∀ μ : ZMod p, ∑ x : ZMod p × ZMod p, ftw x * ψ (μ * (x.1 * y.1 + x.2 * y.2)) =
      D - (if μ = 0 then D else 0) := by
    intro μ
    split_ifs with hμ
    · simp [hμ, sum_ftw hp2]
    · rw [sub_zero]
      refine Fintype.sum_equiv (MulAction.toPerm (Units.mk0 μ hμ)) _ _ fun x ↦ ?_
      simp only [MulAction.toPerm_apply, Prod.smul_fst, Prod.smul_snd, Units.smul_def,
        Units.val_mk0, smul_eq_mul]
      rw [show ftw (μ • x) = ftw (μ * x.1, μ * x.2) from rfl, ftw_smul, if_neg hμ, one_mul]
      ring_nf
  have total : ∑ μ : ZMod p, ∑ x : ZMod p × ZMod p, ftw x * ψ (μ * (x.1 * y.1 + x.2 * y.2)) =
      (p - 1) * D := by
    simp only [key, sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
      sum_ite_eq', mem_univ, ite_true]
    ring
  have swap : ∑ μ : ZMod p, ∑ x : ZMod p × ZMod p, ftw x * ψ (μ * (x.1 * y.1 + x.2 * y.2)) =
      p * ∑ x : ZMod p × ZMod p, (if x.1 * y.1 + x.2 * y.2 = 0 then ftw x else 0) := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← mul_sum, AddChar.sum_mulShift _ hψ, ZMod.card]
    split_ifs <;> simp [mul_comm]
  have line : ∑ x : ZMod p × ZMod p, (if x.1 * y.1 + x.2 * y.2 = 0 then ftw x else 0) =
      (p - 1) * ftw y := by
    by_cases hy : y = 0
    · subst hy
      simp only [Prod.snd_zero, Prod.fst_zero, mul_zero, add_zero, ite_true]
      rw [sum_ftw hp2]; simp [ftw]
    · rw [sum_orth _ hy]
      have h : ∀ μ : ZMod p, ftw (μ * -y.2, μ * y.1) = (if μ = 0 then 0 else 1) * ftw y :=
        fun μ ↦ by rw [← ftw_rot y]; exact ftw_smul μ (-y.2, y.1)
      simp only [h]
      rw [← sum_mul]
      simp [sum_ite, filter_ne', card_univ, ZMod.card]
      left; rw [Nat.cast_sub hp.out.one_lt.le]; simp
  have hp1 : (p : ℂ) - 1 ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast hp.out.one_lt.ne'
  apply mul_left_cancel₀ hp1
  rw [← total, swap, line]
  ring

end BSDTrackA.EigenTwist
