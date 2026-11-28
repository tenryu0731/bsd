import BsdB.MonskyMatrix
import Mathlib.Data.Fin.VecNotation

/-!
# The Monsky-type symmetric matrix for even `n = 2m`

Index set `(P ⊕ P) ⊕ Fin 3`: `u_p` (odd part of `b`), `v_p` (odd part of `a`),
`t` (`2`-exponent of `b`), `s` (`2`-exponent of `a`), `w` (sign correction).
With `μ = ∑ e`, `ψ = ∑ f` and `∑_p A q p = 0`, the vector `(0, 1, 0, 1, 0)` is characteristic,
so `dim ker SE` is even iff `μ = 0` (`even_finrank_rad_iff`).
-/

open Matrix Module

namespace BsdB.MonskyEvenMatrix

open MonskyMatrix

variable {P : Type*} [Fintype P] [DecidableEq P]

abbrev IdxE (P : Type*) := (P ⊕ P) ⊕ Fin 3

variable (e f : P → ZMod 2) (A : P → P → ZMod 2) (μ ψ : ZMod 2)

/-- The `3 × 3` block on `t, s, w`. -/
def T3 : Fin 3 → Fin 3 → ZMod 2 :=
  ![![1 + μ, 1 + μ + ψ, 1], ![1 + μ + ψ, 1 + μ + ψ, 1 + μ], ![1, 1 + μ, 1]]

/-- The symmetric matrix for even `n`. -/
def SE : Matrix (IdxE P) (IdxE P) (ZMod 2) := fun i j =>
  match i, j with
  | .inl (.inl p), .inl (.inl q) => (if p = q then e p else 0) + e p * e q
  | .inl (.inl p), .inl (.inr q) => A p q + (if p = q then f p else 0)
  | .inl (.inl p), .inr k => ![0, f p, e p] k
  | .inl (.inr p), .inl (.inl q) => A q p + (if p = q then f p else 0)
  | .inl (.inr p), .inl (.inr q) => if p = q then f p else 0
  | .inl (.inr p), .inr k => ![f p, 0, e p] k
  | .inr k, .inl (.inl q) => ![0, f q, e q] k
  | .inr k, .inl (.inr q) => ![f q, 0, e q] k
  | .inr k, .inr l => T3 μ ψ k l

omit [Fintype P] in
lemma SE_symm : (SE e f A μ ψ)ᵀ = SE e f A μ ψ := by
  ext i j
  rw [transpose_apply]
  rcases i with (p | p) | k <;> rcases j with (q | q) | l <;> simp only [SE]
  · by_cases h : p = q
    · subst h; rfl
    · simp [h, Ne.symm h, mul_comm]
  · by_cases h : p = q
    · subst h; rfl
    · simp [h, Ne.symm h]
  · by_cases h : p = q
    · subst h; rfl
    · simp [h, Ne.symm h]
  · by_cases h : p = q
    · subst h; rfl
    · simp [h, Ne.symm h]
  · fin_cases k <;> fin_cases l <;> rfl

/-- The characteristic vector `(0, 1, 0, 1, 0)`. -/
def cvecE : IdxE P → ZMod 2
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr k => ![0, 1, 0] k

variable {e f A μ ψ}

lemma cvecE_char (hμ : μ = ∑ p, e p) (hψ : ψ = ∑ p, f p) (hA : ∀ q, ∑ p, A q p = 0)
    (j : IdxE P) : ∑ i, cvecE i * SE e f A μ ψ i j = SE e f A μ ψ j j := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_three]
  rcases j with (q | q) | l
  · simp only [cvecE, SE, zero_mul, Finset.sum_const_zero, one_mul, zero_add, add_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, ite_true, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, hA q]
    generalize e q = a; generalize f q = b; revert a b; decide
  · simp only [cvecE, SE, zero_mul, Finset.sum_const_zero, one_mul, zero_add, add_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, ite_true, Finset.sum_ite_eq', Finset.mem_univ, mul_zero]
  · fin_cases l <;>
      simp [cvecE, SE, T3, ← hμ, ← hψ] <;>
      generalize μ = a <;> generalize ψ = b <;> revert a b <;> decide

lemma bil_cvecE (hμ : μ = ∑ p, e p) (hψ : ψ = ∑ p, f p) (hA : ∀ q, ∑ p, A q p = 0) :
    bil (SE e f A μ ψ) cvecE cvecE = 1 + μ := by
  rw [bil_apply, dotProduct_mulVec]
  simp only [dotProduct, vecMul, cvecE_char hμ hψ hA]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_three]
  simp only [cvecE, SE, T3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one, Finset.sum_const_zero, zero_add,
    ite_true, add_zero]
  rw [← hψ]
  generalize μ = a; generalize ψ = b; revert a b; decide

omit [DecidableEq P] in
lemma finrank_IdxE : finrank (ZMod 2) (IdxE P → ZMod 2) = 2 * Fintype.card P + 3 := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]
  ring

/-- **Parity of the corank of the even Monsky-type matrix.** -/
theorem even_finrank_rad_iff (hμ : μ = ∑ p, e p) (hψ : ψ = ∑ p, f p) (hA : ∀ q, ∑ p, A q p = 0) :
    Even (finrank (ZMod 2) (AltRank.rad (bil (SE e f A μ ψ)))) ↔ μ = 0 := by
  have h := even_finrank_sub_iff (SE_symm e f A μ ψ) cvecE (cvecE_char hμ hψ hA)
  rw [bil_cvecE hμ hψ hA, finrank_IdxE] at h
  have hle : finrank (ZMod 2) (AltRank.rad (bil (SE e f A μ ψ))) ≤ 2 * Fintype.card P + 3 := by
    rw [← finrank_IdxE]; exact Submodule.finrank_le _
  rw [Nat.even_sub hle] at h
  have hodd : ¬ Even (2 * Fintype.card P + 3) := by
    rw [Nat.not_even_iff_odd]; exact ⟨Fintype.card P + 1, by ring⟩
  have key : ∀ a : ZMod 2, (1 + a = 0) ↔ ¬ (a = 0) := by decide
  rw [key μ] at h
  tauto

/-! ### The kernel equations -/

variable (e f A μ ψ)

lemma mulVecE_u (X : IdxE P → ZMod 2) (p : P) :
    (SE e f A μ ψ *ᵥ X) (.inl (.inl p)) = e p * X (.inl (.inl p)) +
      e p * ∑ q, e q * X (.inl (.inl q)) + ∑ q, A p q * X (.inl (.inr q)) +
        f p * X (.inl (.inr p)) + f p * X (.inr 1) + e p * X (.inr 2) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three, SE, add_mul,
    Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.mul_sum, mul_assoc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

lemma mulVecE_v (X : IdxE P → ZMod 2) (p : P) :
    (SE e f A μ ψ *ᵥ X) (.inl (.inr p)) = ∑ q, A q p * X (.inl (.inl q)) +
      f p * X (.inl (.inl p)) + f p * X (.inl (.inr p)) + f p * X (.inr 0) +
        e p * X (.inr 2) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three, SE, add_mul,
    Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

lemma mulVecE_t (X : IdxE P → ZMod 2) :
    (SE e f A μ ψ *ᵥ X) (.inr 0) = ∑ q, f q * X (.inl (.inr q)) + (1 + μ) * X (.inr 0) +
      (1 + μ + ψ) * X (.inr 1) + X (.inr 2) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three, SE, T3,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, zero_mul, Finset.sum_const_zero, zero_add]
  ring

lemma mulVecE_s (X : IdxE P → ZMod 2) :
    (SE e f A μ ψ *ᵥ X) (.inr 1) = ∑ q, f q * X (.inl (.inl q)) + (1 + μ + ψ) * X (.inr 0) +
      (1 + μ + ψ) * X (.inr 1) + (1 + μ) * X (.inr 2) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three, SE, T3,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, zero_mul, Finset.sum_const_zero, add_zero]
  ring

lemma mulVecE_w (X : IdxE P → ZMod 2) :
    (SE e f A μ ψ *ᵥ X) (.inr 2) = ∑ q, e q * X (.inl (.inl q)) + ∑ q, e q * X (.inl (.inr q)) +
      X (.inr 0) + (1 + μ) * X (.inr 1) + X (.inr 2) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three, SE, T3,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

end BsdB.MonskyEvenMatrix
