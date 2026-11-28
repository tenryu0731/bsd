import BsdB.AltRank
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# A Monsky-type symmetric matrix over `𝔽₂` and the parity of its corank

For a finite index set `P` (the odd primes dividing `n`), data `e f : P → 𝔽₂`,
`A : P → P → 𝔽₂` and `ν φ : 𝔽₂`, we define a symmetric `(2|P|+2)`-square matrix `S` and show

  `dim ker S` is even  ↔  `φ + ν = 0`

(`even_finrank_rad_iff`). The proof uses the characteristic vector `c = (0, 0, 1, ν)` and
`AltRank.even_finrank_sub_ker_iff`. The matrix is chosen so that its kernel is the 2-Selmer
group of `y² = x³ - n²x` (see `MonskySelmer`).
-/

open Matrix Module

namespace BsdB.MonskyMatrix

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The bilinear form `x, y ↦ xᵀ S y`. -/
def bil (S : Matrix ι ι (ZMod 2)) : LinearMap.BilinForm (ZMod 2) (ι → ZMod 2) :=
  LinearMap.mk₂ (ZMod 2) (fun x y => x ⬝ᵥ (S *ᵥ y))
    (fun x x' y => add_dotProduct _ _ _)
    (fun c x y => smul_dotProduct _ _ _)
    (fun x y y' => by rw [mulVec_add, dotProduct_add])
    (fun c x y => by rw [mulVec_smul, dotProduct_smul])

lemma bil_apply (S : Matrix ι ι (ZMod 2)) (x y : ι → ZMod 2) : bil S x y = x ⬝ᵥ (S *ᵥ y) := rfl

lemma bil_symm {S : Matrix ι ι (ZMod 2)} (hS : Sᵀ = S) (x y : ι → ZMod 2) :
    bil S x y = bil S y x := by
  rw [bil_apply, bil_apply, dotProduct_mulVec, ← mulVec_transpose, hS, dotProduct_comm]

lemma mem_rad_iff {S : Matrix ι ι (ZMod 2)} (hS : Sᵀ = S) (x : ι → ZMod 2) :
    x ∈ AltRank.rad (bil S) ↔ S *ᵥ x = 0 := by
  show bil S x = 0 ↔ _
  constructor
  · intro h
    ext j
    have h1 : bil S (Pi.single j 1) x = 0 := by rw [bil_symm hS, h]; rfl
    rw [bil_apply, single_dotProduct, one_mul] at h1
    exact h1
  · intro h
    refine LinearMap.ext fun y => ?_
    rw [LinearMap.zero_apply, bil_symm hS, bil_apply, h, dotProduct_zero]

lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by revert a; decide

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

/-- Over `𝔽₂`, the quadratic form of a symmetric matrix is the linear form `x ↦ ∑ Sᵢᵢ xᵢ`. -/
theorem bil_self {S : Matrix ι ι (ZMod 2)} (hS : Sᵀ = S) (x : ι → ZMod 2) :
    bil S x x = ∑ i, S i i * x i := by
  classical
  have h1 : bil S x x = ∑ p ∈ (Finset.univ : Finset ι) ×ˢ Finset.univ, x p.1 * S p.1 p.2 * x p.2 := by
    rw [bil_apply, Finset.sum_product]
    simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  rw [h1, ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _),
    Finset.sum_diag]
  have hoff : ∑ p ∈ (Finset.univ : Finset ι).offDiag, x p.1 * S p.1 p.2 * x p.2 = 0 := by
    refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p _
      have : S p.2 p.1 = S p.1 p.2 := by
        rw [← transpose_apply S p.1 p.2, hS]
      simp only [Prod.fst_swap, Prod.snd_swap, this]
      rw [show x p.2 * S p.1 p.2 * x p.1 = x p.1 * S p.1 p.2 * x p.2 by ring, zmod2_add_self]
    · intro p hp _ h
      rw [Finset.mem_offDiag] at hp
      exact hp.2.2 (Prod.ext_iff.1 h).2
    · intro p hp
      rw [Finset.mem_offDiag] at hp ⊢
      exact ⟨hp.2.1, hp.1, fun h => hp.2.2 h.symm⟩
    · intro p _; rfl
  rw [hoff, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm (x i), mul_assoc, zmod2_mul_self]

/-- Characteristic-vector parity for a symmetric matrix over `𝔽₂`. -/
theorem even_finrank_sub_iff {S : Matrix ι ι (ZMod 2)} (hS : Sᵀ = S) (c : ι → ZMod 2)
    (hc : ∀ j, ∑ i, c i * S i j = S j j) :
    Even (finrank (ZMod 2) (ι → ZMod 2) - finrank (ZMod 2) (AltRank.rad (bil S))) ↔
      bil S c c = 0 := by
  apply AltRank.even_finrank_sub_ker_iff (bil S) (bil_symm hS) c
  intro x
  rw [bil_self hS, bil_apply, dotProduct_mulVec]
  simp only [dotProduct, vecMul, hc]

end Generic

section Monsky

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- Index set: `u_p` (exponents of `b`), `v_p` (exponents of `a`), `t` (`2`-exponent of `b`),
`w` (sign correction). -/
abbrev Idx (P : Type*) := (P ⊕ P) ⊕ Fin 2

variable (e f : P → ZMod 2) (A : P → P → ZMod 2) (ν φ : ZMod 2)

/-- The symmetric Monsky-type matrix. -/
def S : Matrix (Idx P) (Idx P) (ZMod 2) := fun i j =>
  match i, j with
  | .inl (.inl p), .inl (.inl q) => (if p = q then e p else 0) + e p * e q
  | .inl (.inl p), .inl (.inr q) => A p q
  | .inl (.inl p), .inr k => if k = 0 then 0 else (1 + ν) * e p
  | .inl (.inr p), .inl (.inl q) => A q p
  | .inl (.inr p), .inl (.inr q) => if p = q then f p else 0
  | .inl (.inr p), .inr k => if k = 0 then f p else (1 + ν) * e p
  | .inr k, .inl (.inl q) => if k = 0 then 0 else (1 + ν) * e q
  | .inr k, .inl (.inr q) => if k = 0 then f q else (1 + ν) * e q
  | .inr k, .inr l => if k = 0 then (if l = 0 then φ else 0) else (if l = 0 then 0 else ν)

lemma S_symm : (S e f A ν φ)ᵀ = S e f A ν φ := by
  ext i j
  rw [transpose_apply]
  rcases i with (p | p) | k <;> rcases j with (q | q) | l <;> simp only [S]
  · by_cases h : p = q
    · subst h; rfl
    · simp [h, Ne.symm h, mul_comm]
  · by_cases h : p = q
    · subst h; rfl
    · simp [h, Ne.symm h]
  · fin_cases k <;> fin_cases l <;> rfl

/-- The characteristic vector `(0, 0, 1, ν)`. -/
def cvec : Idx P → ZMod 2
  | .inl _ => 0
  | .inr k => if k = 0 then 1 else ν

lemma zmod2_mul_one_add (a : ZMod 2) : a * (1 + a) = 0 := by revert a; decide

lemma cvec_char (j : Idx P) : ∑ i, cvec ν i * S e f A ν φ i j = S e f A ν φ j j := by
  have h10 : ¬ (1 : Fin 2) = 0 := by decide
  rw [Fintype.sum_sum_type, Fin.sum_univ_two]
  rcases j with (q | q) | l
  · simp [cvec, S, h10]
    generalize e q = a; revert a ν; decide
  · simp [cvec, S, h10]
    generalize e q = a; revert a ν; decide
  · fin_cases l <;> simp [cvec, S, h10, zmod2_mul_self]

lemma bil_cvec : bil (S e f A ν φ) (cvec ν) (cvec ν) = φ + ν := by
  rw [bil_apply]
  simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, cvec, S]
  simp [zmod2_mul_self]

lemma finrank_Idx : finrank (ZMod 2) (Idx P → ZMod 2) = 2 * Fintype.card P + 2 := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]
  ring

/-- **Parity of the corank of the Monsky-type matrix.** -/
theorem even_finrank_rad_iff :
    Even (finrank (ZMod 2) (AltRank.rad (bil (S e f A ν φ)))) ↔ φ + ν = 0 := by
  have h := even_finrank_sub_iff (S_symm e f A ν φ) (cvec ν) (cvec_char e f A ν φ)
  rw [bil_cvec, finrank_Idx] at h
  have hle : finrank (ZMod 2) (AltRank.rad (bil (S e f A ν φ))) ≤ 2 * Fintype.card P + 2 := by
    rw [← finrank_Idx]; exact Submodule.finrank_le _
  rw [Nat.even_sub hle] at h
  rw [← h]
  have : Even (2 * Fintype.card P + 2) := ⟨Fintype.card P + 1, by ring⟩
  simp [this]

/-! ### The kernel equations -/

lemma mulVec_u (X : Idx P → ZMod 2) (p : P) :
    (S e f A ν φ *ᵥ X) (.inl (.inl p)) = e p * X (.inl (.inl p)) +
      e p * ∑ q, e q * X (.inl (.inl q)) + ∑ q, A p q * X (.inl (.inr q)) +
        (1 + ν) * e p * X (.inr 1) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, S, add_mul,
    Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.mul_sum, mul_assoc]
  simp

lemma mulVec_v (X : Idx P → ZMod 2) (p : P) :
    (S e f A ν φ *ᵥ X) (.inl (.inr p)) = ∑ q, A q p * X (.inl (.inl q)) +
      f p * X (.inl (.inr p)) + f p * X (.inr 0) + (1 + ν) * e p * X (.inr 1) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, S, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp [add_assoc]

lemma mulVec_t (X : Idx P → ZMod 2) :
    (S e f A ν φ *ᵥ X) (.inr 0) = ∑ q, f q * X (.inl (.inr q)) + φ * X (.inr 0) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, S]
  simp

lemma mulVec_w (X : Idx P → ZMod 2) :
    (S e f A ν φ *ᵥ X) (.inr 1) = (1 + ν) * (∑ q, e q * X (.inl (.inl q)) +
      ∑ q, e q * X (.inl (.inr q))) + ν * X (.inr 1) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, S]
  simp [mul_add, Finset.mul_sum, mul_assoc]

end Monsky

end BsdB.MonskyMatrix
