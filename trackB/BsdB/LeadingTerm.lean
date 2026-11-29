/-
B158：Pencil の先頭係数公式（Bockstein regulator 公式の線形代数版）

A₀ を正規形 diag(1, 0)（ブロック m ⊕ r、r = dim ker A₀）にとり、A₁ をブロック
[[a, b], [c, d]] に分ける。d : ker A₀ → coker A₀ が Bockstein（高さの対の類似）である。
このとき
  det(A₀ + X A₁) = X^r · Q(X)、 Q(0) = det d。
したがって
  * ord_{X=0} ≥ r（ランク ≤ 位数）、
  * ord = r ⇔ det d ≠ 0（Capstone）、
  * X^r の係数（先頭係数）= det d（BSD の L^{(r)}/r! = Reg × … の形）。
-/
import BsdB.Pencil
import Mathlib.LinearAlgebra.Matrix.SchurComplement

open Polynomial Matrix

namespace BsdB.LeadingTerm

variable {K : Type*} [Field K] {m r : Type*} [Fintype m] [Fintype r] [DecidableEq m]
  [DecidableEq r]

/-- 正規形の Pencil：A₀ = diag(1, 0)、A₁ = [[a, b], [c, d]]。 -/
noncomputable def normPencil (a : Matrix m m K) (b : Matrix m r K) (c : Matrix r m K)
    (d : Matrix r r K) : Matrix (m ⊕ r) (m ⊕ r) K[X] :=
  fromBlocks (1 + (X : K[X]) • a.map C) ((X : K[X]) • b.map C) ((X : K[X]) • c.map C)
    ((X : K[X]) • d.map C)

/-- X を核の列から括り出した行列。 -/
noncomputable def reduced (a : Matrix m m K) (b : Matrix m r K) (c : Matrix r m K)
    (d : Matrix r r K) : Matrix (m ⊕ r) (m ⊕ r) K[X] :=
  fromBlocks (1 + (X : K[X]) • a.map C) (b.map C) ((X : K[X]) • c.map C) (d.map C)

theorem det_normPencil (a : Matrix m m K) (b : Matrix m r K) (c : Matrix r m K)
    (d : Matrix r r K) :
    (normPencil a b c d).det = (reduced a b c d).det * X ^ Fintype.card r := by
  have h := BsdB.Pencil.det_eq_mul_X_pow (normPencil a b c d) (reduced a b c d)
    (Finset.univ.map Function.Embedding.inr) ?_
  · rw [h, Finset.card_map, Finset.card_univ]
  · intro i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [normPencil, reduced]

theorem eval_det_reduced (a : Matrix m m K) (b : Matrix m r K) (c : Matrix r m K)
    (d : Matrix r r K) : ((reduced a b c d).det).eval 0 = d.det := by
  have : ((reduced a b c d).det).eval 0 = ((reduced a b c d).map (Polynomial.eval 0)).det := by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]; rfl
  have hmap : (reduced a b c d).map (Polynomial.eval 0) = fromBlocks 1 b 0 d := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [reduced, Matrix.one_apply]; split_ifs <;> simp
  rw [this, hmap, det_fromBlocks_zero₂₁, det_one, one_mul]

/-- **先頭係数公式**：det(A₀ + X A₁) = X^r · Q(X)、Q(0) = det(Bockstein)。 -/
theorem leading_term (a : Matrix m m K) (b : Matrix m r K) (c : Matrix r m K)
    (d : Matrix r r K) :
    ∃ Q : K[X], (normPencil a b c d).det = Q * X ^ Fintype.card r ∧ Q.eval 0 = d.det :=
  ⟨_, det_normPencil a b c d, eval_det_reduced a b c d⟩

/-- X^r の係数は det(Bockstein)。 -/
theorem coeff_card_eq_det (a : Matrix m m K) (b : Matrix m r K) (c : Matrix r m K)
    (d : Matrix r r K) :
    ((normPencil a b c d).det).coeff (Fintype.card r) = d.det := by
  have h := coeff_mul_X_pow (reduced a b c d).det (Fintype.card r) 0
  rw [zero_add] at h
  rw [det_normPencil, h, coeff_zero_eq_eval_zero, eval_det_reduced]

/-- 位数 ≥ r。 -/
theorem X_pow_dvd (a : Matrix m m K) (b : Matrix m r K) (c : Matrix r m K)
    (d : Matrix r r K) : X ^ Fintype.card r ∣ (normPencil a b c d).det :=
  ⟨_, by rw [det_normPencil, mul_comm]⟩

/-- 位数 = r ⇔ det(Bockstein) ≠ 0。 -/
theorem X_pow_succ_dvd_iff (a : Matrix m m K) (b : Matrix m r K) (c : Matrix r m K)
    (d : Matrix r r K) :
    X ^ (Fintype.card r + 1) ∣ (normPencil a b c d).det ↔ d.det = 0 := by
  rw [det_normPencil, pow_succ, mul_comm (reduced a b c d).det,
    mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero), X_dvd_iff, coeff_zero_eq_eval_zero,
    eval_det_reduced]

/-- 位数はちょうど r（det d ≠ 0 のとき）。 -/
theorem rootMultiplicity_eq (a : Matrix m m K) (b : Matrix m r K) (c : Matrix r m K)
    (d : Matrix r r K) (hd : d.det ≠ 0) :
    (normPencil a b c d).det.rootMultiplicity 0 = Fintype.card r := by
  have hne : (normPencil a b c d).det ≠ 0 := by
    intro h0
    have := coeff_card_eq_det a b c d
    rw [h0, coeff_zero] at this
    exact hd this.symm
  apply le_antisymm
  · by_contra hlt'
    have hlt := not_le.mp hlt'
    have h1 : X ^ (Fintype.card r + 1) ∣ (normPencil a b c d).det := by
      have := (le_rootMultiplicity_iff hne).1 (Nat.succ_le_of_lt hlt)
      simpa [map_zero, sub_zero] using this
    exact hd ((X_pow_succ_dvd_iff a b c d).1 h1)
  · exact (le_rootMultiplicity_iff hne).2 (by simpa using X_pow_dvd a b c d)

end BsdB.LeadingTerm
