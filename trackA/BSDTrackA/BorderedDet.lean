import Mathlib
import BSDTrackA.AdjWidthNR
import BsdB.FineHeight

/-!
# The bordered determinant and the fine regulator (L-28)

Assumption-free linear algebra asked for by S-67 (ticket `bsd-research/review/S-67-tickets.md` §5
item 2, the remainder of L-27; log `bsd-research/log/L.md` `L140`–).

**Bordered determinant** (`det_bordered`). For a square matrix `H` over a commutative ring and a
vector `ℓ`, `det [[H, ℓ], [ℓᵀ, 0]] = -ℓᵀ adj(H) ℓ`. No symmetry and no invertibility is needed:
the identity `det B · det H = det H · (-ℓᵀ adj(H) ℓ)` (`det_bordered_mul_det`, from
`B · [[1, -adj(H) ℓ], [0, det H]] = [[H, 0], [ℓᵀ, -ℓᵀ adj(H) ℓ]]`) is applied to the generic
matrix `charmatrix (-H) = X + H` over `R[X]`, whose determinant is monic, and then specialised at
`X = 0`.

**Fine regulator** (`fineReg_iff_det_bordered_ne_zero`, `fineReg_iff_reg0_ne_zero`). Over a field,
for `ℓ ≠ 0`, `BsdB.FineHeight.FineReg ℓ H` (the form `xᵀ H y` restricted to `ker ℓ × ker ℓ` has
trivial left radical; `[AS-61]` for the cyclotomic `p`-adic height) holds iff the bordered matrix
is nonsingular iff `Reg_0 = ℓᵀ adj(H) ℓ ≠ 0`. With `u* = adj(H) ℓ` (BKS's Bockstein regulator
element `R^Boc_ω`, F-54 M3, on paper) this is `Reg_0 = ℓᵀ u* = log_ω(u*)`, and `Reg_0 ≠ 0` implies
`u* ≠ 0`, the weaker `[AS-32]` type (`radInfKer_of_fineReg`, through
`BSDTrackA.AdjWidthNR.adjugate_mulVec_ne_zero_iff_radInfKer`). The hypothesis `ℓ ≠ 0` is needed:
`det [[H, 0], [0, 0]] = 0` always, while `FineReg 0 H ↔ det H ≠ 0` (`fineReg_zero_iff`).
Arithmetically `ℓ ≠ 0` is automatic for `r ≥ 1`. No symmetry of `H` is used.
-/

namespace BSDTrackA.BorderedDet

open Matrix

section CommRing

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- The bordered matrix `[[H, ℓ], [ℓᵀ, 0]]`. -/
def bordered (H : Matrix n n R) (ℓ : n → R) : Matrix (n ⊕ Unit) (n ⊕ Unit) R :=
  fromBlocks H (replicateCol Unit ℓ) (replicateRow Unit ℓ) 0

/-- The (scaled) Gauss step: `B · [[1, -adj(H) ℓ], [0, det H]] = [[H, 0], [ℓᵀ, -ℓᵀ adj(H) ℓ]]`. -/
theorem bordered_mul (H : Matrix n n R) (ℓ : n → R) :
    bordered H ℓ * fromBlocks (1 : Matrix n n R) (-replicateCol Unit (H.adjugate *ᵥ ℓ)) 0
        (of fun _ _ => H.det) =
      fromBlocks H 0 (replicateRow Unit ℓ) (of fun _ _ => -(ℓ ⬝ᵥ (H.adjugate *ᵥ ℓ))) := by
  have hv : H *ᵥ (H.adjugate *ᵥ ℓ) = H.det • ℓ := by
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  rw [bordered, fromBlocks_multiply]
  congr 1
  · simp
  · ext i j
    have h := congrFun hv i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    simp [Matrix.mul_apply, mulVec, dotProduct]
    linear_combination -h
  · simp
  · ext i j
    simp [Matrix.mul_apply, dotProduct, mulVec]

theorem det_bordered_mul_det (H : Matrix n n R) (ℓ : n → R) :
    (bordered H ℓ).det * H.det = H.det * -(ℓ ⬝ᵥ (H.adjugate *ᵥ ℓ)) := by
  have hN : (fromBlocks (1 : Matrix n n R) (-replicateCol Unit (H.adjugate *ᵥ ℓ)) 0
      (of fun _ _ => H.det)).det = H.det := by
    rw [det_fromBlocks_zero₂₁, det_one, one_mul, det_unique, of_apply]
  have hL := congrArg det (bordered_mul H ℓ)
  rw [det_mul, hN, det_fromBlocks_zero₁₂] at hL
  simpa using hL

/-- `charmatrix (-H)` specialises to `H` at `X = 0`. -/
theorem map_eval_zero_charmatrix_neg (H : Matrix n n R) :
    (charmatrix (-H)).map (Polynomial.eval 0) = H := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [charmatrix_apply_eq]
  · simp [charmatrix_apply_ne _ _ _ h]

/-- **Bordered determinant.** `det [[H, ℓ], [ℓᵀ, 0]] = -ℓᵀ adj(H) ℓ` over any commutative ring. -/
theorem det_bordered (H : Matrix n n R) (ℓ : n → R) :
    (bordered H ℓ).det = -(ℓ ⬝ᵥ (H.adjugate *ᵥ ℓ)) := by
  set f : Polynomial R →+* R := Polynomial.evalRingHom 0
  set H' : Matrix n n (Polynomial R) := charmatrix (-H)
  set ℓ' : n → Polynomial R := fun i => Polynomial.C (ℓ i)
  have hmon : H'.det.Monic := by
    simpa [H', Matrix.charpoly] using Matrix.charpoly_monic (-H)
  have key : (bordered H' ℓ').det = -(ℓ' ⬝ᵥ (H'.adjugate *ᵥ ℓ')) := by
    have h := det_bordered_mul_det H' ℓ'
    rw [mul_comm H'.det] at h
    have h2 : ((bordered H' ℓ').det - -(ℓ' ⬝ᵥ (H'.adjugate *ᵥ ℓ'))) * H'.det = 0 := by
      rw [sub_mul, h, sub_self]
    exact sub_eq_zero.mp (hmon.mul_left_eq_zero_iff.mp h2)
  have hH : f.mapMatrix H' = H := map_eval_zero_charmatrix_neg H
  have hℓ : (fun i => f (ℓ' i)) = ℓ := by
    ext i
    simp [f, ℓ']
  have hB : f.mapMatrix (bordered H' ℓ') = bordered H ℓ := by
    rw [← hH, ← hℓ]
    ext (i | i) (j | j) <;> simp [bordered, H']
  have hℓ' : f ∘ ℓ' = ℓ := hℓ
  have hmv : f ∘ (H'.adjugate *ᵥ ℓ') = H.adjugate *ᵥ ℓ := by
    ext i
    rw [Function.comp_apply, RingHom.map_mulVec, ← RingHom.mapMatrix_apply,
      RingHom.map_adjugate, hH, hℓ']
  have := congrArg f key
  rw [RingHom.map_det, hB, map_neg, RingHom.map_dotProduct, hℓ', hmv] at this
  exact this

/-- With `ℓ = 0` the bordered determinant always vanishes. -/
theorem det_bordered_zero (H : Matrix n n R) : (bordered H 0).det = 0 := by
  simp [det_bordered]

end CommRing

section Field

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

open BsdB.FineHeight

/-- A linear form vanishing on `ker ℓ` (`ℓ ≠ 0`) is a multiple of `ℓ`. -/
theorem exists_smul_of_ker_le {ℓ w : n → K} (hℓ : ℓ ≠ 0)
    (h : ∀ y, ℓ ⬝ᵥ y = 0 → w ⬝ᵥ y = 0) : ∃ s : K, w = s • ℓ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hℓ
  have hi' : ℓ i ≠ 0 := hi
  refine ⟨w i / ℓ i, ?_⟩
  ext j
  have hy := h (Pi.single j 1 - (ℓ j / ℓ i) • Pi.single i 1) (by
    simp only [dotProduct_sub, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
    rw [div_mul_cancel₀ _ hi', sub_self])
  simp only [dotProduct_sub, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul] at hy
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [sub_eq_zero.mp hy]
  ring

omit [DecidableEq n] in
theorem vecMul_bordered_inl (H : Matrix n n K) (ℓ : n → K) (x : n → K) (t : K) (j : n) :
    (Sum.elim x (fun _ => t) ᵥ* bordered H ℓ) (Sum.inl j) = (x ᵥ* H) j + t * ℓ j := by
  simp [bordered, vecMul, dotProduct, Fintype.sum_sum_type]

omit [DecidableEq n] in
theorem vecMul_bordered_inr (H : Matrix n n K) (ℓ : n → K) (x : n → K) (t : K) :
    (Sum.elim x (fun _ => t) ᵥ* bordered H ℓ) (Sum.inr ()) = x ⬝ᵥ ℓ := by
  simp [bordered, vecMul, dotProduct, Fintype.sum_sum_type]

omit [DecidableEq n] in
theorem pair_eq_vecMul_dotProduct (H : Matrix n n K) (x y : n → K) :
    pair H x y = (x ᵥ* H) ⬝ᵥ y := by
  rw [pair, dotProduct_mulVec]

/-- **Fine regulator = bordered determinant.** For `ℓ ≠ 0`, `FineReg ℓ H` iff
`det [[H, ℓ], [ℓᵀ, 0]] ≠ 0`. -/
theorem fineReg_iff_det_bordered_ne_zero (H : Matrix n n K) {ℓ : n → K} (hℓ : ℓ ≠ 0) :
    FineReg ℓ H ↔ (bordered H ℓ).det ≠ 0 := by
  rw [Ne, ← exists_vecMul_eq_zero_iff, not_exists]
  constructor
  · intro hF v
    rintro ⟨hv0, hv⟩
    apply hv0
    set x : n → K := fun i => v (Sum.inl i)
    set t : K := v (Sum.inr ())
    have hvx : v = Sum.elim x (fun _ => t) := by
      ext (i | i) <;> rfl
    rw [hvx] at hv ⊢
    have h1 : ∀ j, (x ᵥ* H) j + t * ℓ j = 0 := fun j => by
      rw [← vecMul_bordered_inl]; exact congrFun hv (Sum.inl j)
    have h2 : x ⬝ᵥ ℓ = 0 := by
      rw [← vecMul_bordered_inr H ℓ x t]; exact congrFun hv (Sum.inr ())
    have hxH : x ᵥ* H = -(t • ℓ) := by
      ext j; simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; linear_combination h1 j
    have hx : x = 0 := by
      refine hF x (by rw [dotProduct_comm]; exact h2) fun y hy => ?_
      rw [pair_eq_vecMul_dotProduct, hxH, neg_dotProduct, smul_dotProduct, hy, smul_zero,
        neg_zero]
    have ht : t = 0 := by
      by_contra ht
      apply hℓ
      have : t • ℓ = 0 := by rw [← neg_eq_zero, ← hxH, hx, zero_vecMul]
      exact (smul_eq_zero.mp this).resolve_left ht
    ext (i | i)
    · simp [hx]
    · simp [ht]
  · intro h x hx hy
    obtain ⟨s, hs⟩ := exists_smul_of_ker_le hℓ (w := x ᵥ* H) fun y hy' => by
      rw [← pair_eq_vecMul_dotProduct]; exact hy y hy'
    by_contra hx0
    refine h (Sum.elim x (fun _ => -s)) ⟨fun h0 => hx0 ?_, ?_⟩
    · ext i; exact congrFun h0 (Sum.inl i)
    · ext (j | j)
      · rw [vecMul_bordered_inl, hs]; simp
      · rw [vecMul_bordered_inr, dotProduct_comm]; simpa using hx

/-- **Fine regulator = `Reg_0`.** For `ℓ ≠ 0`, `FineReg ℓ H ↔ ℓᵀ adj(H) ℓ ≠ 0`. -/
theorem fineReg_iff_reg0_ne_zero (H : Matrix n n K) {ℓ : n → K} (hℓ : ℓ ≠ 0) :
    FineReg ℓ H ↔ ℓ ⬝ᵥ (H.adjugate *ᵥ ℓ) ≠ 0 := by
  rw [fineReg_iff_det_bordered_ne_zero H hℓ, det_bordered, neg_ne_zero]

/-- `Reg_0 ≠ 0` implies `u* = adj(H) ℓ ≠ 0`, i.e. the `[AS-32]` type `rad H ∩ ker ℓ = 0`. -/
theorem radInfKer_of_fineReg (H : Matrix n n K) {ℓ : n → K} (hℓ : ℓ ≠ 0) (h : FineReg ℓ H) :
    BSDTrackA.FourBits.RadInfKer H ℓ := by
  rw [← BSDTrackA.AdjWidthNR.adjugate_mulVec_ne_zero_iff_radInfKer H hℓ]
  intro h0
  rw [fineReg_iff_reg0_ne_zero H hℓ, h0, dotProduct_zero] at h
  exact h rfl

/-- The hypothesis `ℓ ≠ 0` is needed: `FineReg 0 H ↔ det H ≠ 0`, while the bordered determinant
with `ℓ = 0` is `0` (`det_bordered_zero`). -/
theorem fineReg_zero_iff (H : Matrix n n K) : FineReg 0 H ↔ H.det ≠ 0 := by
  rw [← selReg_iff_det_ne_zero]
  simp [FineReg, SelReg]

end Field

end BSDTrackA.BorderedDet
