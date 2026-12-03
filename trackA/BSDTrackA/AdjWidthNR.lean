import Mathlib
import BSDTrackA.FourBits

/-!
# The adjugate of the height, the width lemma and lemma NR₂ (L-27)

Assumption-free linear algebra asked for by S-65 (ticket `bsd-research/review/S-65-tickets.md` §5,
log `bsd-research/log/L.md` `L130`–). Nothing here is a statement about a curve, a height or an
`L`-function; the dictionary to the arithmetic objects is on paper (F-54, X-32, B-56).

**1. The adjugate (F-54 N1).** For a square matrix `H` over a field and `ℓ ≠ 0`,
`adj(H) ℓ = 0 ↔ ¬ RadInfKer H ℓ` (`adjugate_mulVec_eq_zero_iff_not_radInfKer`), i.e.
`adj(H) ℓ ≠ 0 ↔ rad H ∩ ker ℓ = 0` (`adjugate_mulVec_ne_zero_iff_radInfKer`), with `rad H` the
left radical (no symmetry needed). With `H = X - ℓ cᵀ` this is Leopoldt_G `[AS-32]`
(`adjugate_mulVec_ne_zero_iff_linearIndependent`, via `FourBits.linearIndependent_iff_radInfKer`).
Dictionary (F-54 M3, BKS arXiv:1910.07404 Thm 5.6 and Lemma 5.9): `adj(H) ℓ = u* = R^Boc_ω`, so
`R^Boc_ω ≠ 0 ↔ [AS-32]` when `ℓ ≠ 0`. The hypothesis `ℓ ≠ 0` is needed (`radInfKer_zero_iff`:
for `ℓ = 0` the right side is `det H ≠ 0`, the left side always holds); arithmetically `ℓ ≠ 0` is
automatic for `r ≥ 1`. The proof uses Cramer's rule: `(adj(H) ℓ)_i = det (H with column i := ℓ)`.

**2. The width lemma (X-32).** For a `ℤ`-graded family `V_i` of finite-dimensional spaces with
support in a finite set `S`, the graded maps of degree `s`, `Hom^s = Π_{i ∈ S} Hom(V_i, V_{i+s})`
(`DegMap`), have dimension `Σ_{i ∈ S} d_i d_{i+s}` (`finrank_degMap`). So the image of any linear
action of degree `s` (Hecke-equivariant or not) has dimension at most this width
(`finrank_range_le_widthSum`), a space acting faithfully has dimension at most the width
(`le_widthSum_of_injective`), and if the width is `0` every degree-`s` map is `0`
(`degMap_eq_zero_of_widthSum_eq_zero`; X-32: the Gritsenko lift of `E/ℚ`, coherent `H⁰` only).

**3. Lemma NR₂ (B-56 §2, normal form).** Let `R = F[ε_σ]` (`MvPolynomial σ F`, any number of
variables) and `N = diag(I, 0) + Σ_i ε_i N_i` with constant `N_i`, block sizes `k` and
`g = dim ker N_0`. Then every homogeneous component of `det N` of degree `< g` vanishes and the
degree-`g` component is `Q = det (Σ_i ε_i D_i)`, `D_i` the compression (the lower right `g × g`
block) of `N_i` (`lemmaNR₂`). More generally for `[[1 + A, B], [C, D]]` with linear entries
(`homogeneousComponent_det_fromBlocks`). So `det N ∈ 𝔪^g` and `det N ≡ Q mod 𝔪^{g+1}`; the proof
rescales `ε ↦ t ε` (`rescale`, `coeff_rescale`: the `t^j`-coefficient is the degree-`j` component)
and reuses the one-variable factorisation of lemma NR (L-26). This is B-56 §2 item 2 with the unit
equal to `1` in the normal form; a general `N_0` is brought to `diag(I, 0)` by constant invertible
matrices (which multiply `det` by a unit of `F`). The quotient by `I ⊂ 𝔪²` (Artin coefficients)
is not formalised.
-/

open Matrix Module
open BSDTrackA.FourBits (RadInfKer)

namespace BSDTrackA.AdjWidthNR

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

/-! ## 1. The adjugate and the `AS-32` type (F-54 N1) -/
section Adj

variable [DecidableEq ι]

/-- `bᵀ` times `H` with column `i` replaced by `ℓ`. -/
theorem vecMul_updateCol_apply (H : Matrix ι ι K) (ℓ b : ι → K) (i j : ι) :
    (b ᵥ* H.updateCol i ℓ) j = if j = i then b ⬝ᵥ ℓ else (b ᵥ* H) j := by
  by_cases hj : j = i
  · subst hj
    simp [vecMul, dotProduct]
  · simp [vecMul, dotProduct, hj]

/-- If `rad H ∩ ker ℓ ≠ 0` then `adj(H) ℓ = 0` (every Cramer determinant vanishes). -/
theorem adjugate_mulVec_eq_zero_of_not_radInfKer (H : Matrix ι ι K) (ℓ : ι → K)
    (h : ¬ RadInfKer H ℓ) : H.adjugate *ᵥ ℓ = 0 := by
  simp only [RadInfKer, not_forall] at h
  obtain ⟨b, hbH, hbℓ, hb⟩ := h
  rw [← cramer_eq_adjugate_mulVec]
  funext i
  rw [cramer_apply, Pi.zero_apply]
  refine exists_vecMul_eq_zero_iff.mp ⟨b, hb, ?_⟩
  funext j
  rw [vecMul_updateCol_apply]
  split_ifs
  · simp [hbℓ]
  · simp [hbH]

/-- If `ℓ ≠ 0` and `adj(H) ℓ = 0` then `rad H ∩ ker ℓ ≠ 0`. Otherwise each vanishing Cramer
determinant gives `b_i ⊥ ℓ` with `b_iᵀ H` a nonzero multiple of `e_i`; these rows form a left
inverse `B` of `H` with `B ℓ = 0`, forcing `ℓ = 0`. -/
theorem not_radInfKer_of_adjugate_mulVec_eq_zero (H : Matrix ι ι K) {ℓ : ι → K} (hℓ : ℓ ≠ 0)
    (h : H.adjugate *ᵥ ℓ = 0) : ¬ RadInfKer H ℓ := by
  intro hR
  have hdet : ∀ i, (H.updateCol i ℓ).det = 0 := fun i => by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec, h, Pi.zero_apply]
  choose b hb0 hb using fun i => exists_vecMul_eq_zero_iff.mpr (hdet i)
  have hbℓ : ∀ i, b i ⬝ᵥ ℓ = 0 := fun i => by
    simpa [vecMul_updateCol_apply] using congrFun (hb i) i
  have hbH : ∀ i j, j ≠ i → (b i ᵥ* H) j = 0 := fun i j hj => by
    simpa [vecMul_updateCol_apply, hj] using congrFun (hb i) j
  have hc : ∀ i, (b i ᵥ* H) i ≠ 0 := by
    intro i hi
    refine hb0 i (hR (b i) ?_ (hbℓ i))
    funext j
    by_cases hj : j = i
    · subst hj
      simpa using hi
    · simpa using hbH i j hj
  let B : Matrix ι ι K := of fun i => ((b i ᵥ* H) i)⁻¹ • b i
  have hBH : B * H = 1 := by
    ext i j
    have : (B * H) i j = ((b i ᵥ* H) i)⁻¹ * (b i ᵥ* H) j := by
      rw [Matrix.mul_apply]
      simp only [B, of_apply, Pi.smul_apply, smul_eq_mul, vecMul, dotProduct,
        Finset.mul_sum, mul_assoc]
    rw [this, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp [hc i]
    · simp [hbH i j (Ne.symm hij), hij]
  have hBℓ : B *ᵥ ℓ = 0 := by
    funext i
    have : (B *ᵥ ℓ) i = ((b i ᵥ* H) i)⁻¹ * (b i ⬝ᵥ ℓ) := by
      simp only [B, mulVec, of_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Finset.mul_sum,
        mul_assoc]
    rw [this, hbℓ i, mul_zero, Pi.zero_apply]
  have hHB : H * B = 1 := mul_eq_one_comm.mp hBH
  apply hℓ
  rw [← one_mulVec ℓ, ← hHB, ← mulVec_mulVec, hBℓ, mulVec_zero]

/-- **F-54 N1.** For `ℓ ≠ 0`: `adj(H) ℓ = 0 ↔ rad H ∩ ker ℓ ≠ 0`. -/
theorem adjugate_mulVec_eq_zero_iff_not_radInfKer (H : Matrix ι ι K) {ℓ : ι → K} (hℓ : ℓ ≠ 0) :
    H.adjugate *ᵥ ℓ = 0 ↔ ¬ RadInfKer H ℓ :=
  ⟨not_radInfKer_of_adjugate_mulVec_eq_zero H hℓ, adjugate_mulVec_eq_zero_of_not_radInfKer H ℓ⟩

/-- **`R^Boc_ω ≠ 0 ↔ AS-32` type** (F-54 N1, with `R^Boc_ω = adj(H) ℓ`, BKS Thm 5.6). -/
theorem adjugate_mulVec_ne_zero_iff_radInfKer (H : Matrix ι ι K) {ℓ : ι → K} (hℓ : ℓ ≠ 0) :
    H.adjugate *ᵥ ℓ ≠ 0 ↔ RadInfKer H ℓ := by
  rw [ne_eq, adjugate_mulVec_eq_zero_iff_not_radInfKer H hℓ, not_not]

/-- The hypothesis `ℓ ≠ 0` cannot be dropped: for `ℓ = 0` the `AS-32` type is `det H ≠ 0`,
while `adj(H) 0 = 0` always. -/
theorem radInfKer_zero_iff (H : Matrix ι ι K) : RadInfKer H 0 ↔ H.det ≠ 0 := by
  rw [ne_eq, ← exists_vecMul_eq_zero_iff]
  simp only [RadInfKer, dotProduct_zero, forall_const, not_exists, not_and]
  constructor
  · intro h b hb hbH
    exact hb (h b hbH)
  · intro h b hbH
    by_contra hb
    exact h b hb hbH

/-- **Leopoldt_G `[AS-32]` as `adj(h) ℓ ≠ 0`** for the height `h = X - ℓ cᵀ` in any splitting `c`
(`ℓ ≠ 0`). -/
theorem adjugate_mulVec_ne_zero_iff_linearIndependent {ℓ : ι → K} (hℓ : ℓ ≠ 0) (c : ι → K)
    (X : Matrix ι ι K) :
    (X - vecMulVec ℓ c).adjugate *ᵥ ℓ ≠ 0 ↔ LinearIndependent K (fun i => (ℓ i, X i)) := by
  rw [adjugate_mulVec_ne_zero_iff_radInfKer _ hℓ, FourBits.linearIndependent_iff_radInfKer ℓ c X]

end Adj

/-! ## 2. The width lemma (X-32) -/
section Width

variable (K) (V : ℤ → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  [∀ i, FiniteDimensional K (V i)]

/-- Graded maps of degree `s` on a `ℤ`-graded family supported in `S`:
`Hom^s(V, V) = Π_{i ∈ S} Hom(V_i, V_{i+s})`. -/
abbrev DegMap (S : Finset ℤ) (s : ℤ) : Type _ := ∀ i : S, V i →ₗ[K] V (i + s)

/-- **Lemma width** (X-32): `dim Hom^s = Σ_{i ∈ S} d_i d_{i+s}`. -/
theorem finrank_degMap (S : Finset ℤ) (s : ℤ) :
    finrank K (DegMap K V S s) = ∑ i ∈ S, finrank K (V i) * finrank K (V (i + s)) := by
  rw [Module.finrank_pi_fintype]
  simp_rw [Module.finrank_linearMap]
  exact Finset.sum_coe_sort S (fun i => finrank K (V i) * finrank K (V (i + s)))

/-- The image of any linear action of degree `s` has dimension at most the width. -/
theorem finrank_range_le_widthSum {S : Finset ℤ} {s : ℤ} {M : Type*} [AddCommGroup M] [Module K M]
    (φ : M →ₗ[K] DegMap K V S s) :
    finrank K (LinearMap.range φ) ≤ ∑ i ∈ S, finrank K (V i) * finrank K (V (i + s)) :=
  (Submodule.finrank_le _).trans_eq (finrank_degMap K V S s)

/-- A space acting faithfully in degree `s` has dimension at most the width. -/
theorem le_widthSum_of_injective {S : Finset ℤ} {s : ℤ} {M : Type*} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (φ : M →ₗ[K] DegMap K V S s) (hφ : Function.Injective φ) :
    finrank K M ≤ ∑ i ∈ S, finrank K (V i) * finrank K (V (i + s)) :=
  (LinearMap.finrank_le_finrank_of_injective hφ).trans_eq (finrank_degMap K V S s)

/-- Width `0`: every map of degree `s` is zero. -/
theorem degMap_eq_zero_of_widthSum_eq_zero {S : Finset ℤ} {s : ℤ}
    (h : ∑ i ∈ S, finrank K (V i) * finrank K (V (i + s)) = 0) (f : DegMap K V S s) : f = 0 := by
  have : finrank K (DegMap K V S s) = 0 := (finrank_degMap K V S s).trans h
  exact (Module.finrank_zero_iff.mp this).elim f 0

end Width

/-! ## 3. Lemma NR₂ (B-56 §2) -/
section NR2

open MvPolynomial (homogeneousComponent IsHomogeneous eval₂Hom)

set_option hygiene false in
/-- The constants `F → F[ε_σ]`. -/
local notation "Cσ" => (MvPolynomial.C : F →+* MvPolynomial σ F)

set_option hygiene false in
/-- The variables `ε_i ∈ F[ε_σ]`. -/
local notation "Xσ" => (MvPolynomial.X : σ → MvPolynomial σ F)

variable {F : Type*} [CommRing F] {σ : Type*} {k g : Type*} [Fintype k] [DecidableEq k] [Fintype g]
  [DecidableEq g]

/-- The rescaling `ε_i ↦ t ε_i`, `F[ε] → F[ε][t]`. -/
noncomputable def rescale : MvPolynomial σ F →+* Polynomial (MvPolynomial σ F) :=
  eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X)

/-- A homogeneous polynomial of degree `n` rescales to `p · t^n`. -/
theorem rescale_of_isHomogeneous {p : MvPolynomial σ F} {n : ℕ} (hp : p.IsHomogeneous n) :
    rescale p = Polynomial.C p * Polynomial.X ^ n := by
  conv_rhs => rw [p.as_sum]
  rw [rescale, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [MvPolynomial.monomial_eq, Finsupp.prod, map_mul, map_prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_pow,
    RingHom.coe_comp, Function.comp_apply]
  rw [← hp.degree_eq_sum_deg_support hd]
  ring

/-- The `t^j`-coefficient of the rescaled polynomial is its degree-`j` component. -/
theorem coeff_rescale (p : MvPolynomial σ F) (j : ℕ) :
    (rescale p).coeff j = homogeneousComponent j p := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p]
  rw [map_sum]
  simp_rw [rescale_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous _ p),
    Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hj
  · rfl
  · rw [MvPolynomial.homogeneousComponent_eq_zero]
    simpa [Nat.lt_succ_iff] using hj

/-- Factor `t` out of the last `g` rows (lemma NR of L-26 over any commutative ring). -/
theorem det_fromBlocks_X {R : Type*} [CommRing R] (A : Matrix k k (Polynomial R))
    (B : Matrix k g (Polynomial R)) (C : Matrix g k (Polynomial R))
    (D : Matrix g g (Polynomial R)) :
    (fromBlocks (1 + (Polynomial.X : Polynomial R) • A) ((Polynomial.X : Polynomial R) • B)
        ((Polynomial.X : Polynomial R) • C) ((Polynomial.X : Polynomial R) • D)).det =
      Polynomial.X ^ Fintype.card g *
        (fromBlocks (1 + (Polynomial.X : Polynomial R) • A) ((Polynomial.X : Polynomial R) • B)
          C D).det := by
  have : fromBlocks (1 + (Polynomial.X : Polynomial R) • A) ((Polynomial.X : Polynomial R) • B)
        ((Polynomial.X : Polynomial R) • C) ((Polynomial.X : Polynomial R) • D) =
      fromBlocks 1 0 0 ((Polynomial.X : Polynomial R) • (1 : Matrix g g (Polynomial R))) *
        fromBlocks (1 + (Polynomial.X : Polynomial R) • A) ((Polynomial.X : Polynomial R) • B)
          C D := by
    rw [fromBlocks_multiply]
    simp
  rw [this, det_mul, det_fromBlocks_zero₂₁, det_one, one_mul, det_smul, det_one, mul_one]

/-- At `t = 0` the cofactor is `det D`. -/
theorem eval_det_fromBlocks_X {R : Type*} [CommRing R] (A : Matrix k k (Polynomial R))
    (B : Matrix k g (Polynomial R)) (C : Matrix g k R) (D : Matrix g g R) :
    ((fromBlocks (1 + (Polynomial.X : Polynomial R) • A) ((Polynomial.X : Polynomial R) • B)
        (C.map Polynomial.C) (D.map Polynomial.C)).det).eval 0 = D.det := by
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply, fromBlocks_map]
  have h1 : (1 + (Polynomial.X : Polynomial R) • A).map (Polynomial.evalRingHom 0) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  have h2 : ((Polynomial.X : Polynomial R) • B).map (Polynomial.evalRingHom 0) = 0 := by
    ext i j
    simp
  have h3 : (C.map Polynomial.C).map (Polynomial.evalRingHom 0) = C := by
    ext i j
    simp
  have h4 : (D.map Polynomial.C).map (Polynomial.evalRingHom 0) = D := by
    ext i j
    simp
  rw [h1, h2, h3, h4, det_fromBlocks_zero₁₂, det_one, one_mul]

/-- A matrix of linear forms rescales to `t` times itself. -/
theorem rescale_map {m n : Type*} (A : Matrix m n (MvPolynomial σ F))
    (hA : ∀ i j, (A i j).IsHomogeneous 1) :
    A.map rescale = (Polynomial.X : Polynomial (MvPolynomial σ F)) • A.map Polynomial.C := by
  refine Matrix.ext fun i j => ?_
  rw [map_apply, Matrix.smul_apply, map_apply, rescale_of_isHomogeneous (hA i j), pow_one,
    smul_eq_mul, mul_comm]

/-- **Lemma NR₂, block form.** For `N = [[1 + A, B], [C, D]]` with linear entries: the components
of `det N` of degree `< g` vanish and the degree-`g` component is `det D`. -/
theorem homogeneousComponent_det_fromBlocks (A : Matrix k k (MvPolynomial σ F))
    (B : Matrix k g (MvPolynomial σ F)) (C : Matrix g k (MvPolynomial σ F))
    (D : Matrix g g (MvPolynomial σ F)) (hA : ∀ i j, (A i j).IsHomogeneous 1)
    (hB : ∀ i j, (B i j).IsHomogeneous 1) (hC : ∀ i j, (C i j).IsHomogeneous 1)
    (hD : ∀ i j, (D i j).IsHomogeneous 1) :
    (∀ j < Fintype.card g, homogeneousComponent j (fromBlocks (1 + A) B C D).det = 0) ∧
      homogeneousComponent (Fintype.card g) (fromBlocks (1 + A) B C D).det = D.det := by
  have key : rescale (fromBlocks (1 + A) B C D).det =
      Polynomial.X ^ Fintype.card g *
        (fromBlocks (1 + (Polynomial.X : Polynomial (MvPolynomial σ F)) • A.map Polynomial.C)
          ((Polynomial.X : Polynomial (MvPolynomial σ F)) • B.map Polynomial.C)
          (C.map Polynomial.C) (D.map Polynomial.C)).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, fromBlocks_map,
      Matrix.map_add _ (map_add rescale),
      Matrix.map_one _ (map_zero rescale) (map_one rescale), rescale_map A hA, rescale_map B hB,
      rescale_map C hC, rescale_map D hD, det_fromBlocks_X]
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [← coeff_rescale, key, Polynomial.coeff_X_pow_mul']
    split_ifs with h
    · omega
    · rfl
  · rw [← coeff_rescale, key, Polynomial.coeff_X_pow_mul']
    simp only [le_refl, ↓reduceIte, Nat.sub_self]
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_det_fromBlocks_X]

/-- The entries of `Σ_i ε_i N_i` (constant `N_i`) are linear forms. -/
theorem isHomogeneous_sum_X_smul {m n : Type*} [Fintype σ] (M : σ → Matrix m n F) (a : m) (b : n) :
    ((∑ i, Xσ i • (M i).map Cσ) a b).IsHomogeneous 1 := by
  rw [Matrix.sum_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
  rw [Matrix.smul_apply, map_apply, smul_eq_mul, mul_comm]
  exact MvPolynomial.isHomogeneous_C_mul_X _ _

/-- **Lemma NR₂** (B-56 §2, normal form `N_0 = diag(I, 0)`, any number of variables):
`det (N_0 + Σ_i ε_i N_i) ∈ 𝔪^g` and its degree-`g` component is `Q = det (Σ_i ε_i D_i)`, `D_i` the
compression (lower right block) of `N_i`. -/
theorem lemmaNR₂ [Fintype σ] (N : σ → Matrix (k ⊕ g) (k ⊕ g) F) :
    (∀ j < Fintype.card g, homogeneousComponent j
        ((fromBlocks 1 0 0 0 + ∑ i, Xσ i •
          (N i).map Cσ).det) = 0) ∧
      homogeneousComponent (Fintype.card g)
        ((fromBlocks 1 0 0 0 + ∑ i, Xσ i •
          (N i).map Cσ).det) =
        (∑ i, Xσ i • (N i).toBlocks₂₂.map Cσ).det := by
  have hN : (fromBlocks 1 0 0 0 + ∑ i, Xσ i •
        (N i).map Cσ) =
      fromBlocks (1 + ∑ i, Xσ i • (N i).toBlocks₁₁.map Cσ)
        (∑ i, Xσ i • (N i).toBlocks₁₂.map Cσ)
        (∑ i, Xσ i • (N i).toBlocks₂₁.map Cσ)
        (∑ i, Xσ i • (N i).toBlocks₂₂.map Cσ) := by
    ext (a | a) (b | b) <;> simp [Matrix.sum_apply, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]
  rw [hN]
  exact homogeneousComponent_det_fromBlocks _ _ _ _ (isHomogeneous_sum_X_smul _)
    (isHomogeneous_sum_X_smul _) (isHomogeneous_sum_X_smul _) (isHomogeneous_sum_X_smul _)

end NR2

end BSDTrackA.AdjWidthNR
