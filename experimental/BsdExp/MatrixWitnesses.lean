import Mathlib
import BsdExp.Conjectures
import BsdExp.MCCG
import BsdExp.MCCG5
import BsdExp.MCCG4Direct

/-!
# Satisfiability witnesses for the matrix hypotheses (L-20)

Campaign L-20 (review `bsd-research/review/L-20-imc-matrix.md`, log `L90`–), items (3) and (4):
the matrix-type hypotheses of `BsdExp.MCCG`, `BsdExp.MCCG5` and `BsdExp.MCCG4Direct` are stated
over an abstract field `K` of characteristic `0` (standing for `ℚ_p`). L-19 gave witnesses for the
Selmer/Iwasawa hypotheses (`BsdExp.Witnesses`); this file does the same for

* `[AS-37]` Brumer_G **together with** the symmetry of heights `(X - ℓ cᵀ)ᵀ = X - ℓ cᵀ`, the two
  hypotheses of `BsdExp.MCCG5.not_mccG_five` and `BsdExp.MCCG.not_mccG_three_fin`: they hold at the
  same time in `K = ℚ(t)` for every `r` (`brumerG_symm_satisfiable`), so those no-go theorems are
  not vacuous (`not_mccG_five_world`, `not_mccG_three_world`);
* `[AS-43]` only the forced relation `Pf(X - Xᵀ)`: it holds for the generic point of the
  hypersurface `Pf = 0`, `K = Frac(ℚ[x_ij]/(Pf))` (`forcedRelationsPf4_satisfiable`). The key
  input is that `Pf(X - Xᵀ)` is a prime element of `ℚ[x_ij]` (`prime_pfAntisymm4`), proved with
  Mathlib's `MvPolynomial.irreducible_mul_X_add` (F-34 n3).

These are statements about abstract fields; they say nothing about the actual `p`-adic
logarithms, for which `[AS-37]` (proved on paper in A-41 for non-CM `E`) and `[AS-43]` (open)
keep their status in the ledger.
-/

open Matrix

namespace BsdExp.MatrixWitnesses

/-! ### Brumer_G and the symmetry of heights in `ℚ(t)` -/

section Brumer

open Polynomial

variable (r : ℕ)

/-- The polynomials of the model: `ℓ_i = t^i`, and
`X_ij = t^(r + r·min(i,j) + max(i,j)) + t^i · t^(r² + r + r j)` (a symmetric part plus `ℓ_i c_j`
with `c_j = t^(r² + r + r j)`). -/
noncomputable def polyW : Fin r ⊕ (Fin r × Fin r) → ℚ[X]
  | .inl i => X ^ (i : ℕ)
  | .inr (i, j) => X ^ (r + r * min (i : ℕ) j + max (i : ℕ) j) +
      X ^ (i : ℕ) * X ^ (r * r + r + r * (j : ℕ))

/-- The private exponent of each polynomial of the model. -/
def expW : Fin r ⊕ (Fin r × Fin r) → ℕ
  | .inl i => (i : ℕ)
  | .inr (i, j) => (i : ℕ) + (r * r + r + r * (j : ℕ))

theorem pair_inj {r i j i' j' : ℕ} (hi : i < r) (hi' : i' < r) (h : r * j + i = r * j' + i') :
    i = i' ∧ j = j' := by
  have hj : j = j' := by
    rcases lt_trichotomy j j' with hlt | heq | hgt
    · have h1 : r * (j + 1) ≤ r * j' := Nat.mul_le_mul (le_refl r) (by omega)
      rw [mul_add, mul_one] at h1
      omega
    · exact heq
    · have h1 : r * (j' + 1) ≤ r * j := Nat.mul_le_mul (le_refl r) (by omega)
      rw [mul_add, mul_one] at h1
      omega
  subst hj
  exact ⟨by omega, rfl⟩

/-- Each polynomial of the model has coefficient `1` at its own private exponent and `0` at the
private exponents of the others. -/
theorem coeff_polyW (a b : Fin r ⊕ (Fin r × Fin r)) :
    (polyW r b).coeff (expW r a) = if b = a then 1 else 0 := by
  rcases a with i | ⟨i, j⟩ <;> rcases b with i' | ⟨i', j'⟩
  · simp only [polyW, expW, coeff_X_pow]
    by_cases h : i' = i
    · subst h
      simp
    · have h1 : ¬ ((i : ℕ) = i') := fun h' => h (Fin.ext h'.symm)
      have h2 : ¬ ((Sum.inl i' : Fin r ⊕ (Fin r × Fin r)) = Sum.inl i) :=
        fun h' => h (Sum.inl_injective h')
      rw [if_neg h1, if_neg h2]
  · have hi := i.isLt
    simp only [polyW, expW, ← pow_add, coeff_add, coeff_X_pow, reduceCtorEq, reduceIte]
    rw [if_neg, if_neg, add_zero] <;> omega
  · have hi' := i'.isLt
    simp only [polyW, expW, coeff_X_pow, reduceCtorEq, reduceIte]
    rw [if_neg]
    omega
  · have hi := i.isLt
    have hi' := i'.isLt
    have hj' := j'.isLt
    have hmin : r * min (i' : ℕ) j' + r ≤ r * r := by
      have h1 : r * (min (i' : ℕ) j' + 1) ≤ r * r :=
        Nat.mul_le_mul (le_refl r) (by have := min_le_right (i' : ℕ) j'; omega)
      rw [mul_add, mul_one] at h1
      exact h1
    have hmax : max (i' : ℕ) j' < r := max_lt hi' hj'
    simp only [polyW, expW, ← pow_add, coeff_add, coeff_X_pow]
    have h0 : ¬ ((i : ℕ) + (r * r + r + r * (j : ℕ)) = r + r * min (i' : ℕ) j' + max (i' : ℕ) j') := by
      omega
    rw [if_neg h0, zero_add]
    by_cases h : (i', j') = (i, j)
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    · have h1 : ¬ ((Sum.inr (i', j') : Fin r ⊕ (Fin r × Fin r)) = Sum.inr (i, j)) :=
        fun h' => h (Sum.inr_injective h')
      have h2 : ¬ ((i : ℕ) + (r * r + r + r * (j : ℕ)) = i' + (r * r + r + r * (j' : ℕ))) := by
        intro h'
        have h3 : r * (j : ℕ) + i = r * j' + i' := by omega
        obtain ⟨e1, e2⟩ := pair_inj hi hi' h3
        exact h (Prod.ext (Fin.ext e1.symm) (Fin.ext e2.symm))
      rw [if_neg h2, if_neg h1]

/-- The polynomials of the model are `ℚ`-linearly independent. -/
theorem linearIndependent_polyW : LinearIndependent ℚ (polyW r) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have h := congrArg (fun P : ℚ[X] => P.coeff (expW r a)) hg
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul, coeff_polyW, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Polynomial.coeff_zero] at h
  simpa using h

variable {K : Type*} [Field K] [CharZero K] (φ : ℚ[X] →+* K)

/-- `ℓ_i = φ(t^i)`. -/
noncomputable def ellW (i : Fin r) : K := φ (X ^ (i : ℕ))

/-- `c_j = φ(t^(r² + r + r j))`. -/
noncomputable def cW (j : Fin r) : K := φ (X ^ (r * r + r + r * (j : ℕ)))

/-- `X_ij = φ(polyW (i, j))`. -/
noncomputable def matW : Matrix (Fin r) (Fin r) K := fun i j => φ (polyW r (.inr (i, j)))

/-- The symmetry of heights holds in the model: `X - ℓ cᵀ` is the symmetric matrix
`φ(t^(r + r·min + max))`. -/
theorem symm_W : (matW r φ - vecMulVec (ellW r φ) (cW r φ))ᵀ =
    matW r φ - vecMulVec (ellW r φ) (cW r φ) := by
  ext i j
  show matW r φ j i - ellW r φ j * cW r φ i = matW r φ i j - ellW r φ i * cW r φ j
  simp only [matW, ellW, cW, polyW, map_add, map_mul, add_sub_cancel_right]
  rw [min_comm, max_comm]

/-- Brumer_G holds in the model whenever `φ : ℚ[t] → K` is injective. -/
theorem brumerG_W (hφ : Function.Injective φ) : Conj.BrumerG (ellW r φ) (matW r φ) := by
  have h := (linearIndependent_polyW r).map' ((φ : ℚ[X] →+ K).toRatLinearMap)
    (LinearMap.ker_eq_bot.2 hφ)
  unfold Conj.BrumerG
  convert h using 1
  funext a
  rcases a with i | ⟨i, j⟩ <;> rfl

end Brumer

/-- **Satisfiability of `[AS-37]` with the symmetry of heights** (L-20). For every `r` there are
a field `K` of characteristic `0` and `ℓ, c, X` with `(X - ℓ cᵀ)ᵀ = X - ℓ cᵀ` and the `r(r+1)`
coordinates `ℓ_i, X_ij` linearly independent over `ℚ`: take `K = ℚ(t)`. -/
theorem brumerG_symm_satisfiable (r : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (ℓ c : Fin r → K)
      (X : Matrix (Fin r) (Fin r) K),
      (X - vecMulVec ℓ c)ᵀ = X - vecMulVec ℓ c ∧ Conj.BrumerG ℓ X :=
  ⟨RatFunc ℚ, inferInstance, inferInstance, ellW r (algebraMap (Polynomial ℚ) (RatFunc ℚ)),
    cW r (algebraMap (Polynomial ℚ) (RatFunc ℚ)), matW r (algebraMap (Polynomial ℚ) (RatFunc ℚ)),
    symm_W r _, brumerG_W r _ (RatFunc.algebraMap_injective ℚ)⟩

/-- In the `ℚ(t)` model with `r = 5`, `MCC_G(5)` fails: both hypotheses of A-46 theorem 2
(`BsdExp.MCCG5.not_mccG_five`) hold there, so that theorem is not vacuous. -/
theorem not_mccG_five_world :
    ¬ Conj.MCCG 5 (matW 5 (algebraMap (Polynomial ℚ) (RatFunc ℚ))) :=
  MCCG5.not_mccG_five _ _ _ (symm_W 5 _) (brumerG_W 5 _ (RatFunc.algebraMap_injective ℚ))

/-- In the `ℚ(t)` model with `r ≥ 6`, `MCC_G(3)` fails: the hypotheses of A-45
(`BsdExp.MCCG.not_mccG_three_fin`) hold there. -/
theorem not_mccG_three_world {r : ℕ} (hr : 6 ≤ r) :
    ¬ Conj.MCCG 3 (matW r (algebraMap (Polynomial ℚ) (RatFunc ℚ))) :=
  MCCG.not_mccG_three_fin hr _ _ _ (symm_W r _) (brumerG_W r _ (RatFunc.algebraMap_injective ℚ))

/-! ### `[AS-43]`: the generic point of `Pf(X - Xᵀ) = 0` -/

section Pf

open MvPolynomial

/-- Shorthand for the polynomial ring in the 16 entries. -/
abbrev R16 := MvPolynomial (Fin 4 × Fin 4) ℚ

theorem notMem_vars_X {q i : Fin 4 × Fin 4} (h : q ≠ i) : i ∉ (X q : R16).vars := by
  rw [vars_X, Finset.mem_singleton]
  exact fun h' => h h'.symm

theorem notMem_vars_sub {P Q : R16} {i : Fin 4 × Fin 4} (hP : i ∉ P.vars) (hQ : i ∉ Q.vars) :
    i ∉ (P - Q).vars := fun h => by
  rcases Finset.mem_union.1 (Finset.mem_of_subset (vars_sub_subset (p := P) (q := Q)) h) with h | h
  exacts [hP h, hQ h]

theorem notMem_vars_add {P Q : R16} {i : Fin 4 × Fin 4} (hP : i ∉ P.vars) (hQ : i ∉ Q.vars) :
    i ∉ (P + Q).vars := fun h => by
  rcases Finset.mem_union.1 (vars_add_subset P Q h) with h | h
  exacts [hP h, hQ h]

theorem notMem_vars_mul {P Q : R16} {i : Fin 4 × Fin 4} (hP : i ∉ P.vars) (hQ : i ∉ Q.vars) :
    i ∉ (P * Q).vars := fun h => by
  rcases Finset.mem_union.1 (vars_mul P Q h) with h | h
  exacts [hP h, hQ h]

theorem notMem_vars_neg {P : R16} {i : Fin 4 × Fin 4} (hP : i ∉ P.vars) : i ∉ (-P).vars := by
  rw [vars_neg]
  exact hP

/-- The coefficient of `x₀₁` in `Pf(X - Xᵀ)`: `a₂₃ = x₂₃ - x₃₂`. -/
noncomputable def fPf : R16 := X (2, 3) - X (3, 2)

/-- The part of `Pf(X - Xᵀ)` free of `x₀₁`. -/
noncomputable def gPf : R16 :=
  -(X (1, 0) * fPf) - (X (0, 2) - X (2, 0)) * (X (1, 3) - X (3, 1)) +
    (X (0, 3) - X (3, 0)) * (X (1, 2) - X (2, 1))

theorem pf_eq : Conj.pfAntisymm4 = fPf * X (0, 1) + gPf := by
  simp only [Conj.pfAntisymm4, fPf, gPf]
  ring

theorem irreducible_fPf : Irreducible fPf := by
  have h : fPf = 1 * X (2, 3) + -X (3, 2) := by
    simp only [fPf]
    ring
  rw [h]
  exact irreducible_mul_X_add 1 (-X (3, 2)) (2, 3) one_ne_zero (by simp [vars_one])
    (notMem_vars_neg (notMem_vars_X (by decide))) isRelPrime_one_left

theorem not_fPf_dvd_gPf : ¬ fPf ∣ gPf := by
  rintro ⟨h, hh⟩
  let v : Fin 4 × Fin 4 → ℚ := fun q => ![![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, 0, 0],
    ![0, 0, 0, 0]] q.1 q.2
  have h1 := congrArg (MvPolynomial.eval v) hh
  simp [fPf, gPf, v] at h1

/-- **`Pf(X - Xᵀ)` is irreducible** in `ℚ[x_ij]` (F-34 n3): it is `a₂₃ · x₀₁ + g` with `x₀₁` in
neither `a₂₃` nor `g`, and `a₂₃ ∤ g`. -/
theorem irreducible_pfAntisymm4 : Irreducible Conj.pfAntisymm4 := by
  rw [pf_eq]
  have hf : (0, 1) ∉ fPf.vars :=
    notMem_vars_sub (notMem_vars_X (by decide)) (notMem_vars_X (by decide))
  have hg : (0, 1) ∉ gPf.vars := by
    unfold gPf
    refine notMem_vars_add (notMem_vars_sub (notMem_vars_neg
      (notMem_vars_mul (notMem_vars_X (by decide)) hf))
      (notMem_vars_mul (notMem_vars_sub (notMem_vars_X (by decide)) (notMem_vars_X (by decide)))
        (notMem_vars_sub (notMem_vars_X (by decide)) (notMem_vars_X (by decide)))))
      (notMem_vars_mul (notMem_vars_sub (notMem_vars_X (by decide)) (notMem_vars_X (by decide)))
        (notMem_vars_sub (notMem_vars_X (by decide)) (notMem_vars_X (by decide))))
  exact irreducible_mul_X_add fPf gPf (0, 1) irreducible_fPf.ne_zero hf hg
    (irreducible_fPf.isRelPrime_iff_not_dvd.2 not_fPf_dvd_gPf)

/-- **`Pf(X - Xᵀ)` is a prime element** of `ℚ[x_ij]` (a UFD). -/
theorem prime_pfAntisymm4 : Prime Conj.pfAntisymm4 :=
  UniqueFactorizationMonoid.irreducible_iff_prime.1 irreducible_pfAntisymm4

/-- The ideal `(Pf)` is prime. -/
instance isPrime_span_pf : (Ideal.span {Conj.pfAntisymm4} : Ideal R16).IsPrime :=
  (Ideal.span_singleton_prime prime_pfAntisymm4.ne_zero).2 prime_pfAntisymm4

/-- If the kernel of `φ : ℚ[x_ij] → K` is exactly `(Pf)`, the image of the generic matrix
satisfies `[AS-43]`. -/
theorem forcedRelationsPf4_of_ker {K : Type*} [Field K] [CharZero K] (φ : R16 →+* K)
    (hker : ∀ P, φ P = 0 ↔ Conj.pfAntisymm4 ∣ P) :
    Conj.ForcedRelationsPf4 (fun i j => φ (X (i, j))) := by
  intro P
  have h : (MvPolynomial.aeval (fun p : Fin 4 × Fin 4 => φ (X (p.1, p.2)))).toRingHom = φ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact RingHom.congr_fun (RingHom.ext_rat
        (((MvPolynomial.aeval fun p : Fin 4 × Fin 4 => φ (X (p.1, p.2))).toRingHom).comp
          MvPolynomial.C) (φ.comp MvPolynomial.C)) a
    · intro i
      simp
  have h2 : MvPolynomial.aeval (fun p : Fin 4 × Fin 4 => φ (X (p.1, p.2))) P = φ P :=
    RingHom.congr_fun h P
  show MvPolynomial.aeval (fun p : Fin 4 × Fin 4 => φ (X (p.1, p.2))) P = 0 ↔ _
  rw [h2]
  exact hker P

/-- The quotient `ℚ[x_ij]/(Pf)`, a domain. -/
abbrev PfQuot := R16 ⧸ (Ideal.span {Conj.pfAntisymm4} : Ideal R16)

/-- The map `ℚ[x_ij] → Frac(ℚ[x_ij]/(Pf))`. -/
noncomputable def phiPf : R16 →+* FractionRing PfQuot :=
  (algebraMap PfQuot (FractionRing PfQuot)).comp (Ideal.Quotient.mk _)

theorem phiPf_eq_zero_iff (P : R16) : phiPf P = 0 ↔ Conj.pfAntisymm4 ∣ P := by
  rw [phiPf, RingHom.comp_apply,
    map_eq_zero_iff _ (IsFractionRing.injective PfQuot (FractionRing PfQuot)),
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

/-- **Satisfiability of `[AS-43]`** (F-34 n3, L-20): over `K = Frac(ℚ[x_ij]/(Pf))`, the generic
point `X_ij = x_ij mod Pf` has exactly the multiples of `Pf(X - Xᵀ)` as its `ℚ`-polynomial
relations. -/
theorem forcedRelationsPf4_satisfiable :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (X : Matrix (Fin 4) (Fin 4) K),
      Conj.ForcedRelationsPf4 X := by
  have : CharZero (FractionRing PfQuot) :=
    charZero_of_injective_ringHom (phiPf.comp MvPolynomial.C).injective
  exact ⟨FractionRing PfQuot, inferInstance, inferInstance, _,
    forcedRelationsPf4_of_ker phiPf phiPf_eq_zero_iff⟩

/-- In the generic model of `[AS-43]`, `det X ≠ 0` (`BsdExp.MCCG4Direct`), so the direct part of
A-46 theorem 1 is not vacuous. -/
theorem det_ne_zero_world :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (X : Matrix (Fin 4) (Fin 4) K),
      Conj.ForcedRelationsPf4 X ∧ X.det ≠ 0 := by
  obtain ⟨K, _, _, X, hX⟩ := forcedRelationsPf4_satisfiable
  exact ⟨K, _, _, X, hX, MCCG4Direct.det_ne_zero_of_forcedRelationsPf4 hX⟩

end Pf

end BsdExp.MatrixWitnesses
