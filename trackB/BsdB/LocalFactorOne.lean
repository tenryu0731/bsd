import BsdB.ResidueQ
import BsdB.Gauss

/-!
# Track B, step 6b: the local factor of `y² = x³ - x` at primes `p ≡ 1 (mod 4)`

`localPolynomial = 1 - a_p T + p T²` with `a_p = 2 (-1)^m a`, `p = a² + 4 m²`, `a ≡ 1 (mod 4)`.
-/

namespace BsdB

open IsDedekindDomain NumberField Rat.HeightOneSpectrum WeierstrassCurve Polynomial

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- Point counts are invariant under isomorphisms of base fields. -/
lemma card_point_map_ringEquiv {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
    (W : WeierstrassCurve K) (φ : K ≃+* L) :
    Nat.card (W.map (φ : K →+* L)).toAffine.Point = Nat.card W.toAffine.Point := by
  have e1 := Affine.nonsingularPointEquiv (W' := (W.map (φ : K →+* L)).toAffine)
  have e2 := Affine.nonsingularPointEquiv (W' := W.toAffine)
  have hinj : Function.Injective (φ : K →+* L) := φ.injective
  let ψ : {xy : L × L // (W.map (φ : K →+* L)).toAffine.Nonsingular xy.1 xy.2} ≃
      {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2} :=
    { toFun := fun P => ⟨(φ.symm P.1.1, φ.symm P.1.2), by
        have := P.2
        rw [← φ.apply_symm_apply P.1.1, ← φ.apply_symm_apply P.1.2] at this
        exact (Affine.map_nonsingular (W := W.toAffine) hinj _ _).mp this⟩
      invFun := fun Q => ⟨(φ Q.1.1, φ Q.1.2),
        (Affine.map_nonsingular (W := W.toAffine) hinj _ _).mpr Q.2⟩
      left_inv := fun P => by ext <;> simp
      right_inv := fun Q => by ext <;> simp }
  exact Nat.card_congr (e1.trans ((Equiv.optionCongr ψ).trans e2.symm))

lemma Ecx_map' {A B : Type*} [CommRing A] [CommRing B] (c : A) (φ : A →+* B) :
    (Ecx c).map φ = Ecx (φ c) := by
  ext <;> simp [Ecx]

variable (v : HeightOneSpectrum (𝓞 ℚ))

/-- **Local factor of `y² = x³ - x` at a prime `p ≡ 1 (mod 4)`.** -/
theorem E₃_localPolynomial_of_prime_one_mod_four (hp : (placePrime v : ℕ) % 4 = 1) :
    ∃ a m : ℤ, ((placePrime v : ℕ) : ℤ) = a ^ 2 + 4 * m ^ 2 ∧ a % 4 = 1 ∧
      (E₃.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) =
        1 - C (2 * (-1) ^ m.natAbs * a) * X + C ((placePrime v : ℕ) : ℤ) * X ^ 2 := by
  classical
  set R := v.adicCompletionIntegers ℚ
  set p : ℕ := (placePrime v : ℕ)
  have hk : ringChar (IsLocalRing.ResidueField R) ≠ 2 := by
    rw [ringChar_residueField]; omega
  have hE : E₃.baseChange (v.adicCompletion ℚ) =
      (Ecx (-1 : R)).baseChange (v.adicCompletion ℚ) := by
    ext <;> simp [E₃, Ecx, WeierstrassCurve.baseChange]
  obtain ⟨a, m, h1, h2, h3⟩ := gauss_E₃ p hp
  refine ⟨a, m, h1, h2, ?_⟩
  rw [hE, localPolynomial_of_isUnit_Δ (Ecx (-1 : R))
    (isUnit_Δ_Ecx isUnit_one.neg (isUnit_two_of_ringChar R hk)), card_residueField, Ecx_map]
  have hcard : Nat.card (Ecx ((IsLocalRing.residue R) (-1))).toAffine.Point =
      Nat.card (EF (ZMod p)).Point := by
    rw [← card_point_map_ringEquiv _ (residueFieldEquiv v), Ecx_map']
    congr 3
    simp
  rw [hcard, h3]
  simp only [p]
  ring

end BsdB
