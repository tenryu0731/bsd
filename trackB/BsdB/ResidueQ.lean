import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.RingHoms
import BsdB.LocalFactorTwo

/-!
# Track B: residue fields of the completions of `ℚ`, and the local factors of `y² = x³ - x`
stated in terms of the prime `p` itself (no residue-field hypotheses)

Using Mathlib's `ℤ_[p] ≃ v.adicCompletionIntegers ℚ` and `ResidueField ℤ_[p] ≃ ZMod p`.
-/

namespace BsdB

open IsDedekindDomain NumberField Rat.HeightOneSpectrum WeierstrassCurve Polynomial

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable (v : HeightOneSpectrum (𝓞 ℚ))

/-- The prime number below the place `v`. -/
noncomputable abbrev placePrime : Nat.Primes := primesEquiv v

noncomputable def completionIntegersEquiv :
    v.adicCompletionIntegers ℚ ≃+* ℤ_[(placePrime v : ℕ)] :=
  (adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv

noncomputable def residueFieldEquiv :
    IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod (placePrime v : ℕ) :=
  (IsLocalRing.ResidueField.mapEquiv (completionIntegersEquiv v)).trans PadicInt.residueField

instance : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) :=
  Finite.of_equiv _ (residueFieldEquiv v).symm.toEquiv

lemma card_residueField :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = (placePrime v : ℕ) := by
  rw [Nat.card_congr (residueFieldEquiv v).toEquiv, Nat.card_zmod]

lemma ringChar_residueField :
    ringChar (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = (placePrime v : ℕ) := by
  rw [ringChar.eq_iff]
  exact charP_of_injective_ringHom (f := (residueFieldEquiv v).symm.toRingHom)
    (residueFieldEquiv v).symm.injective _

lemma irreducible_placePrime :
    Irreducible ((placePrime v : ℕ) : v.adicCompletionIntegers ℚ) := by
  have h := PadicInt.irreducible_p (p := (placePrime v : ℕ))
  have := (MulEquiv.irreducible_iff (completionIntegersEquiv v).symm.toMulEquiv).mpr h
  simpa using this

/-- **Local factor of `y² = x³ - x` at a prime `p ≡ 3 (mod 4)`**: `1 + p T²`. -/
theorem E₃_localPolynomial_of_prime_three_mod_four (hp : (placePrime v : ℕ) % 4 = 3) :
    (E₃.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) =
      1 + C ((placePrime v : ℕ) : ℤ) * X ^ 2 := by
  have h := E₃_localPolynomial v (by rw [ringChar_residueField]; omega)
    (by rw [card_residueField]; exact hp)
  rwa [card_residueField] at h

/-- **Local factor of `y² = x³ - x` at `p = 2`**: `1`. -/
theorem E₃_localPolynomial_of_prime_two (hp : (placePrime v : ℕ) = 2) :
    (E₃.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) = 1 := by
  apply E₃_localPolynomial_two v
  have := irreducible_placePrime v
  rw [hp] at this
  exact_mod_cast this

/-- Same for `y² = x³ + x` at `p ≡ 3 (mod 4)`. -/
theorem E₁_localPolynomial_of_prime_three_mod_four (hp : (placePrime v : ℕ) % 4 = 3) :
    (E₁.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) =
      1 + C ((placePrime v : ℕ) : ℤ) * X ^ 2 := by
  have h := E₁_localPolynomial v (by rw [ringChar_residueField]; omega)
    (by rw [card_residueField]; exact hp)
  rwa [card_residueField] at h

end BsdB
