import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# B123: the cyclic group determinant (Dedekind–Frobenius for `ℤ/n`)

For a primitive `n`-th root of unity `ζ` in a domain `R`, the circulant matrix
`circ v` (entries `v (i - j)`) has determinant `∏ₖ ∑ₘ v m · ζ^(m k)`.

This is the mechanism behind Brumer's proof of Leopoldt for abelian fields:
a Galois-equivariant regulator is a group determinant, and it factors into
one *linear* form per character.  (See methods log B122/B123.)
-/

namespace BsdB.GroupDet

open Matrix
open Fin.CommRing

variable {R : Type*} [CommRing R] {n : ℕ} [NeZero n] {ζ : R}

/-- The circulant matrix `(v (i - j))ᵢⱼ` (local copy of `Matrix.circulant`). -/
def circ (v : Fin n → R) : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => v (i - j)

/-- The additive character `a ↦ ζ ^ a` of `Fin n`. -/
def psi (ζ : R) (a : Fin n) : R := ζ ^ (a : ℕ)

omit [NeZero n] in
lemma pow_mod_eq (hζ : IsPrimitiveRoot ζ n) (x : ℕ) : ζ ^ (x % n) = ζ ^ x := by
  conv_rhs => rw [← Nat.div_add_mod x n, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]

omit [NeZero n] in
lemma psi_add (hζ : IsPrimitiveRoot ζ n) (a b : Fin n) :
    psi ζ (a + b) = psi ζ a * psi ζ b := by
  simp only [psi, Fin.val_add, pow_mod_eq hζ, pow_add]

omit [NeZero n] in
lemma psi_mul (hζ : IsPrimitiveRoot ζ n) (a k : Fin n) :
    psi ζ (a * k) = psi ζ a ^ (k : ℕ) := by
  simp only [psi, Fin.val_mul, pow_mod_eq hζ, pow_mul]

/-- Eigenvalue of the circulant matrix at the character `k`. -/
def eig (ζ : R) (v : Fin n → R) (k : Fin n) : R := ∑ m, v m * psi ζ (m * k)

lemma circ_mul_vandermonde (hζ : IsPrimitiveRoot ζ n) (v : Fin n → R) :
    circ v * vandermonde (fun i => psi ζ (-i)) =
      vandermonde (fun i => psi ζ (-i)) * diagonal (eig ζ v) := by
  ext i k
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  simp only [circ, of_apply, vandermonde_apply, eig, Finset.mul_sum]
  rw [← (Equiv.subLeft i).sum_comp (fun j => v (i - j) * psi ζ (-j) ^ (k : ℕ))]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  rw [← psi_mul hζ, ← psi_mul hζ, mul_left_comm, ← psi_add hζ]
  rw [show -(i - m) * k = -i * k + m * k by ring]

theorem det_circ [IsDomain R] (hζ : IsPrimitiveRoot ζ n) (v : Fin n → R) :
    (circ v).det = ∏ k, eig ζ v k := by
  have hinj : Function.Injective (fun i : Fin n => psi ζ (-i)) := by
    intro a b h
    have h' : ζ ^ ((-a : Fin n) : ℕ) = ζ ^ ((-b : Fin n) : ℕ) := h
    exact neg_injective (Fin.ext (hζ.pow_inj (Fin.is_lt _) (Fin.is_lt _) h'))
  have hF := det_vandermonde_ne_zero_iff.mpr hinj
  have h := congrArg det (circ_mul_vandermonde hζ v)
  rw [det_mul, det_mul, det_diagonal, mul_comm] at h
  exact mul_left_cancel₀ hF h

end BsdB.GroupDet
