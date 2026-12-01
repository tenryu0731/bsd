import Mathlib

/-!
# Forced zeros: a functional equation fixes only the parity of the central order (B-18)

Model of a completed L-function near its centre: a polynomial `P` in the shifted variable
`s` (centre `s = 0`) with the functional equation `P(-s) = ε · P(s)`, the analogue of
`Λ(E, 1 + s) = ε · Λ(E, 1 - s)` with root number `ε`.

* `sign_eq_neg_one_pow_rootMultiplicity`: the sign is `(-1) ^ ord_{s=0} P`.
  So `ε = -1` forces an odd order (a *forced* zero), `ε = 1` forces an even order.
* `sign_determines_only_parity`: conversely, for any two orders `m, m'` of the same parity
  there are polynomials with the *same* sign and these orders.

Together: the symmetry data `ε` determines the central order exactly modulo 2 and carries no
further information. Any reader of the central order that only sees the functional equation
(or any deformation invariant of it: index, spectral flow, K-class, Euler characteristic)
sees the forced part only. An order-2 zero with `ε = 1` (rank 2) or a zero of a
non-self-dual `L(E, χ, s)` is *unforced* (A-22, principle candidate "forced zero"; B-18,
bsd-research/log/B.md B246–B251). This is algebra only; no arithmetic input.
-/

open Polynomial

namespace BsdB.ForcedZero

variable {R : Type*} [CommRing R] [IsDomain R]

/-- If `P ≠ 0` and `P(-s) = ε P(s)`, then `ε = (-1) ^ ord_{s=0} P`. -/
theorem sign_eq_neg_one_pow_rootMultiplicity {P : R[X]} (hP : P ≠ 0) {ε : R}
    (hfe : P.comp (-X) = C ε * P) : ε = (-1) ^ P.rootMultiplicity 0 := by
  obtain ⟨Q, hPQ, hQ⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP 0
  set m := P.rootMultiplicity 0 with hm
  have hX : (X - C (0 : R)) = X := by simp
  rw [hX] at hPQ hQ
  have hQ0 : Q.eval 0 ≠ 0 := by
    intro h
    apply hQ
    have h' : X - C (0 : R) ∣ Q := (dvd_iff_isRoot (a := (0 : R)) (p := Q)).2 h
    rwa [hX] at h'
  have h1 : P.comp (-X) = (-1 : R[X]) ^ m * X ^ m * Q.comp (-X) := by
    rw [hPQ, mul_comp, pow_comp, X_comp, neg_pow]
  rw [h1, hPQ] at hfe
  have hXm : (X : R[X]) ^ m ≠ 0 := pow_ne_zero _ X_ne_zero
  have h2 : (-1 : R[X]) ^ m * Q.comp (-X) = C ε * Q := by
    apply mul_left_cancel₀ hXm
    calc X ^ m * ((-1 : R[X]) ^ m * Q.comp (-X))
        = (-1 : R[X]) ^ m * X ^ m * Q.comp (-X) := by ring
      _ = C ε * (X ^ m * Q) := hfe
      _ = X ^ m * (C ε * Q) := by ring
  have h3 := congrArg (eval 0) h2
  simp only [eval_mul, eval_pow, eval_neg, eval_one, eval_comp, eval_X, neg_zero,
    eval_C] at h3
  exact (mul_right_cancel₀ hQ0 h3).symm

/-- In characteristic `≠ 2`: the central order is odd iff the sign is `-1`. -/
theorem odd_rootMultiplicity_iff {P : R[X]} (hP : P ≠ 0) {ε : R}
    (hfe : P.comp (-X) = C ε * P) (h2 : (-1 : R) ≠ 1) :
    Odd (P.rootMultiplicity 0) ↔ ε = -1 := by
  rw [sign_eq_neg_one_pow_rootMultiplicity hP hfe]
  constructor
  · intro h
    exact h.neg_one_pow
  · intro h
    rcases Nat.even_or_odd (P.rootMultiplicity 0) with he | ho
    · rw [he.neg_one_pow] at h
      exact absurd h.symm h2
    · exact ho

/-- `s ^ m` has sign `(-1) ^ m` and central order exactly `m`. -/
theorem realize (m : ℕ) :
    ((X : R[X]) ^ m).comp (-X) = C ((-1) ^ m) * X ^ m ∧
      ((X : R[X]) ^ m).rootMultiplicity 0 = m := by
  constructor
  · rw [pow_comp, X_comp, neg_pow]
    simp
  · simpa using rootMultiplicity_X_sub_C_pow (0 : R) m

/-- The functional equation determines the central order only modulo 2: any two orders of
the same parity occur with the same sign. -/
theorem sign_determines_only_parity (m m' : ℕ) (h : (-1 : R) ^ m = (-1) ^ m') :
    ∃ P P' : R[X], P ≠ 0 ∧ P' ≠ 0 ∧ P.comp (-X) = C ((-1) ^ m) * P ∧
      P'.comp (-X) = C ((-1) ^ m) * P' ∧
      P.rootMultiplicity 0 = m ∧ P'.rootMultiplicity 0 = m' := by
  refine ⟨X ^ m, X ^ m', pow_ne_zero _ X_ne_zero, pow_ne_zero _ X_ne_zero,
    (realize m).1, ?_, (realize m).2, (realize m').2⟩
  rw [h]
  exact (realize m').1

end BsdB.ForcedZero
