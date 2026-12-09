import Mathlib

-- Imported (T-01, 2026-12-09) from lefttosolve2/open-math-agents, commit
-- 0aa0c96868aadd48d9767678dfade041c1d1df5c, Apache-2.0:
--   * `distribution_of_hecke` is the proof of step
--     WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R1.H2.R1.H2.R1.H1
--     (proofs/…R3.H4.R1.H2.R1.H2.R1.H1.lean, sha256 5bc3d568…53c0fc, credit @joce),
--     with the statement of `H1` of the reduction inlined;
--   * `sum_blocks` and `stable_moment` are copied from the reduction
--     reductions/WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R1.H2.R1.H2.R1.lean
--     (sha256 5e14d9be…53c0fc… see the T-01 log, credit @andrewleber).
-- MODIFIED by this repository (Apache-2.0 §4(b)): namespace `BSDTrackA.ModSym`, the statement of
-- `H1` written out as the type of `distribution_of_hecke`, this header and the docstrings.

/-!
# Unit-root stabilised modular symbols form a distribution modulo `p^k`

Let `s n a` be integers attached to the cusps `a / p^n` (in the application: the plus modular
symbols of an elliptic curve, normalised by the real period), periodic in `a` modulo `p^n` and
satisfying the Hecke relation at a good prime `p` with trace `A`:
`∑_b s (n+2) (a + p^(n+1) b) = A · s (n+1) a − s n a`.
If `β` is a root of `A β − p β² = 1` in `ZMod (p^k)` (the inverse of the unit root `α`), then
`w n a = β^(n+1) s (n+1) a − β^(n+2) s n a` (and `0` on `p ∣ a`) satisfies the distribution
relation `w n a = ∑_b w (n+1) (a + p^(n+1) b)`. This is the finite-level form of the
Mazur–Tate–Teitelbaum construction of the `p`-adic `L`-function (Mazur–Tate–Teitelbaum 1986, §I.10;
Stein–Wuthrich, *Algorithms for the arithmetic of elliptic curves using Iwasawa theory*, §3).

`stable_moment`: for a distribution `w` and a function `u` that is constant modulo `p^(k+1)`, the
moments `∑_a u(a)^j w n a` are independent of `n ≥ k`.

Relation to the walls (T-01): these are infrastructure for the `p`-adic side of W2 (the
comparison of the complex and `p`-adic orders at `s = 1`). They do not touch the comparison itself;
in Left to Solve it is the open hypothesis `H3` of the same reduction ("for some ordinary `p` the
`p`-adic order is at most the complex order plus one").
-/

namespace BSDTrackA.ModSym

open Finset
open scoped BigOperators

theorem sum_blocks {R : Type*} [AddCommMonoid R] (p N : ℕ) (f : ℕ → R) :
    ∑ a : Fin (p*N), f a = ∑ a : Fin N, ∑ b : Fin p, f (a.val + N*b.val) := by
  rw [← Equiv.sum_comp (@finProdFinEquiv p N) (fun a => f a.val),
      Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- Moments of a distribution against a function constant modulo `p^(k+1)` stabilise from
level `k` on. -/
theorem stable_moment {R : Type*} [CommRing R] (p k j : ℕ)
    (w : ℕ → ℕ → R) (u : ℕ → R)
    (hd : ∀ n a, w n a = ∑ b : Fin p, w (n+1) (a+p^(n+1)*b.val))
    (hu : ∀ a b, a ≡ b [MOD p^(k+1)] → u a = u b)
    (n : ℕ) (hn : k ≤ n) :
    (∑ a : Fin (p^(n+1)), u a ^ j * w n a) =
      ∑ a : Fin (p^(k+1)), u a ^ j * w k a := by
  induction n,hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [show p^(n+1+1) = p*p^(n+1) by rw [pow_succ'],
        sum_blocks p (p^(n+1)) (fun a => u a ^ j * w (n+1) a)]
    rw [← ih]
    apply Finset.sum_congr rfl
    intro a _
    rw [hd,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    have hh : a.val+p^(n+1)*b.val ≡ a.val [MOD p^(k+1)] := by
      simpa only [Nat.add_zero] using (Nat.ModEq.refl a.val).add (Nat.modEq_zero_iff_dvd.mpr
        (dvd_mul_of_dvd_left (pow_dvd_pow p (Nat.succ_le_succ hn)) b.val))
    rw [hu _ _ hh]

/-- **The Hecke relation gives the distribution relation after unit-root stabilisation.** -/
theorem distribution_of_hecke (p k : ℕ) (A : ℤ) (s : ℕ → ℕ → ℤ) (β : ZMod (p^k))
    (hperiod : ∀ n a b, s n (a+p^n*b) = s n a)
    (hhecke : ∀ n a, ∑ b : Fin p, s (n+2) (a+p^(n+1)*b.val) = A*s (n+1) a - s n a)
    (hroot : (A : ZMod (p^k))*β - (p : ZMod (p^k))*β^2 = 1) :
    let w := fun (n a : ℕ) => if p ∣ a then (0 : ZMod (p^k)) else
      β^(n+1)*(s (n+1) a : ZMod (p^k)) - β^(n+2)*(s n a : ZMod (p^k))
    ∀ n a, w n a = ∑ b : Fin p, w (n+1) (a+p^(n+1)*b.val) := by
  dsimp only
  intro n a
  have hdvd (b : Fin p) : p ∣ a + p ^ (n + 1) * b.val ↔ p ∣ a :=
    (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero n)) b.val)).symm
  by_cases ha : p ∣ a
  · simp [hdvd, ha]
  · simp only [hdvd, ha, ite_false]
    have hcast := congrArg (Int.castRingHom (ZMod (p ^ k))) (hhecke n a)
    rw [map_sum, map_sub, map_mul] at hcast
    change (∑ b : Fin p, (s (n + 2) (a + p ^ (n + 1) * b.val) : ZMod (p ^ k))) =
      (A : ZMod (p ^ k)) * (s (n + 1) a : ZMod (p ^ k)) - (s n a : ZMod (p ^ k)) at hcast
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hcast]
    simp_rw [hperiod (n + 1) a]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
    linear_combination -(β ^ n * β * (s (n + 1) a : ZMod (p ^ k))) * hroot

end BSDTrackA.ModSym
