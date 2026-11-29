import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

/-!
# B135: the arithmetic BF partition function counts the radical of the Bockstein pairing

Park–Park (arXiv 2312.05587, 2602.19621) write `Σ_{(a,b)} exp(2πi·inv(a ∪ δb))` over a finite space
of fields, `δ` a Bockstein.  Abstractly this is `Σ_a Σ_b χ_a(b)` for a family of additive characters
`χ_a` of a finite group `B`.  By orthogonality,

  `Z = |B| · #{a | χ_a trivial}`,

so `Z = |B|` exactly when the pairing has trivial (left) radical — the non-degeneracy hypothesis
on the Bockstein in `Capstone.rank_eq_ord_iff_bockstein`.  (Methods log B135.)
-/

namespace BsdB.BFPartition

open Finset

variable {A B R : Type*} [Fintype A] [AddGroup B] [Fintype B]
  [CommSemiring R] [IsDomain R]

/-- The BF partition function. -/
def Z (χ : A → AddChar B R) : R := ∑ a, ∑ b, χ a b

theorem Z_eq (χ : A → AddChar B R) [∀ a, Decidable (χ a = 0)] :
    Z χ = (Fintype.card B : R) * ((univ.filter fun a => χ a = 0).card : R) := by
  unfold Z
  simp_rw [AddChar.sum_eq_ite]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Non-degenerate pairing (trivial radical, `χ 0 = 0`) gives the minimal value `Z = |B|`. -/
theorem Z_eq_card_of_nondegenerate (χ : A → AddChar B R) [∀ a, Decidable (χ a = 0)] (a₀ : A)
    (h0 : χ a₀ = 0) (hnd : ∀ a, χ a = 0 → a = a₀) :
    Z χ = Fintype.card B := by
  rw [Z_eq]
  have : (univ.filter fun a => χ a = 0) = {a₀} := by
    ext a; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨hnd a, fun h => h ▸ h0⟩
  rw [this, card_singleton, Nat.cast_one, mul_one]

/-- Conversely, in characteristic zero `Z = |B|` forces the radical to be a single point. -/
theorem radical_card_eq_one_of_Z [CharZero R] (χ : A → AddChar B R) [∀ a, Decidable (χ a = 0)]
    (h : Z χ = Fintype.card B) : (univ.filter fun a => χ a = 0).card = 1 := by
  rw [Z_eq] at h
  have hB : (Fintype.card B : R) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h' : ((univ.filter fun a => χ a = 0).card : R) = 1 := by
    have := mul_left_cancel₀ hB (h.trans (mul_one _).symm)
    exact this
  exact_mod_cast h'

end BsdB.BFPartition
