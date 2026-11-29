import BsdB.BFPartition

/-!
# B136: the BF partition function of a bilinear pairing counts its kernel

For a bilinear pairing `β : A × B → C` of finite abelian groups and a faithful additive character
`ψ : C → R` (e.g. `C = ℤ/p^m`, `ψ = exp(2πi·/p^m)`), the partition function

  `Z = Σ_a Σ_b ψ(β(a, b)) = |B| · #{a | β(a, ·) = 0}`.

With `A = B = Sel_{p^m}` and `β` the cyclotomic Bockstein (= `p`-adic height mod `p^m`,
Schneider / Perrin-Riou / Rubin / Bertolini–Darmon), `Z = |Sel| · |ker(Gram mod p^m)|`;
`Z = |Sel|` iff the height pairing mod `p^m` is non-degenerate, the hypothesis of
`Capstone.rank_eq_ord_of_anisotropic`.  (Methods log B136.)
-/

namespace BsdB.BFPartition

open Finset

variable {A B C R : Type*} [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B]
  [AddCommGroup C] [CommSemiring R] [IsDomain R]

/-- The character `b ↦ ψ (β a b)` attached to a bilinear pairing. -/
def bilinChar (β : A →+ B →+ C) (ψ : AddChar C R) (a : A) : AddChar B R :=
  ψ.compAddMonoidHom (β a)

omit [Fintype A] [Fintype B] [IsDomain R] in
theorem bilinChar_eq_zero_iff (β : A →+ B →+ C) (ψ : AddChar C R)
    (hψ : Function.Injective ψ) (a : A) : bilinChar β ψ a = 0 ↔ β a = 0 := by
  constructor
  · intro h
    ext b
    have : ψ (β a b) = ψ 0 := by
      rw [AddChar.map_zero_eq_one]
      have := congrArg (fun χ : AddChar B R => χ b) h
      simpa [bilinChar] using this
    simpa using hψ this
  · intro h
    ext b
    simp [bilinChar, h]

/-- `Σ_a Σ_b ψ(β a b) = |B| · |ker β|` for a faithful character `ψ`. -/
theorem Z_bilin (β : A →+ B →+ C) (ψ : AddChar C R) (hψ : Function.Injective ψ)
    [DecidableEq (B →+ C)] [∀ a, Decidable (bilinChar β ψ a = 0)] :
    Z (bilinChar β ψ) =
      (Fintype.card B : R) * ((univ.filter fun a => β a = 0).card : R) := by
  rw [Z_eq]
  congr 3
  ext a
  simp [bilinChar_eq_zero_iff β ψ hψ a]

/-- Non-degeneracy of the pairing is read off from the partition function. -/
theorem Z_bilin_eq_card_iff [CharZero R] (β : A →+ B →+ C) (ψ : AddChar C R)
    (hψ : Function.Injective ψ) [DecidableEq (B →+ C)]
    [∀ a, Decidable (bilinChar β ψ a = 0)] :
    Z (bilinChar β ψ) = Fintype.card B ↔ ∀ a, β a = 0 → a = 0 := by
  rw [Z_bilin β ψ hψ]
  have hB : (Fintype.card B : R) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · intro h a ha
    have h1 : ((univ.filter fun a => β a = 0).card : R) = 1 := by
      exact mul_left_cancel₀ hB (h.trans (mul_one _).symm)
    have h1' : (univ.filter fun a => β a = 0).card = 1 := by exact_mod_cast h1
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1'
    have ha' : a ∈ univ.filter fun a => β a = 0 := by simp [ha]
    have h0 : (0 : A) ∈ univ.filter fun a => β a = 0 := by simp
    rw [hx] at ha' h0
    simp at ha' h0
    rw [ha', h0]
  · intro h
    have : (univ.filter fun a => β a = 0) = {0} := by
      ext a; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨h a, fun ha => ha ▸ map_zero β⟩
    rw [this, card_singleton, Nat.cast_one, mul_one]

end BsdB.BFPartition
