import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Track B, step 2: the Frobenius trace of `y² = x³ + x` vanishes at `q ≡ 3 (mod 4)`

For a finite field `F` with `#F ≡ 3 (mod 4)` we prove that the curve `y² = x³ + x`
(Mathlib `WeierstrassCurve`) has exactly `#F + 1` points (including `O`),
i.e. its trace of Frobenius `a = #F + 1 - #E(F)` is `0` (supersingularity).
These are the local coefficients entering Mathlib's `WeierstrassCurve.LFunction`
at the primes of good reduction `p ≡ 3 (mod 4)`.
-/

namespace BsdB

open WeierstrassCurve Finset

variable {F : Type*} [Field F]

/-- `y² = x³ + c x` over an arbitrary commutative ring. -/
def Ecx {R : Type*} [CommRing R] (c : R) : WeierstrassCurve R :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := c, a₆ := 0 }

lemma Ecx_Δ {R : Type*} [CommRing R] (c : R) : (Ecx c).Δ = -64 * c ^ 3 := by
  simp [Ecx, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]; ring

lemma Ecx_equation_iff (c x y : F) : (Ecx c).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + c * x := by
  rw [Affine.equation_iff]; simp [Ecx]

lemma Ecx_isElliptic (hF : ringChar F ≠ 2) {c : F} (hc : c ≠ 0) : (Ecx c).IsElliptic := by
  refine ⟨?_⟩
  rw [Ecx_Δ]
  refine Ne.isUnit ?_
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have : (-64 : F) * c ^ 3 = -(2 ^ 6 * c ^ 3) := by ring
  rw [this, neg_ne_zero]
  exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hc)

/-- `y² = x³ + x` over an arbitrary field. -/
def Ecm (F : Type*) [Field F] : WeierstrassCurve F :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 1, a₆ := 0 }

lemma Ecm_equation_iff (x y : F) : (Ecm F).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + x := by
  rw [Affine.equation_iff]; simp [Ecm]

lemma Ecm_Δ : (Ecm F).Δ = -64 := by
  simp [Ecm, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]; ring

lemma Ecm_isElliptic (hF : ringChar F ≠ 2) : (Ecm F).IsElliptic := by
  refine ⟨?_⟩
  rw [Ecm_Δ]
  refine Ne.isUnit ?_
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have : (-64 : F) = -(2 ^ 6) := by norm_num
  rw [this, neg_ne_zero]
  exact pow_ne_zero _ h2

variable [Fintype F] [DecidableEq F]

/-- The character sum `∑ χ(x³ + x)` vanishes when `#F ≡ 3 (mod 4)`. -/
theorem sum_quadraticChar_cubic (hF : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3) :
    ∑ x : F, quadraticChar F (x ^ 3 + x) = 0 := by
  have h1 : ∑ x : F, quadraticChar F (x ^ 3 + x)
      = ∑ x : F, quadraticChar F ((-x) ^ 3 + (-x)) :=
    (Fintype.sum_equiv (Equiv.neg F) _ _ (fun _ => rfl)).symm
  have h2 : ∀ x : F, quadraticChar F ((-x) ^ 3 + (-x)) = - quadraticChar F (x ^ 3 + x) := by
    intro x
    rw [show (-x) ^ 3 + -x = (-1) * (x ^ 3 + x) by ring, map_mul, quadraticChar_neg_one hF,
      ZMod.χ₄_nat_three_mod_four h3]
    ring
  rw [Finset.sum_congr rfl (fun x _ => h2 x), Finset.sum_neg_distrib] at h1
  linarith

/-- Number of affine solutions of `y² = x³ + x` is `#F`. -/
theorem card_affine_solutions (hF : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3) :
    (#{xy : F × F | xy.2 ^ 2 = xy.1 ^ 3 + xy.1} : ℤ) = Fintype.card F := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  push_cast
  have hfib : ∀ x : F, (#{xy ∈ ({xy : F × F | xy.2 ^ 2 = xy.1 ^ 3 + xy.1} : Finset (F × F)) |
      xy.1 = x} : ℤ) = quadraticChar F (x ^ 3 + x) + 1 := by
    intro x
    rw [← quadraticChar_card_sqrts hF (x ^ 3 + x)]
    congr 1
    refine Finset.card_bij (fun xy _ => xy.2) ?_ ?_ ?_
    · intro xy hxy
      simp only [mem_filter, mem_univ, true_and] at hxy
      simp only [Set.mem_toFinset, Set.mem_ofPred_eq]
      rw [← hxy.2]; exact hxy.1
    · intro a ha b hb hab
      simp only [mem_filter, mem_univ, true_and] at ha hb
      exact Prod.ext (ha.2.trans hb.2.symm) hab
    · intro y hy
      simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hy
      exact ⟨(x, y), by simp [hy], rfl⟩
  rw [Finset.sum_congr rfl (fun x _ => hfib x), Finset.sum_add_distrib,
    sum_quadraticChar_cubic hF h3]
  simp

/-- **Point count**: `#E(F) = #F + 1` for `E : y² = x³ + x` when `#F ≡ 3 (mod 4)`;
equivalently the Frobenius trace `#F + 1 - #E(F)` is `0`. -/
theorem card_points (hF : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3) :
    Nat.card (Ecm F).toAffine.Point = Fintype.card F + 1 := by
  have := Ecm_isElliptic (F := F) hF
  have e := Affine.nonsingularPointEquivSubtype (W' := (Ecm F).toAffine)
    (p := fun _ => True) trivial
  have e2 : (Ecm F).toAffine.Point ≃ WithZero {xy : F × F // xy.2 ^ 2 = xy.1 ^ 3 + xy.1} :=
    (Equiv.subtypeUnivEquiv (fun _ => trivial)).symm.trans <| e.trans <|
      Equiv.optionCongr <| Equiv.subtypeEquivRight fun xy => by
        simp only [exists_prop, and_true]
        rw [← Affine.equation_iff_nonsingular, Ecm_equation_iff]
  rw [Nat.card_congr e2]
  change Nat.card (Option _) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype]
  have := card_affine_solutions hF h3
  omega

/-- Prime-field version: for a prime `p ≡ 3 (mod 4)`, `#E(𝔽_p) = p + 1`, i.e. `a_p = 0`. -/
theorem card_points_zmod (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    Nat.card (Ecm (ZMod p)).toAffine.Point = p + 1 := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have := card_points (F := ZMod p) hF (by rw [ZMod.card]; exact hp)
  rwa [ZMod.card] at this

/-! ### General odd cubic `y² = x³ + c x` -/

theorem sum_quadraticChar_odd_cubic (hF : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3) (c : F) :
    ∑ x : F, quadraticChar F (x ^ 3 + c * x) = 0 := by
  have h1 : ∑ x : F, quadraticChar F (x ^ 3 + c * x)
      = ∑ x : F, quadraticChar F ((-x) ^ 3 + c * (-x)) :=
    (Fintype.sum_equiv (Equiv.neg F) _ _ (fun _ => rfl)).symm
  have h2 : ∀ x : F, quadraticChar F ((-x) ^ 3 + c * (-x)) = - quadraticChar F (x ^ 3 + c * x) := by
    intro x
    rw [show (-x) ^ 3 + c * -x = (-1) * (x ^ 3 + c * x) by ring, map_mul, quadraticChar_neg_one hF,
      ZMod.χ₄_nat_three_mod_four h3]
    ring
  rw [Finset.sum_congr rfl (fun x _ => h2 x), Finset.sum_neg_distrib] at h1
  linarith

theorem card_affine_solutions_c (hF : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3) (c : F) :
    (#{xy : F × F | xy.2 ^ 2 = xy.1 ^ 3 + c * xy.1} : ℤ) = Fintype.card F := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  push_cast
  have hfib : ∀ x : F, (#{xy ∈ ({xy : F × F | xy.2 ^ 2 = xy.1 ^ 3 + c * xy.1} : Finset (F × F)) |
      xy.1 = x} : ℤ) = quadraticChar F (x ^ 3 + c * x) + 1 := by
    intro x
    rw [← quadraticChar_card_sqrts hF (x ^ 3 + c * x)]
    congr 1
    refine Finset.card_bij (fun xy _ => xy.2) ?_ ?_ ?_
    · intro xy hxy
      simp only [mem_filter, mem_univ, true_and] at hxy
      simp only [Set.mem_toFinset, Set.mem_ofPred_eq]
      rw [← hxy.2]; exact hxy.1
    · intro a ha b hb hab
      simp only [mem_filter, mem_univ, true_and] at ha hb
      exact Prod.ext (ha.2.trans hb.2.symm) hab
    · intro y hy
      simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hy
      exact ⟨(x, y), by simp [hy], rfl⟩
  rw [Finset.sum_congr rfl (fun x _ => hfib x), Finset.sum_add_distrib,
    sum_quadraticChar_odd_cubic hF h3 c]
  simp

/-- `#E(F) = #F + 1` for `E : y² = x³ + c x` (`c ≠ 0`) when `#F ≡ 3 (mod 4)`. -/
theorem card_points_c (hF : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3) {c : F} (hc : c ≠ 0) :
    Nat.card (Ecx c).toAffine.Point = Fintype.card F + 1 := by
  have := Ecx_isElliptic (F := F) hF hc
  have e := Affine.nonsingularPointEquivSubtype (W' := (Ecx c).toAffine)
    (p := fun _ => True) trivial
  have e2 : (Ecx c).toAffine.Point ≃
      WithZero {xy : F × F // xy.2 ^ 2 = xy.1 ^ 3 + c * xy.1} :=
    (Equiv.subtypeUnivEquiv (fun _ => trivial)).symm.trans <| e.trans <|
      Equiv.optionCongr <| Equiv.subtypeEquivRight fun xy => by
        simp only [exists_prop, and_true]
        rw [← Affine.equation_iff_nonsingular, Ecx_equation_iff]
  rw [Nat.card_congr e2]
  change Nat.card (Option _) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype]
  have := card_affine_solutions_c hF h3 c
  omega

end BsdB
