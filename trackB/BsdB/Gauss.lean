import BsdB.Jacobsthal
import BsdB.EightDvd

/-!
# Track B, step 6: Gauss's formula for `#E(𝔽_p)`, `E : y² = x³ - x`, `p ≡ 1 (mod 4)`

`#E(𝔽_p) = p + 1 - 2 (-1)^m a` where `p = a² + 4 m²` with `a ≡ 1 (mod 4)`.
Proof: Jacobsthal's identity gives `p = s² + t²` with `2s = ∑ χ(x³ - x)`; the
`ℤ/4 × ℤ/2 ⊂ E(𝔽_p)` gives `8 ∣ #E(𝔽_p)`, which fixes parity and sign.
-/

namespace BsdB

open Finset WeierstrassCurve

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- General point count: `#E(F) = #F + 1 + ∑ₓ χ(x³ + c x)`. -/
theorem card_points_sum (hF : ringChar F ≠ 2) {c : F} (hc : c ≠ 0) :
    (Nat.card (Ecx c).toAffine.Point : ℤ) =
      Fintype.card F + 1 + ∑ x : F, quadraticChar F (x ^ 3 + c * x) := by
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
  change ((Nat.card (Option _) : ℕ) : ℤ) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype]
  push_cast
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
  rw [Finset.sum_congr rfl (fun x _ => hfib x), Finset.sum_add_distrib]
  simp
  ring

lemma sum_eq_jac (c : F) :
    ∑ x : F, quadraticChar F (x ^ 3 + c * x) = jac c := by
  unfold jac
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← map_mul]; congr 1; ring

lemma cast8 {p s t k : ℤ} (hpst : p = s ^ 2 + t ^ 2) (hk : p + 1 + 2 * s = 8 * k) :
    ((s : ZMod 8) ^ 2 + (t : ZMod 8) ^ 2 + 1 + 2 * (s : ZMod 8)) = 0 := by
  have := congrArg (Int.cast : ℤ → ZMod 8) hk
  rw [hpst] at this
  push_cast at this
  rw [this, show (8 : ZMod 8) = 0 from rfl, zero_mul]

/-- Parity bookkeeping: if `p = s² + t²` and `8 ∣ p + 1 + 2s`, then `p = a² + 4m²`
with `a ≡ 1 (mod 4)` and `-2s = 2 (-1)^m a`. -/
lemma gauss_parity {p s t : ℤ} (hpst : p = s ^ 2 + t ^ 2) (h8 : 8 ∣ p + 1 + 2 * s) :
    ∃ a m : ℤ, p = a ^ 2 + 4 * m ^ 2 ∧ a % 4 = 1 ∧ -2 * s = 2 * (-1) ^ m.natAbs * a := by
  obtain ⟨k, hk⟩ := h8
  have h0 := cast8 hpst hk
  rcases Int.even_or_odd s with ⟨u, hu⟩ | ⟨u, hu⟩
  · exfalso
    subst hu
    push_cast at h0
    generalize (u : ZMod 8) = U at h0
    generalize (t : ZMod 8) = V at h0
    revert U V; decide
  rcases Int.even_or_odd t with ⟨w, hw⟩ | ⟨w, hw⟩
  swap
  · exfalso
    subst hu hw
    push_cast at h0
    generalize (u : ZMod 8) = U at h0
    generalize (w : ZMod 8) = V at h0
    revert U V; decide
  subst hu hw
  rcases Int.even_or_odd w with ⟨r, hr⟩ | ⟨r, hr⟩ <;>
    rcases Int.even_or_odd u with ⟨q, hq⟩ | ⟨q, hq⟩ <;> subst hr hq
  · exfalso
    push_cast at h0
    generalize (q : ZMod 8) = U at h0
    generalize (r : ZMod 8) = V at h0
    revert U V; decide
  · refine ⟨-(2 * (2 * q + 1) + 1), r + r, by rw [hpst]; ring, by omega, ?_⟩
    have : (r + r).natAbs = 2 * r.natAbs := by omega
    rw [this, pow_mul]; norm_num; ring
  · refine ⟨2 * (q + q) + 1, 2 * r + 1, by rw [hpst]; ring, by omega, ?_⟩
    have : Odd (2 * r + 1).natAbs := by
      rw [Int.natAbs_odd]; exact ⟨r, rfl⟩
    rw [this.neg_one_pow]; ring
  · exfalso
    push_cast at h0
    generalize (q : ZMod 8) = U at h0
    generalize (r : ZMod 8) = V at h0
    revert U V; decide

/-- **Gauss's formula** for `y² = x³ - x` over `𝔽_p`, `p ≡ 1 (mod 4)`:
`#E(𝔽_p) = p + 1 - 2 (-1)^m a` where `p = a² + 4 m²`, `a ≡ 1 (mod 4)`. -/
theorem gauss_E₃ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    ∃ a m : ℤ, (p : ℤ) = a ^ 2 + 4 * m ^ 2 ∧ a % 4 = 1 ∧
      (Nat.card (EF (ZMod p)).Point : ℤ) = p + 1 - 2 * (-1) ^ m.natAbs * a := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hsq : IsSquare (-1 : ZMod p) := FiniteField.isSquare_neg_one_iff.mpr (by
    rw [ZMod.card]; omega)
  obtain ⟨i, hi'⟩ := hsq
  have hi : i ^ 2 = -1 := by rw [sq]; exact hi'.symm
  obtain ⟨b, hb⟩ := quadraticChar_exists_neg_one hF
  have hJ := jacobsthal hF ⟨i, hi'⟩ hb
  rw [ZMod.card] at hJ
  have hcard := card_points_sum (F := ZMod p) hF (c := -1) (by norm_num)
  rw [ZMod.card, sum_eq_jac] at hcard
  have hi0 : i ≠ 0 := by rintro rfl; simp at hi
  have hJneg : jac (-1 : ZMod p) = quadraticChar (ZMod p) i * jac (1 : ZMod p) := by
    rw [show (-1 : ZMod p) = 1 * i ^ 2 by rw [hi]; ring, jac_mul_sq 1 hi0]
  have hJsq : jac (-1 : ZMod p) ^ 2 = jac (1 : ZMod p) ^ 2 := by
    rw [hJneg, mul_pow, quadraticChar_sq_one hi0, one_mul]
  set S := jac (-1 : ZMod p)
  set T := jac b
  have h4 : S ^ 2 + T ^ 2 = 4 * p := by rw [hJsq]; exact hJ
  -- `S` and `T` are even
  have hSe : Even S ∧ Even T := by
    rcases Int.even_or_odd S with ⟨u, hu⟩ | ⟨u, hu⟩ <;>
      rcases Int.even_or_odd T with ⟨w, hw⟩ | ⟨w, hw⟩
    · exact ⟨⟨u, hu⟩, ⟨w, hw⟩⟩
    · exfalso; rw [hu, hw] at h4
      have : 2 * (2 * u ^ 2 + 2 * w ^ 2 + 2 * w - 2 * p) = -1 := by nlinarith
      omega
    · exfalso; rw [hu, hw] at h4
      have : 2 * (2 * u ^ 2 + 2 * w ^ 2 + 2 * u - 2 * p) = -1 := by nlinarith
      omega
    · exfalso; rw [hu, hw] at h4
      have : 4 * (u ^ 2 + w ^ 2 + u + w - p) = -2 := by nlinarith
      omega
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := hSe
  have hpst : (p : ℤ) = s ^ 2 + t ^ 2 := by
    have : 4 * (p : ℤ) = 4 * (s ^ 2 + t ^ 2) := by rw [← h4, hs, ht]; ring
    linarith
  -- `8 ∣ #E`
  have h8 := eight_dvd_card (F := ZMod p) hF hi
  have h8' : (8 : ℤ) ∣ p + 1 + 2 * s := by
    have : (8 : ℤ) ∣ (Nat.card (EF (ZMod p)).Point : ℤ) := by exact_mod_cast h8
    rw [show (EF (ZMod p)) = (Ecx (-1 : ZMod p)).toAffine from rfl, hcard, hs] at this
    convert this using 1; ring
  obtain ⟨a, m, h1, h2, h3⟩ := gauss_parity hpst h8'
  refine ⟨a, m, h1, h2, ?_⟩
  rw [show (EF (ZMod p)) = (Ecx (-1 : ZMod p)).toAffine from rfl, hcard, hs]
  linarith

end BsdB
