import BSDTrackA.FamilyEvenL
import BSDTrackA.FamilyCoeff

/-!
# Dirichlet coefficients for `y² = x³ - (2m)² x`: `ce m k = χ₈(k) · J(k | m) · cfun k`

`LnE m` is the Dirichlet series of `ce m`, and `ce m` satisfies the Hecke relations of
`y² = x³ - (2m)² x` in the form required by Track B's `LFunction_ECN_eq_of (2m)`.
-/

namespace BSDTrackA.Family

open CM32

variable {m : ℕ}

/-- The coefficients. -/
noncomputable def ce (m k : ℕ) : ℤ := c8 k * cn m k

lemma ch8_mul : ∀ a b : ZMod 8, ch8 (a * b) = ch8 a * ch8 b := by decide

lemma c8_mul (a b : ℤ) : c8 (a * b) = c8 a * c8 b := by
  unfold c8; push_cast; exact ch8_mul _ _

lemma c8_one : c8 1 = 1 := by decide

lemma c8_pow (a : ℤ) (k : ℕ) : c8 (a ^ k) = c8 a ^ k := by
  induction k with
  | zero => simp [c8_one]
  | succ k ih => rw [pow_succ, c8_mul, ih, pow_succ]

lemma c8_eq_jacobi {p : ℕ} (hp : Odd p) : c8 p = jacobiSym 2 p := by
  rw [jacobiSym.at_two hp, c8]
  have : ∀ a : ZMod 8, ch8 a = ZMod.χ₈ a := by decide
  rw [this]; push_cast; rfl

lemma c8_sq_of_odd {p : ℕ} (hp : Odd p) : c8 p ^ 2 = 1 := by
  rw [c8_eq_jacobi hp]
  exact jacobiSym.sq_one (by simpa [Int.gcd, Nat.Coprime] using Nat.coprime_two_left.2 hp)

lemma ce_eq_sum (m k : ℕ) : ce m k = ∑ x ∈ (box k).filter (fun x ↦ nrm x = k), acoE m x := by
  rw [ce, cn_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.mem_filter] at hx
  rw [acon, acoE, hx.2]; ring

/-- **`LnE m` is the Dirichlet series of `ce m`** for `Re s > 3/2`. -/
theorem hasSum_ce (hsq : Squarefree m) (hm : Odd m) {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun k : ℕ ↦ (ce m k : ℂ) / (k : ℂ) ^ s) (LnE m hsq hm s) := by
  have h := (hasSum_LnE hsq hm hs).tsum_fiberwise (fun x ↦ (nrm x).toNat)
  refine h.congr_fun fun k ↦ ?_
  have hset : (fun x : ℤ × ℤ ↦ (nrm x).toNat) ⁻¹' {k} =
      ↑((box k).filter (fun x ↦ nrm x = k)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_filter, Set.mem_setOf_eq]
    have h0 := nrm_nonneg x
    constructor
    · intro hx
      have hx' : nrm x = k := by omega
      refine ⟨?_, hx'⟩
      have := abs_le_of_sq_add_sq (n := k) (a := x.1) (b := x.2) hx'
      have := abs_le_of_sq_add_sq (n := k) (a := x.2) (b := x.1) (by rw [← hx', nrm]; ring)
      simp only [box, Finset.mem_product, Finset.mem_Icc]
      tauto
    · rintro ⟨_, hx⟩; rw [hx]; simp
  rw [hset, Finset.tsum_subtype' _ (fun x ↦ (acoE m x : ℂ) / (nrm x : ℂ) ^ s), ce_eq_sum,
    Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.mem_filter] at hx
  rw [hx.2]; push_cast; rfl

/-! ### Hecke relations -/

theorem ce_one (m : ℕ) : ce m 1 = 1 := by simp [ce, cn_one, c8_one]

theorem ce_mul (m : ℕ) {a b : ℕ} (h : a.Coprime b) : ce m (a * b) = ce m a * ce m b := by
  rw [ce, ce, ce, cn_mul m h]; push_cast; rw [c8_mul]; ring

theorem ce_bad (hm : Odd m) (p : ℕ) (hp : p.Prime) (hpn : p ∣ 2 * (2 * m)) (k : ℕ) :
    ce m (p ^ (k + 1)) = 0 := by
  have : p ∣ 2 * m := by
    rcases (Nat.Prime.dvd_mul hp).1 hpn with h2 | h
    · exact dvd_mul_of_dvd_left h2 m
    · exact h
  simp [ce, cn_bad hm p hp this k]

theorem ce_prime_three (p : ℕ) (hp : p.Prime) (hp3 : p % 4 = 3) (hpn : ¬ p ∣ 2 * m) :
    ce m p = 0 ∧ ∀ k, ce m (p ^ (k + 2)) = -(p : ℤ) * ce m (p ^ k) := by
  have hpm : ¬ p ∣ m := fun h ↦ hpn (dvd_mul_of_dvd_right h 2)
  have hodd : Odd p := hp.odd_of_ne_two (by rintro rfl; norm_num at hp3)
  obtain ⟨h1, h2⟩ := cn_prime_three (n := m) p hp hp3 hpm
  refine ⟨by simp [ce, h1], fun k ↦ ?_⟩
  have hc := c8_sq_of_odd hodd
  simp only [ce, h2, Nat.cast_pow, c8_pow]
  rw [pow_add]
  linear_combination (-(p : ℤ) * c8 p ^ k * cn m (p ^ k)) * hc

theorem ce_prime_one (hm : Odd m) (p : ℕ) (hp : p.Prime) (hp1 : p % 4 = 1)
    (hpn : ¬ p ∣ 2 * m) :
    (∃ a b : ℤ, (p : ℤ) = a ^ 2 + 4 * b ^ 2 ∧ a % 4 = 1 ∧
      ce m p = jacobiSym ((2 * m : ℕ) : ℤ) p * (2 * (-1) ^ b.natAbs * a)) ∧
    ∀ k, ce m (p ^ (k + 2)) = ce m p * ce m (p ^ (k + 1)) - (p : ℤ) * ce m (p ^ k) := by
  have hpm : ¬ p ∣ m := fun h ↦ hpn (dvd_mul_of_dvd_right h 2)
  have hodd : Odd p := hp.odd_of_ne_two (by rintro rfl; norm_num at hp1)
  obtain ⟨⟨a, b, hpa, ha, hc⟩, hrec⟩ := cn_prime_one hm p hp hp1 hpm
  have hc8 := c8_sq_of_odd hodd
  refine ⟨⟨a, b, hpa, ha, ?_⟩, fun k ↦ ?_⟩
  · rw [ce, hc, c8_eq_jacobi hodd, show ((2 * m : ℕ) : ℤ) = 2 * (m : ℤ) by push_cast; rfl,
      jacobiSym.mul_left]
    ring
  · simp only [ce, hrec, Nat.cast_pow, c8_pow]
    rw [pow_add, pow_succ]
    linear_combination (-(p : ℤ) * c8 p ^ k * cn m (p ^ k)) * hc8

end BSDTrackA.Family
