import BSDTrackA.FamilyL
import BSDTrackA.CM32Coeff

/-!
# Dirichlet coefficients of the twisted family: `cn n m = J(m | n) · cfun m`

`Ln n` is the Dirichlet series of `cn n`, and `cn n` satisfies the Hecke relations of the
congruent-number curve `y² = x³ - n² x` (`n` odd squarefree).
-/

namespace BSDTrackA.Family

open CM32

variable {n : ℕ}

/-- The coefficients. -/
noncomputable def cn (n m : ℕ) : ℤ := jacobiSym m n * cfun m

lemma cn_eq_sum (n m : ℕ) : cn n m = ∑ x ∈ (box m).filter (fun x ↦ nrm x = m), acon n x := by
  rw [cn, cfun_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.mem_filter] at hx
  rw [acon, hx.2, mul_comm]

/-- **`Ln n` is the Dirichlet series of `cn n`** for `Re s > 3/2`. -/
theorem hasSum_cn (hsq : Squarefree n) (hn : Odd n) {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun m : ℕ ↦ (cn n m : ℂ) / (m : ℂ) ^ s) (Ln n hsq hn s) := by
  have h := (hasSum_Ln hsq hn hs).tsum_fiberwise (fun x ↦ (nrm x).toNat)
  refine h.congr_fun fun m ↦ ?_
  have hset : (fun x : ℤ × ℤ ↦ (nrm x).toNat) ⁻¹' {m} =
      ↑((box m).filter (fun x ↦ nrm x = m)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_filter, Set.mem_setOf_eq]
    have h0 := nrm_nonneg x
    constructor
    · intro hx
      have hx' : nrm x = m := by omega
      refine ⟨?_, hx'⟩
      have := abs_le_of_sq_add_sq (n := m) (a := x.1) (b := x.2) hx'
      have := abs_le_of_sq_add_sq (n := m) (a := x.2) (b := x.1) (by rw [← hx', nrm]; ring)
      simp only [box, Finset.mem_product, Finset.mem_Icc]
      tauto
    · rintro ⟨_, hx⟩; rw [hx]; simp
  rw [hset, Finset.tsum_subtype' _ (fun x ↦ (acon n x : ℂ) / (nrm x : ℂ) ^ s), cn_eq_sum,
    Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.mem_filter] at hx
  rw [hx.2]; push_cast; rfl

/-! ### Hecke relations -/

theorem cn_one (n : ℕ) : cn n 1 = 1 := by simp [cn, cfun_one, jacobiSym.one_left]

theorem cn_mul (n : ℕ) {a b : ℕ} (h : a.Coprime b) : cn n (a * b) = cn n a * cn n b := by
  rw [cn, cn, cn, cfun_mul h]; push_cast; rw [jacobiSym.mul_left]; ring

lemma jacobi_sq_one {p : ℕ} (hp : p.Prime) (hpn : ¬ p ∣ n) : jacobiSym p n ^ 2 = 1 := by
  apply jacobiSym.sq_one
  have : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp).2 hpn
  simpa [Int.gcd, Nat.Coprime] using this

theorem cn_bad (hn : Odd n) (p : ℕ) (hp : p.Prime) (hpn : p ∣ 2 * n) (k : ℕ) :
    cn n (p ^ (k + 1)) = 0 := by
  rcases (Nat.Prime.dvd_mul hp).1 hpn with h2 | h
  · have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2
    subst this
    simp [cn, cfun_two_pow]
  · have hn0 : n ≠ 0 := by rintro rfl; simp at hn
    have : jacobiSym ((p : ℤ) ^ (k + 1)) n = 0 := by
      rw [jacobiSym.eq_zero_iff]
      refine ⟨hn0, ?_⟩
      intro hg
      have hc : Nat.Coprime (p ^ (k + 1)) n := by
        rw [show (p : ℤ) ^ (k + 1) = ((p ^ (k + 1) : ℕ) : ℤ) by push_cast; rfl] at hg
        simpa [Int.gcd, Nat.Coprime] using hg
      exact (Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.Coprime.coprime_dvd_left
        (dvd_pow_self p (Nat.succ_ne_zero k)) hc) h
    simp [cn, this]

theorem cn_prime_three (p : ℕ) (hp : p.Prime) (hp3 : p % 4 = 3) (hpn : ¬ p ∣ n) :
    cn n p = 0 ∧ ∀ k, cn n (p ^ (k + 2)) = -(p : ℤ) * cn n (p ^ k) := by
  obtain ⟨h1, h2⟩ := cfun_prime_three p hp hp3
  refine ⟨by simp [cn, h1], fun k ↦ ?_⟩
  have hJ := jacobi_sq_one hp hpn
  simp only [cn, h2, Nat.cast_pow, jacobiSym.pow_left]
  rw [pow_add]
  linear_combination (-(p : ℤ) * jacobiSym p n ^ k * cfun (p ^ k)) * hJ

theorem cn_prime_one (hn : Odd n) (p : ℕ) (hp : p.Prime) (hp1 : p % 4 = 1) (hpn : ¬ p ∣ n) :
    (∃ a m : ℤ, (p : ℤ) = a ^ 2 + 4 * m ^ 2 ∧ a % 4 = 1 ∧
      cn n p = jacobiSym n p * (2 * (-1) ^ m.natAbs * a)) ∧
    ∀ k, cn n (p ^ (k + 2)) = cn n p * cn n (p ^ (k + 1)) - (p : ℤ) * cn n (p ^ k) := by
  obtain ⟨⟨a, m, hpa, ha, hc⟩, hrec⟩ := cfun_prime_one p hp hp1
  have hJ := jacobi_sq_one hp hpn
  have hrecip : jacobiSym p n = jacobiSym n p :=
    jacobiSym.quadratic_reciprocity_one_mod_four hp1 hn
  refine ⟨⟨a, m, hpa, ha, ?_⟩, fun k ↦ ?_⟩
  · rw [cn, hc, hrecip]
  · simp only [cn, hrec, Nat.cast_pow, jacobiSym.pow_left]
    rw [pow_add, pow_succ]
    linear_combination (-(p : ℤ) * jacobiSym p n ^ k * cfun (p ^ k)) * hJ

end BSDTrackA.Family
