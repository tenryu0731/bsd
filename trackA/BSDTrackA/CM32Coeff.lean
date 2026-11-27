import BSDTrackA.CM32Hecke
import BSDTrackA.CM32Dirichlet

/-!
# The Dirichlet coefficients `cfun n = Re (C n)`

* `cfun` satisfies the Hecke relations (multiplicative, prime-power recursions, values at primes);
* `hasSum_cfun`: `Lk s = ∑ cfun n / n^s` for `Re s > 3/2`.
-/

open Zsqrtd Complex

namespace BSDTrackA.CM32

/-- The `n`-th Dirichlet coefficient of the level-32 newform. -/
noncomputable def cfun (n : ℕ) : ℤ := (C n).re

lemma re_mul_of_im_eq_zero {x y : GaussianInt} (hx : x.im = 0) : (x * y).re = x.re * y.re := by
  rw [Zsqrtd.re_mul, hx]; ring

theorem cfun_one : cfun 1 = 1 := by simp [cfun, C_one]

theorem cfun_mul {m n : ℕ} (h : m.Coprime n) : cfun (m * n) = cfun m * cfun n := by
  rw [cfun, C_mul_of_coprime h, re_mul_of_im_eq_zero (C_im m)]; rfl

theorem cfun_two_pow (k : ℕ) : cfun (2 ^ (k + 1)) = 0 := by simp [cfun, C_two_pow]

theorem cfun_prime_three (p : ℕ) (hp : p.Prime) (hp3 : p % 4 = 3) :
    cfun p = 0 ∧ ∀ k, cfun (p ^ (k + 2)) = -(p : ℤ) * cfun (p ^ k) := by
  haveI := Fact.mk hp
  obtain ⟨h1, h2⟩ := C_prime_three (p := p) hp3
  refine ⟨by simp [cfun, h1], fun k ↦ ?_⟩
  rw [cfun, h2, re_mul_of_im_eq_zero (by simp)]
  simp [cfun]

lemma neg_one_pow_natAbs_int (m : ℤ) : (-1 : ℤ) ^ m.natAbs = if m % 2 = 0 then 1 else -1 := by
  rcases Int.emod_two_eq_zero_or_one m with h | h
  · rw [if_pos h]; exact Even.neg_one_pow (Int.natAbs_even.2 (Int.even_iff.2 h))
  · rw [if_neg (by omega)]; exact Odd.neg_one_pow (Int.natAbs_odd.2 (Int.odd_iff.2 h))

theorem cfun_prime_one (p : ℕ) (hp : p.Prime) (hp1 : p % 4 = 1) :
    (∃ a m : ℤ, (p : ℤ) = a ^ 2 + 4 * m ^ 2 ∧ a % 4 = 1 ∧ cfun p = 2 * (-1) ^ m.natAbs * a) ∧
      ∀ k, cfun (p ^ (k + 2)) = cfun p * cfun (p ^ (k + 1)) - (p : ℤ) * cfun (p ^ k) := by
  haveI := Fact.mk hp
  obtain ⟨π, hπ, hn⟩ := exists_primary_norm_prime (p := p) hp1
  constructor
  · have hre : cfun p = 2 * π.re := by
      rw [cfun, C_prime_eq hπ hn, Zsqrtd.re_add, Zsqrtd.re_star]; ring
    have hmod := (primary_iff_mod π).1 hπ
    have him : π.im % 2 = 0 := by omega
    set m := π.im / 2
    have hm : π.im = 2 * m := by omega
    have hpn : (p : ℤ) = π.re ^ 2 + π.im ^ 2 := by rw [← hn, GaussianInt.norm_eq]
    by_cases hme : m % 2 = 0
    · refine ⟨π.re, m, by rw [hpn, hm]; ring, by omega, ?_⟩
      rw [hre, neg_one_pow_natAbs_int, if_pos hme]; ring
    · refine ⟨-π.re, m, by rw [hpn, hm]; ring, by omega, ?_⟩
      rw [hre, neg_one_pow_natAbs_int, if_neg hme]; ring
  · intro k
    rw [cfun, C_prime_one_rec hπ hn hp1, Zsqrtd.re_sub, re_mul_of_im_eq_zero (C_im p),
      re_mul_of_im_eq_zero (by simp)]
    simp [cfun]

lemma toG_apply (x : ℤ × ℤ) : toG x = ⟨x.1, x.2⟩ := rfl

/-- `cfun n` as a lattice sum of `aco`. -/
lemma cfun_eq_sum (n : ℕ) :
    cfun n = ∑ x ∈ (box n).filter (fun x ↦ nrm x = n), aco x := by
  let reHom : GaussianInt →+ ℤ := ⟨⟨Zsqrtd.re, Zsqrtd.re_zero⟩, Zsqrtd.re_add⟩
  have : cfun n = ∑ α ∈ Pset n, α.re := by
    rw [cfun, C]; exact map_sum reHom _ _
  rw [this, Pset, Finset.sum_map, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [toG_apply, nrm, aco]
  by_cases h : x.1 ^ 2 + x.2 ^ 2 = (n : ℤ)
  · have hp := primary_iff_mod (⟨x.1, x.2⟩ : GaussianInt)
    simp only at hp
    simp only [h, true_and, if_true]
    by_cases h2 : x.1 % 2 = 0
    · rw [if_neg (by rw [hp]; omega), if_pos h2]
    · by_cases h4 : (x.1 + x.2) % 4 = 1
      · rw [if_pos (by rw [hp]; omega), if_neg h2, if_pos h4]
      · rw [if_neg (by rw [hp]; omega), if_neg h2, if_neg h4]
  · simp [h]

/-- **`Lk` is the Dirichlet series of `cfun`** for `Re s > 3/2`. -/
theorem hasSum_cfun {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun n : ℕ ↦ (cfun n : ℂ) / (n : ℂ) ^ s) (Lk s) := by
  have h := (hasSum_Lk hs).tsum_fiberwise (fun x ↦ (nrm x).toNat)
  refine h.congr_fun fun n ↦ ?_
  have hset : (fun x : ℤ × ℤ ↦ (nrm x).toNat) ⁻¹' {n} =
      ↑((box n).filter (fun x ↦ nrm x = n)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_filter, Set.mem_setOf_eq]
    have h0 := nrm_nonneg x
    constructor
    · intro hx
      have hx' : nrm x = n := by omega
      refine ⟨?_, hx'⟩
      have := abs_le_of_sq_add_sq (n := n) (a := x.1) (b := x.2) hx'
      have := abs_le_of_sq_add_sq (n := n) (a := x.2) (b := x.1) (by rw [← hx', nrm]; ring)
      simp only [box, Finset.mem_product, Finset.mem_Icc]
      tauto
    · rintro ⟨_, hx⟩; rw [hx]; simp
  rw [hset, Finset.tsum_subtype' _ (fun x ↦ (aco x : ℂ) / (nrm x : ℂ) ^ s), cfun_eq_sum,
    Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.mem_filter] at hx
  rw [hx.2]; push_cast; rfl

end BSDTrackA.CM32
