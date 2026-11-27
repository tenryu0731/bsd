import BSDTrackA.CM64Coeff
import BSDTrackA.Statement
import BSDTrackA.RankFormula
import BsdB.E1Coeff
import BsdB.RankZero

/-!
# The rank part of BSD for `y² = x³ + x` (conductor 64)

**Theorem** (`BSDTrackA.bsdRank_E₁`). `BSDRank BsdB.E₁`: the Hasse–Weil L-series of
`E : y² = x³ + x` (Mathlib's `WeierstrassCurve.LSeries`) has an entire continuation whose order of
vanishing at `s = 1` equals the Mordell–Weil rank of `E(ℚ)`, namely `0`.

Ingredients:
* Track A: the entire function `CM64.L₁` (Mellin transform of `thA (2t) · thD (8t)`, with `thD`
  Jacobi's self-dual theta function), `L₁ 1 ≠ 0` by positivity, and `L₁ s = ∑ c64 n / n^s`
  for `Re s > 3/2`, where `c64 n = χ₈ n · cfun n` is the twist by `χ₈` of the level-32 Hecke
  character sum. The twist comes from the sign flip `(p, q) ↦ ((-1)^{q/2} p, q)` on the lattice.
* Track B: `E(ℚ) = {O, (0,0)}` and `LFunction_E₁_eq_of'`.
-/

open WeierstrassCurve

namespace BSDTrackA

open CM32 CM64

namespace CM64

/-- The Dirichlet coefficients of `y² = x³ + x`: `χ₈ n · cfun n`. -/
noncomputable def c64 (n : ℕ) : ℤ := ZMod.χ₈ (n : ZMod 8) * cfun n

lemma c₁_eq (n : ℕ) : c₁ n = c64 n := by
  rw [c₁, c64, cfun_eq_sum, Finset.mul_sum]
  refine Finset.sum_nbij' flip flip (fun x hx ↦ mem_flip hx) (fun x hx ↦ mem_flip hx)
    (fun x _ ↦ flip_flip x) (fun x _ ↦ flip_flip x) ?_
  intro x hx
  have := aco₁_flip (n := n) (x := flip x) (by rw [nrm_flip]; exact (Finset.mem_filter.1 hx).2)
  rwa [flip_flip] at this

lemma chi_mul (m n : ℕ) :
    ZMod.χ₈ ((m * n : ℕ) : ZMod 8) = ZMod.χ₈ (m : ZMod 8) * ZMod.χ₈ (n : ZMod 8) := by
  push_cast; exact map_mul _ _ _

lemma chi_pow (p k : ℕ) : ZMod.χ₈ ((p ^ k : ℕ) : ZMod 8) = ZMod.χ₈ (p : ZMod 8) ^ k := by
  push_cast; exact map_pow _ _ _

lemma chi_sq_of_odd {p : ℕ} (hp : p % 2 = 1) : ZMod.χ₈ (p : ZMod 8) ^ 2 = 1 := by
  rw [ZMod.χ₈_nat_eq_if_mod_eight]; split_ifs <;> first | omega | norm_num

lemma chi_of_mod_four_eq_one {p : ℕ} (hp : p % 4 = 1) :
    ZMod.χ₈ (p : ZMod 8) = if p % 8 = 1 then 1 else -1 := by
  rw [ZMod.χ₈_nat_eq_if_mod_eight]; split_ifs <;> omega

theorem c64_one : c64 1 = 1 := by simp [c64, cfun_one]

theorem c64_mul {m n : ℕ} (h : m.Coprime n) : c64 (m * n) = c64 m * c64 n := by
  rw [c64, c64, c64, cfun_mul h, chi_mul]; ring

theorem c64_two_pow (k : ℕ) : c64 (2 ^ (k + 1)) = 0 := by simp [c64, cfun_two_pow]

theorem c64_prime_three (p : ℕ) (hp : p.Prime) (hp3 : p % 4 = 3) :
    c64 p = 0 ∧ ∀ k, c64 (p ^ (k + 2)) = -(p : ℤ) * c64 (p ^ k) := by
  obtain ⟨h1, h2⟩ := cfun_prime_three p hp hp3
  refine ⟨by simp [c64, h1], fun k ↦ ?_⟩
  have hsq := chi_sq_of_odd (p := p) (by omega)
  rw [c64, c64, h2, chi_pow, chi_pow, pow_add, hsq]; ring

theorem c64_prime_one (p : ℕ) (hp : p.Prime) (hp1 : p % 4 = 1) :
    (∃ a m : ℤ, (p : ℤ) = a ^ 2 + 4 * m ^ 2 ∧ a % 4 = 1 ∧
        c64 p = (if p % 8 = 1 then 1 else -1) * (2 * (-1) ^ m.natAbs * a)) ∧
      ∀ k, c64 (p ^ (k + 2)) = c64 p * c64 (p ^ (k + 1)) - (p : ℤ) * c64 (p ^ k) := by
  obtain ⟨⟨a, m, h1, h2, h3⟩, hrec⟩ := cfun_prime_one p hp hp1
  refine ⟨⟨a, m, h1, h2, by rw [c64, h3, chi_of_mod_four_eq_one hp1]⟩, fun k ↦ ?_⟩
  have hsq := chi_sq_of_odd (p := p) (by omega)
  rw [c64, c64, c64, c64, chi_pow, chi_pow, chi_pow, hrec]
  linear_combination (-(p : ℤ) * cfun (p ^ k) * ZMod.χ₈ (p : ZMod 8) ^ k) * hsq

theorem hasSum_c64 {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun n : ℕ ↦ (c64 n : ℂ) / (n : ℂ) ^ s) (L₁ s) := by
  simpa only [c₁_eq] using hasSum_c₁ hs

end CM64

lemma LFunction_E₁_eq_c64 : ∀ n, 0 < n → BsdB.E₁.LFunction n = c64 n :=
  BsdB.LFunction_E₁_eq_of' c64 c64_one (fun _ _ h ↦ c64_mul h) c64_two_pow
    c64_prime_three c64_prime_one

lemma LSeries_E₁_eq_L₁ {s : ℂ} (hs : 3 / 2 < s.re) : BsdB.E₁.LSeries s = L₁ s := by
  rw [WeierstrassCurve.LSeries]
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
  rw [LSeries_congr (g := fun n ↦ (c64 n : ℂ)) (fun {n} hn ↦ by
    simp [LFunction_E₁_eq_c64 n (Nat.pos_of_ne_zero hn)]) s]
  rw [LSeries, ← (hasSum_c64 hs).tsum_eq]
  congr 1
  funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term, Complex.zero_cpow hs0]
  · rw [LSeries.term_of_ne_zero hn.ne']

lemma mwRank_E₁ : mwRank BsdB.E₁ = 0 := finrank_eq_zero_of_finite _

/-- **The rank part of the Birch and Swinnerton-Dyer conjecture holds for `y² = x³ + x`.** -/
theorem bsdRank_E₁ : BSDRank BsdB.E₁ := by
  refine ⟨L₁, differentiable_L₁, fun s hs ↦ (LSeries_E₁_eq_L₁ hs).symm, ?_⟩
  rw [analyticOrderAt_L₁_one, mwRank_E₁]
  rfl

end BSDTrackA
