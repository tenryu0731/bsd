import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Int.Lemmas
import BsdB.LFunctionCoeff

/-!
# Track B: uniqueness of `p = a² + 4m²` with `a ≡ 1 (mod 4)`

Elementary proof (Euler's argument): if `p = a² + 4m² = b² + 4n²`, then `p` divides
`(2an - 2mb)(2an + 2mb) = p (a² - b²)`, and the Brahmagupta–Fibonacci identity forces either
`a² = b²` or `p = a² + b²`; the latter is impossible modulo 4.
-/

namespace BsdB

/-- If `X² + Y² = p²` and `p ∣ X` for a prime `p`, then `X = 0` or `Y = 0`. -/
lemma zero_or_zero_of_sq_add_sq {p : ℤ} (hp : Prime p) {X Y : ℤ}
    (h : X ^ 2 + Y ^ 2 = p ^ 2) (hX : p ∣ X) : X = 0 ∨ Y = 0 := by
  obtain ⟨α, rfl⟩ := hX
  have hY2 : p ^ 2 ∣ Y ^ 2 := ⟨1 - α ^ 2, by linear_combination h⟩
  have hY : p ∣ Y := by
    rw [Int.pow_dvd_pow_iff two_ne_zero] at hY2
    exact hY2
  obtain ⟨β, rfl⟩ := hY
  have hp0 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
  have h1 : α ^ 2 + β ^ 2 = 1 := by
    apply mul_left_cancel₀ hp0
    linear_combination h
  by_cases hα : α = 0
  · left; simp [hα]
  · right
    have : 1 ≤ α ^ 2 := by
      have := sq_pos_of_ne_zero hα
      omega
    have hβ : β ^ 2 = 0 := by nlinarith [sq_nonneg β]
    simp [pow_eq_zero_iff two_ne_zero |>.mp hβ]

/-- Either `a² = b²` or `p = a² + b²`. -/
lemma sq_eq_or_sum {p : ℕ} (hp : p.Prime) {a m b n : ℤ}
    (h1 : (p : ℤ) = a ^ 2 + 4 * m ^ 2) (h2 : (p : ℤ) = b ^ 2 + 4 * n ^ 2) :
    a ^ 2 = b ^ 2 ∨ (p : ℤ) = a ^ 2 + b ^ 2 := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hprod : (2 * a * n - 2 * m * b) * (2 * a * n + 2 * m * b) = (p : ℤ) * (a ^ 2 - b ^ 2) := by
    linear_combination (-a ^ 2) * h2 + b ^ 2 * h1
  -- from `X = 0` (i.e. `a n = ± m b`) we get `a² = b²`
  have fromX : ∀ s : ℤ, s ^ 2 = 1 → a * n = s * m * b → a ^ 2 = b ^ 2 := by
    intro s hs hX
    have : (p : ℤ) * a ^ 2 = p * b ^ 2 := by
      have e : (a * n) ^ 2 = (s * m * b) ^ 2 := by rw [hX]
      linear_combination 4 * e + a ^ 2 * h2 - b ^ 2 * h1 + 4 * m ^ 2 * b ^ 2 * hs
    exact mul_left_cancel₀ hp0 this
  -- from `Y = 0` (i.e. `a b = ± 4 m n`) we get `p = a² + b²`
  have fromY : ∀ s : ℤ, s ^ 2 = 1 → a * b = s * (4 * m * n) → (p : ℤ) = a ^ 2 + b ^ 2 := by
    intro s hs hY
    have : (p : ℤ) * p = p * (a ^ 2 + b ^ 2) := by
      have e : (a * b) ^ 2 = (s * (4 * m * n)) ^ 2 := by rw [hY]
      linear_combination (-e) + (p - b ^ 2) * h1 + (a ^ 2 + 4 * m ^ 2 - 0) * h2 -
        (a ^ 2 + 4 * m ^ 2) * h2 + (4 * m ^ 2) * h2 - 16 * m ^ 2 * n ^ 2 * hs
    exact mul_left_cancel₀ hp0 this
  rcases hpz.dvd_or_dvd ⟨_, hprod⟩ with hd | hd
  · have hsq : (2 * a * n - 2 * m * b) ^ 2 + (a * b + 4 * m * n) ^ 2 = (p : ℤ) ^ 2 := by
      rw [sq (p : ℤ)]; nth_rewrite 1 [h1]; rw [h2]; ring
    rcases zero_or_zero_of_sq_add_sq hpz hsq hd with h | h
    · left; exact fromX 1 (by norm_num) (by linarith)
    · right; exact fromY (-1) (by norm_num) (by linear_combination h)
  · have hsq : (2 * a * n + 2 * m * b) ^ 2 + (a * b - 4 * m * n) ^ 2 = (p : ℤ) ^ 2 := by
      rw [sq (p : ℤ)]; nth_rewrite 1 [h1]; rw [h2]; ring
    rcases zero_or_zero_of_sq_add_sq hpz hsq hd with h | h
    · left; exact fromX (-1) (by norm_num) (by linarith)
    · right; exact fromY 1 (by norm_num) (by linear_combination h)

/-- **Uniqueness of the representation `p = a² + 4m²` with `a ≡ 1 (mod 4)`.** -/
theorem sum_sq_unique {p : ℕ} (hp : p.Prime) {a m b n : ℤ}
    (h1 : (p : ℤ) = a ^ 2 + 4 * m ^ 2) (h2 : (p : ℤ) = b ^ 2 + 4 * n ^ 2)
    (ha : a % 4 = 1) (hb : b % 4 = 1) : a = b ∧ m.natAbs = n.natAbs := by
  rcases sq_eq_or_sum hp h1 h2 with h | h
  · have hab : a = b := by
      have : (a - b) * (a + b) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      · linarith
      · omega
    subst hab
    refine ⟨rfl, Int.natAbs_eq_iff_sq_eq.mpr ?_⟩
    linarith
  · exfalso
    obtain ⟨k, rfl⟩ : ∃ k, a = 4 * k + 1 := ⟨a / 4, by omega⟩
    obtain ⟨l, rfl⟩ : ∃ l, b = 4 * l + 1 := ⟨b / 4, by omega⟩
    have e : (1 : ℤ) = 4 * (m ^ 2 - 4 * l ^ 2 - 2 * l) := by linear_combination h1 - h
    generalize m ^ 2 - 4 * l ^ 2 - 2 * l = z at e
    omega

open WeierstrassCurve in
/-- Version of `LFunction_E₃_eq_of` where at `p ≡ 1 (mod 4)` it suffices to know
`c p = 2 (-1)^m a` for **one** representation `p = a² + 4m²`, `a ≡ 1 (mod 4)`. -/
theorem LFunction_E₃_eq_of' (c : ℕ → ℤ) (hc1 : c 1 = 1)
    (hcmul : ∀ m n, Nat.Coprime m n → c (m * n) = c m * c n)
    (h2 : ∀ k, c (2 ^ (k + 1)) = 0)
    (h3 : ∀ p : ℕ, p.Prime → p % 4 = 3 →
      c p = 0 ∧ ∀ k, c (p ^ (k + 2)) = -(p : ℤ) * c (p ^ k))
    (h1 : ∀ p : ℕ, p.Prime → p % 4 = 1 →
      (∃ a m : ℤ, (p : ℤ) = a ^ 2 + 4 * m ^ 2 ∧ a % 4 = 1 ∧ c p = 2 * (-1) ^ m.natAbs * a) ∧
      ∀ k, c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - (p : ℤ) * c (p ^ k)) :
    ∀ n, 0 < n → E₃.LFunction n = c n := by
  refine LFunction_E₃_eq_of c hc1 hcmul h2 h3 fun p hp h4 ↦ ⟨fun a m ha hm ↦ ?_, (h1 p hp h4).2⟩
  obtain ⟨b, n, hb, hn, hc⟩ := (h1 p hp h4).1
  obtain ⟨rfl, hmn⟩ := sum_sq_unique hp hb ha hn hm
  rw [hc, hmn]

end BsdB
