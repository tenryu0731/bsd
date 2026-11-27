import BSDTrackA.CM576Pos
import BSDTrackA.BSD64

/-!
# Dirichlet coefficients of `y² = x³ - 36x`

* Each rescaled product `A · thA (2A² t) · thD (2B² t)` (`A ∈ {1, -3}`, `B ∈ {2, 6}`) is the
  lattice sum of `aco₁` restricted to `A ∣ p`, `B ∣ q`;
* combining the four, `G₆` is the lattice sum of `aco₆ (p,q) = aco₁ (p,q) · ((p² + q²)/3)`;
* `hasSum_c576`: `L₆ s = ∑ c576 n / n^s` with `c576 n = (n/3) · χ₈ n · cfun n`.
-/

open Real Set Filter Complex

namespace BSDTrackA.CM576

open CM32 CM64

/-- The Legendre symbol `(m/3)` on integers. -/
def leg3z (m : ℤ) : ℤ := if m % 3 = 1 then 1 else if m % 3 = 2 then -1 else 0

/-- The Legendre symbol `(n/3)`. -/
def leg3 (n : ℕ) : ℤ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

lemma leg3z_natCast (n : ℕ) : leg3z n = leg3 n := by
  simp only [leg3z, leg3]; split_ifs <;> omega

lemma leg3_mul (m n : ℕ) : leg3 (m * n) = leg3 m * leg3 n := by
  simp only [leg3]
  rw [Nat.mul_mod]
  have := Nat.mod_lt m (by norm_num : 3 > 0)
  have := Nat.mod_lt n (by norm_num : 3 > 0)
  generalize m % 3 = a at *
  generalize n % 3 = b at *
  interval_cases a <;> interval_cases b <;> simp

lemma leg3_pow (p k : ℕ) : leg3 (p ^ k) = leg3 p ^ k := by
  induction k with
  | zero => simp [leg3]
  | succ k ih => rw [pow_succ, leg3_mul, ih, pow_succ]

lemma leg3_sq {p : ℕ} (hp : p % 3 ≠ 0) : leg3 p ^ 2 = 1 := by
  simp only [leg3]; split_ifs <;> first | omega | norm_num

/-- `aco₁` restricted to `A ∣ p`, `B ∣ q`. -/
def W (A B : ℤ) (x : ℤ × ℤ) : ℤ := if A ∣ x.1 ∧ B ∣ x.2 then aco₁ x else 0

lemma hasSum_W {A B : ℤ} (hA : A = 1 ∨ A = -3) (hB : B = 2 ∨ B = 6) {t : ℝ} (ht : 0 < t) :
    HasSum (fun x : ℤ × ℤ ↦ (W A B x : ℝ) * gw t x)
      (A * (thA (2 * A ^ 2 * t) * thD (2 * B ^ 2 * t))) := by
  have hA0 : A ≠ 0 := by rcases hA with rfl | rfl <;> norm_num
  have hB0 : B ≠ 0 := by rcases hB with rfl | rfl <;> norm_num
  set ψ : ℤ × ℤ → ℤ × ℤ := fun y ↦ (A * (4 * y.1 + 1), B * y.2)
  have hψ : Function.Injective ψ := by
    intro a b h
    simp only [ψ, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h1' := mul_left_cancel₀ hA0 h1
    have h2' := mul_left_cancel₀ hB0 h2
    ext <;> omega
  have hvan : ∀ x ∉ Set.range ψ, (W A B x : ℝ) * gw t x = 0 := by
    intro x hx
    simp only [W, aco₁]
    by_contra hne
    apply hx
    split_ifs at hne with h1 h2
    · obtain ⟨⟨j, hj⟩, ⟨m, hm⟩⟩ := h1
      refine ⟨((j - 1) / 4, m), ?_⟩
      simp only [ψ]
      ext
      · simp only
        rcases hA with rfl | rfl <;> omega
      · simp only; omega
    · simp at hne
    · simp at hne
  have hterm : ∀ y : ℤ × ℤ, (W A B (ψ y) : ℝ) * gw t (ψ y) =
      A * (((4 * y.1 + 1 : ℝ) * rexp (-π * (4 * y.1 + 1) ^ 2 * (2 * A ^ 2 * t))) *
        rexp (-π * (y.2 : ℝ) ^ 2 * (2 * B ^ 2 * t))) := by
    intro y
    simp only [W, aco₁, ψ, gw]
    rw [if_pos ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩, if_pos (by
      constructor
      · rcases hA with rfl | rfl <;> omega
      · rcases hB with rfl | rfl <;> omega)]
    have e : rexp (-π * (4 * y.1 + 1) ^ 2 * (2 * A ^ 2 * t)) *
        rexp (-π * (y.2 : ℝ) ^ 2 * (2 * B ^ 2 * t)) =
        rexp (-(2 * π * t) * (((A : ℝ) * (4 * y.1 + 1)) ^ 2 + ((B : ℝ) * y.2) ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    push_cast
    rw [mul_assoc (4 * (y.1 : ℝ) + 1), e]; ring
  have hsumu : Summable (fun x : ℤ × ℤ ↦ (W A B x : ℝ) * gw t x) := by
    refine Summable.of_norm_bounded (summable_abs_gw ht) fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gw_nonneg t x)]
    refine mul_le_mul_of_nonneg_right ?_ (gw_nonneg t x)
    simp only [W]
    split_ifs
    · exact abs_aco₁_le x
    · simp
  have hsum : Summable (fun y : ℤ × ℤ ↦
      ((4 * y.1 + 1 : ℝ) * rexp (-π * (4 * y.1 + 1) ^ 2 * (2 * A ^ 2 * t))) *
        rexp (-π * (y.2 : ℝ) ^ 2 * (2 * B ^ 2 * t))) := by
    have := (hsumu.comp_injective hψ).congr hterm
    have h := this.mul_left (A : ℝ)⁻¹
    refine h.congr fun y ↦ ?_
    have : (A : ℝ) ≠ 0 := by exact_mod_cast hA0
    field_simp
  have hP := ((hasSum_thA (by positivity : 0 < 2 * (A : ℝ) ^ 2 * t)).mul
    (hasSum_thD (by positivity : 0 < 2 * (B : ℝ) ^ 2 * t)) hsum).mul_left (A : ℝ)
  exact (hψ.hasSum_iff hvan).1 (hP.congr_fun fun y ↦ hterm y)

/-- Lattice coefficient of `y² = x³ - 36x`. -/
def aco₆ (x : ℤ × ℤ) : ℤ := aco₁ x * leg3z (nrm x)

lemma sq_add_sq_mod_three (p q : ℤ) :
    (p ^ 2 + q ^ 2) % 3 = ((p % 3) ^ 2 + (q % 3) ^ 2) % 3 := by
  simp [pow_two, Int.add_emod, Int.mul_emod]

lemma leg3z_sq_add_sq (p q : ℤ) : leg3z (p ^ 2 + q ^ 2) =
    if p % 3 = 0 ∧ q % 3 = 0 then 0 else if p % 3 = 0 ∨ q % 3 = 0 then 1 else -1 := by
  unfold leg3z
  rw [sq_add_sq_mod_three]
  have hr0 := Int.emod_nonneg p (by norm_num : (3 : ℤ) ≠ 0)
  have hr1 := Int.emod_lt_of_pos p (by norm_num : (0 : ℤ) < 3)
  have hs0 := Int.emod_nonneg q (by norm_num : (3 : ℤ) ≠ 0)
  have hs1 := Int.emod_lt_of_pos q (by norm_num : (0 : ℤ) < 3)
  generalize p % 3 = r at *
  generalize q % 3 = s at *
  interval_cases r <;> interval_cases s <;> norm_num

lemma aco₆_eq (x : ℤ × ℤ) :
    aco₆ x = -W 1 2 x - 3 * W (-3) 6 x + 2 * W (-3) 2 x + 2 * W 1 6 x := by
  simp only [aco₆, W, nrm, leg3z_sq_add_sq]
  have e2 : ((-3 : ℤ) ∣ x.1 ↔ x.1 % 3 = 0) := by rw [Int.neg_dvd, Int.dvd_iff_emod_eq_zero]
  have e3 : ((2 : ℤ) ∣ x.2 ↔ x.2 % 2 = 0) := Int.dvd_iff_emod_eq_zero
  have e4 : ((6 : ℤ) ∣ x.2 ↔ x.2 % 2 = 0 ∧ x.2 % 3 = 0) := by
    rw [Int.dvd_iff_emod_eq_zero]; omega
  simp only [e2, e3, e4, one_dvd, true_and]
  unfold aco₁
  split_ifs <;> omega

lemma abs_aco₆_le (x : ℤ × ℤ) : |(aco₆ x : ℝ)| ≤ |(x.1 : ℝ)| := by
  have h := abs_aco₁_le x
  simp only [aco₆, leg3z]
  split_ifs <;> push_cast <;> simpa using h

lemma aco₆_eq_zero_or_nrm_pos (x : ℤ × ℤ) : aco₆ x = 0 ∨ 0 < nrm x := by
  rcases aco₁_eq_zero_or_nrm_pos x with h | h
  · left; simp [aco₆, h]
  · right; exact h

/-- The `t`-expansion of `G₆`. -/
lemma hasSum_G₆_real {t : ℝ} (ht : 0 < t) :
    HasSum (fun x : ℤ × ℤ ↦ (aco₆ x : ℝ) * gw (t / 24) x) (G₆ t) := by
  have ht' : 0 < t / 24 := by positivity
  have h1 := hasSum_W (A := 1) (B := 2) (Or.inl rfl) (Or.inl rfl) ht'
  have h2 := hasSum_W (A := -3) (B := 6) (Or.inr rfl) (Or.inr rfl) ht'
  have h3 := hasSum_W (A := -3) (B := 2) (Or.inr rfl) (Or.inl rfl) ht'
  have h4 := hasSum_W (A := 1) (B := 6) (Or.inl rfl) (Or.inr rfl) ht'
  have := (((h1.neg.sub (h2.mul_left 3)).add (h3.mul_left 2)).add (h4.mul_left 2))
  convert this using 1
  · funext x; rw [aco₆_eq]; push_cast; ring
  · simp only [G₆, F₆]; push_cast; ring_nf

lemma hasSum_G₆ {t : ℝ} (ht : 0 < t) :
    HasSum (fun x : ℤ × ℤ ↦ (aco₆ x : ℂ) * rexp (-(2 * π * nrm x / 24) * t)) (G₆ t : ℂ) := by
  have h := hasSum_G₆_real ht
  rw [← hasSum_ofReal] at h
  refine h.congr_fun fun x ↦ ?_
  simp only [gw, nrm]
  push_cast
  congr 2; ring

/-- **`L₆` is the lattice Dirichlet series** for `Re s > 3/2`. -/
theorem hasSum_L₆ {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun x : ℤ × ℤ ↦ (aco₆ x : ℂ) / (nrm x : ℂ) ^ s) (L₆ s) := by
  have hc : (0 : ℝ) < 24 := by norm_num
  have hs0 : 0 < s.re := by linarith
  have hM := hasSum_mellin (a := fun x ↦ (aco₆ x : ℂ)) (p := fun x ↦ 2 * π * nrm x / 24)
    (F := fun t ↦ (G₆ t : ℂ)) (s := s)
    (fun x ↦ (aco₆_eq_zero_or_nrm_pos x).imp (fun h ↦ by simp [h]) fun h ↦ by
      have : (0 : ℝ) < nrm x := by exact_mod_cast h
      positivity)
    hs0 (fun t ht ↦ hasSum_G₆ ht)
    (summable_lattice_div aco₆ abs_aco₆_le aco₆_eq_zero_or_nrm_pos hc hs)
  rw [← congrFun Λ₆_eq_mellin s] at hM
  have hΓ := Complex.Gamma_ne_zero_of_re_pos hs0
  have := hM.mul_left (((2 * π / 24 : ℝ) : ℂ) ^ s * (Complex.Gamma s)⁻¹)
  convert this using 1
  · funext x
    rcases aco₆_eq_zero_or_nrm_pos x with h0 | hpos
    · simp [h0]
    have hN : (0 : ℝ) ≤ nrm x := by exact_mod_cast hpos.le
    have hlam : (0 : ℝ) ≤ 2 * π / 24 := by positivity
    rw [show ((2 * π * nrm x / 24 : ℝ) : ℂ) = ((2 * π / 24 : ℝ) : ℂ) * ((nrm x : ℝ) : ℂ) by
      push_cast; ring, Complex.mul_cpow_ofReal_nonneg hlam hN]
    have h1 : ((2 * π / 24 : ℝ) : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; exfalso
      exact (by positivity : (2 * π / 24 : ℝ) ≠ 0) (by exact_mod_cast h)
    rw [Complex.ofReal_intCast]
    field_simp
  · rw [L₆]; ring

/-- The Dirichlet coefficients of `y² = x³ - 36x`. -/
noncomputable def c576 (n : ℕ) : ℤ := leg3 n * c64 n

lemma c576_eq_sum (n : ℕ) : c576 n = ∑ x ∈ (box n).filter (fun x ↦ nrm x = n), aco₆ x := by
  rw [c576, ← c₁_eq, c₁, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.mem_filter] at hx
  rw [aco₆, hx.2, leg3z_natCast, mul_comm]

/-- **`L₆` is the Dirichlet series of `c576`** for `Re s > 3/2`. -/
theorem hasSum_c576 {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun n : ℕ ↦ (c576 n : ℂ) / (n : ℂ) ^ s) (L₆ s) := by
  have h := (hasSum_L₆ hs).tsum_fiberwise (fun x ↦ (nrm x).toNat)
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
  rw [hset, Finset.tsum_subtype' _ (fun x ↦ (aco₆ x : ℂ) / (nrm x : ℂ) ^ s), c576_eq_sum,
    Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.mem_filter] at hx
  rw [hx.2]; push_cast; rfl

/-! ### Hecke relations -/

theorem c576_one : c576 1 = 1 := by simp [c576, leg3, c64_one]

theorem c576_mul {m n : ℕ} (h : m.Coprime n) : c576 (m * n) = c576 m * c576 n := by
  rw [c576, c576, c576, c64_mul h, leg3_mul]; ring

theorem c576_two_pow (k : ℕ) : c576 (2 ^ (k + 1)) = 0 := by simp [c576, c64_two_pow]

theorem c576_three_pow (k : ℕ) : c576 (3 ^ (k + 1)) = 0 := by
  simp [c576, leg3, Nat.pow_mod]

theorem c576_prime_three (p : ℕ) (hp : p.Prime) (hp3 : p % 4 = 3) (hp3' : p ≠ 3) :
    c576 p = 0 ∧ ∀ k, c576 (p ^ (k + 2)) = -(p : ℤ) * c576 (p ^ k) := by
  obtain ⟨h1, h2⟩ := c64_prime_three p hp hp3
  have hmod : p % 3 ≠ 0 := fun h ↦ hp3' ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1
    (Nat.dvd_of_mod_eq_zero h)).symm
  refine ⟨by simp [c576, h1], fun k ↦ ?_⟩
  rw [c576, c576, h2, leg3_pow, leg3_pow, pow_add, leg3_sq hmod]; ring

theorem c576_prime_one (p : ℕ) (hp : p.Prime) (hp1 : p % 4 = 1) :
    (∃ a m : ℤ, (p : ℤ) = a ^ 2 + 4 * m ^ 2 ∧ a % 4 = 1 ∧
        c576 p = (if p % 3 = 1 then 1 else -1) *
          ((if p % 8 = 1 then 1 else -1) * (2 * (-1) ^ m.natAbs * a))) ∧
      ∀ k, c576 (p ^ (k + 2)) = c576 p * c576 (p ^ (k + 1)) - (p : ℤ) * c576 (p ^ k) := by
  obtain ⟨⟨a, m, h1, h2, h3⟩, hrec⟩ := c64_prime_one p hp hp1
  have hp3 : p ≠ 3 := by rintro rfl; norm_num at hp1
  have hmod : p % 3 ≠ 0 := fun h ↦ hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1
    (Nat.dvd_of_mod_eq_zero h)).symm
  have hleg : leg3 p = if p % 3 = 1 then 1 else -1 := by
    simp only [leg3]; split_ifs <;> omega
  refine ⟨⟨a, m, h1, h2, by rw [c576, h3, hleg]⟩, fun k ↦ ?_⟩
  have hsq := leg3_sq hmod
  rw [c576, c576, c576, c576, leg3_pow, leg3_pow, leg3_pow, hrec]
  linear_combination (-(p : ℤ) * c64 (p ^ k) * leg3 p ^ k) * hsq

end BSDTrackA.CM576
