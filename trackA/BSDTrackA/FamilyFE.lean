import BSDTrackA.FamilySymm

/-!
# Functional equation of the twisted theta kernel, for all odd squarefree `n`

`K n t = Σ_{x ∈ ℤ²} aco(x) J(x₁² + x₂² | n) e^{-π (x₁² + x₂²) t}` satisfies
`K n (1/(8 n² t)) = ε · 8 n² t² · K n t` with `ε = χ₄(n) J(2 | n)` (`= J(-2 | n)`).
`K 1` is (up to rescaling) the theta kernel of `y² = x³ - x`, and `K n` that of its quadratic twist
`y² = x³ - n² x`.
-/

open Complex

namespace BSDTrackA.Family

open CM32 ThetaZMod TwistCRT

variable {n : ℕ}

/-- The kernel. -/
noncomputable def Kn (n : ℕ) (t : ℝ) : ℂ := ∑' x, kw n t x

lemma summable_kw (n : ℕ) {t : ℝ} (ht : 0 < t) : Summable (kw n t) := by
  refine summable_lin ht _ 1 fun x ↦ ?_
  simp only [kw, norm_mul, one_mul]
  refine mul_le_mul ?_ (norm_rad_le n t x) (norm_nonneg _) (by positivity)
  rw [Complex.norm_intCast]
  exact (abs_aco_le x).trans (le_add_of_nonneg_right (abs_nonneg _))

lemma hasSum_Kn (n : ℕ) {t : ℝ} (ht : 0 < t) : HasSum (kw n t) (Kn n t) :=
  (summable_kw n ht).hasSum

lemma Φ₄_eq (a b : ZMod 4) : Φ₄ (a, b) = (Φi a b : ℂ) := by
  simp only [Φ₄, Φi, Prod.mk.injEq]
  by_cases h1 : a = 1 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h1
    simp [show ¬((1 : ZMod 4) = 3) by decide]
  · by_cases h2 : a = 3 ∧ b = 2
    · obtain ⟨rfl, rfl⟩ := h2
      simp [show ¬((3 : ZMod 4) = 1) by decide]
    · simp [h1, h2]

/-- The weight mod `4 n`. -/
noncomputable def Ψn (n : ℕ) [NeZero n] (x : ZMod (4 * n) × ZMod (4 * n)) : ℂ :=
  Φ₄ (cA x.1, cA x.2) * jw n (cB x.1, cB x.2)

lemma cA_intCast [NeZero n] (k : ℤ) : (cA (A := 4) (B := n) (k : ZMod (4 * n))) = (k : ZMod 4) :=
  map_intCast _ k
lemma cB_intCast [NeZero n] (k : ℤ) : (cB (A := 4) (B := n) (k : ZMod (4 * n))) = (k : ZMod n) :=
  map_intCast _ k

lemma jw_intCast [NeZero n] (x : ℤ × ℤ) :
    jw n ((x.1 : ZMod n), (x.2 : ZMod n)) = tw n x := by
  simp only [jw, tw]
  rw [J_val _ (x.1 ^ 2 + x.2 ^ 2) (by push_cast; rfl)]

/-- Direct side. -/
lemma direct_weight [NeZero n] {t : ℝ} (x : ℤ × ℤ) :
    Ψn n ((x.1 : ZMod (4 * n)), (x.2 : ZMod (4 * n))) * x.1 *
      Real.exp (-Real.pi * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) * t) = kw n t x := by
  simp only [Ψn, cA_intCast, cB_intCast, jw_intCast, Φ₄_eq, kw, rad, aco_eq]
  push_cast; ring

/-- Dual side, before pairing. -/
lemma dual_weight [NeZero n] (hsq : Squarefree n) (hn : Odd n) {u v : ℤ} (huv : u * n + v * 4 = 1) (y : ℤ × ℤ) :
    dual2 (Ψn n) y = (ZMod.stdAddChar ((u : ZMod 4) * ((y.1 : ℤ) : ZMod 4)) +
      ZMod.stdAddChar (3 * ((u : ZMod 4) * ((y.1 : ℤ) : ZMod 4)) +
        2 * ((u : ZMod 4) * ((y.2 : ℤ) : ZMod 4)))) * (n * tw n y) := by
  have hcop : Nat.Coprime 4 n := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl]; exact Nat.Coprime.pow_left 2 (Nat.coprime_two_left.2 hn)
  have hv : v.gcd n = 1 := by
    rw [← Int.isCoprime_iff_gcd_eq_one]; exact ⟨4, u, by linarith⟩
  rw [dual2_eq_dftN]
  have := dftN_crt hcop huv Φ₄ (jw n) ((y.1 : ZMod (4 * n)), (y.2 : ZMod (4 * n)))
  simp only [cA_intCast, cB_intCast] at this
  rw [show Ψn n = fun x ↦ Φ₄ (cA x.1, cA x.2) * jw n (cB x.1, cB x.2) from rfl, this,
    dftN_Φ₄, dftN_jw n hsq hn, jw_scale hv (((y.1 : ℤ) : ZMod n), ((y.2 : ℤ) : ZMod n)),
    jw_intCast]

lemma sn4_sq_of_unit : ∀ c m : ZMod 4, c * m = 1 → sn4 m ^ 2 = 1 := by decide

/-- **Functional equation of the twisted kernel.** For odd squarefree `n` and `t > 0`,
`K n (1/(8 n² t)) = χ₄(n) J(2|n) · 8 n² t² · K n t`. -/
theorem Kn_functional_equation (hsq : Squarefree n) (hn : Odd n) {t : ℝ} (ht : 0 < t) :
    Kn n (1 / (8 * (n : ℝ) ^ 2 * t)) =
      ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℂ) * (jacobiSym 2 n : ℂ) * (8 * (n : ℂ) ^ 2 * (t : ℂ) ^ 2) *
        Kn n t := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have : NeZero n := ⟨hn0⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  -- Bezout `u n + v 4 = 1`
  set u : ℤ := Nat.gcdB 4 n
  set v : ℤ := Nat.gcdA 4 n
  have hcop : Nat.Coprime 4 n := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl]; exact Nat.Coprime.pow_left 2 (Nat.coprime_two_left.2 hn)
  have huv : u * n + v * 4 = 1 := by
    have := Nat.gcd_eq_gcd_ab 4 n
    rw [hcop.gcd_eq_one] at this
    push_cast at this; linarith
  have hcm : (u : ZMod 4) * (n : ZMod 4) = 1 := by
    have := congrArg (fun z : ℤ ↦ (z : ZMod 4)) huv
    push_cast at this
    rwa [show (4 : ZMod 4) = 0 by decide, mul_zero, add_zero] at this
  set χ : ℂ := ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℂ) with hχ
  have hχ2 : χ ^ 2 = 1 := by
    have := sn4_sq_of_unit _ _ hcm
    rw [hχ, χ₄_eq]; exact_mod_cast this
  set J : ℂ := (jacobiSym 2 n : ℂ) with hJ
  have hJ2 : J ^ 2 = 1 := by
    have := jacobiSym.sq_one (a := 2) (b := n) (by
      have := Nat.coprime_two_left.2 hn
      simpa [Int.gcd, Nat.Coprime] using this)
    rw [hJ]; exact_mod_cast this
  -- the two sides of the engine
  set s : ℝ := 1 / (((4 * n : ℕ) : ℝ) ^ 2 * t) with hs
  have hs0 : 0 < s := by rw [hs]; positivity
  have hdir := hasSum_lattice (Ψn n) ht
  simp only [direct_weight] at hdir
  have hK : Kn n t = kval (Ψn n) t := (hasSum_Kn n ht).unique hdir
  have hdual := hasSum_lattice_dual (Ψn n) ht
  set C : ℂ := (((4 * n : ℕ) * (((4 * n : ℕ) : ℝ) ^ 2 * t) ^ (-(3 / 2 : ℝ)) *
    (((4 * n : ℕ) : ℝ) ^ 2 * t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) with hC
  have hW : HasSum (fun y ↦ C * (2 * χ * n) * Ww n s y) (kval (Ψn n) t) := by
    refine hasSum_avg ρ1 hdual fun y ↦ ?_
    have k := pair_mod4 ((y.1 : ℤ) : ZMod 4) ((y.2 : ℤ) : ZMod 4) _ _ hcm
    simp only [ρ1_apply, dual_weight hsq hn huv, Ww, rad, c4, χ₄_eq] at k ⊢
    have htw : tw n (-y.1, y.2) = tw n y := by simp [tw]
    rw [htw, ← hs]
    simp only [Int.cast_neg, neg_sq]
    generalize (Real.exp (-Real.pi * ((y.1 : ℝ) ^ 2 + (y.2 : ℝ) ^ 2) * s) : ℂ) = E
    rw [hχ, χ₄_eq]
    push_cast at k ⊢
    linear_combination (C * (y.1 : ℂ) * (n * tw n y) * E) * k
  -- the value of `C`
  have hX : (0 : ℝ) < ((4 * n : ℕ) : ℝ) ^ 2 * t := by positivity
  have hCr : (((4 * n : ℕ) : ℝ) * (((4 * n : ℕ) : ℝ) ^ 2 * t) ^ (-(3 / 2 : ℝ)) *
      (((4 * n : ℕ) : ℝ) ^ 2 * t) ^ (-(1 / 2 : ℝ))) = 1 / (64 * (n : ℝ) ^ 3 * t ^ 2) := by
    rw [mul_assoc, ← Real.rpow_add hX, show (-(3 / 2 : ℝ)) + -(1 / 2) = -2 by norm_num,
      Real.rpow_neg hX.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast
    field_simp
    ring
  have hCv : C = 1 / (64 * (n : ℂ) ^ 3 * (t : ℂ) ^ 2) := by
    rw [hC, hCr]; push_cast; ring
  have hχ0 : χ ≠ 0 := by rintro h; rw [h] at hχ2; norm_num at hχ2
  have hn0' : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hC0 : C ≠ 0 := by rw [hCv]; field_simp; simp [hn0', ht0]
  have hfac : C * (2 * χ * n) ≠ 0 := by
    apply mul_ne_zero hC0; apply mul_ne_zero (mul_ne_zero two_ne_zero hχ0) hn0'
  have hW' : HasSum (Ww n s) ((C * (2 * χ * n))⁻¹ * kval (Ψn n) t) := by
    convert hW.mul_left (C * (2 * χ * n))⁻¹ using 1
    funext y; rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
  have h2s : 1 / (8 * (n : ℝ) ^ 2 * t) = 2 * s := by
    rw [hs]; push_cast; field_simp; ring
  have key := sum_Ww hn (hasSum_Kn n (by positivity : 0 < 2 * s)) hW'
  rw [h2s, ← hK] at *
  have e : Kn n (2 * s) = J * ((C * (2 * χ * n))⁻¹ * Kn n t) / 4 := by
    rw [key]; ring
  rw [e, hCv]
  field_simp
  linear_combination (-64 * J * Kn n t) * hχ2

end BSDTrackA.Family
