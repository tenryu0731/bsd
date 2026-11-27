import BSDTrackA.FamilyFE
import BSDTrackA.FamilyEvenTab

/-!
# Functional equation of the theta kernel of `y² = x³ - (2m)² x`, `m` odd squarefree

`KE m t = Σ aco(x) χ₈(N x) J(N x | m) e^{-π N(x) t}` satisfies
`KE m (1/(16 m² t)) = χ₄(m) · 16 m² t² · KE m t`.
Proof: the engine with `N = 8m` and weight `Φ8 ⊗ jw m`; the mod-8 dual is computed with the
`√2`-decomposition of `e(k/8)`; pairing with `y ↦ (-y₁, y₂)` gives a weight supported on `2ℤ²`,
which pulls back along `x ↦ 2x` to the symmetrised kernel weight.
-/

open Complex

namespace BSDTrackA.Family

open CM32 ThetaZMod TwistCRT

variable {m : ℕ}

/-- `χ₈` on integers. -/
def c8 (k : ℤ) : ℤ := ch8 (k : ZMod 8)

/-- The kernel weight. -/
noncomputable def kwE (m : ℕ) (s : ℝ) (x : ℤ × ℤ) : ℂ := ((aco x * c8 (nrm x) : ℤ) : ℂ) * rad m s x

/-- The kernel. -/
noncomputable def KE (m : ℕ) (t : ℝ) : ℂ := ∑' x, kwE m t x

lemma abs_c8_le (k : ℤ) : |(c8 k : ℝ)| ≤ 1 := by
  have : ∀ a : ZMod 8, |ch8 a| ≤ 1 := by decide
  unfold c8; exact_mod_cast this _

lemma summable_kwE (m : ℕ) {t : ℝ} (ht : 0 < t) : Summable (kwE m t) := by
  refine summable_lin ht _ 1 fun x ↦ ?_
  simp only [kwE, norm_mul, one_mul]
  refine mul_le_mul ?_ (norm_rad_le m t x) (norm_nonneg _) (by positivity)
  rw [Complex.norm_intCast]; push_cast; rw [abs_mul]
  calc |(aco x : ℝ)| * |(c8 (nrm x) : ℝ)| ≤ |(x.1 : ℝ)| * 1 :=
        mul_le_mul (abs_aco_le x) (abs_c8_le _) (abs_nonneg _) (abs_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact le_add_of_nonneg_right (abs_nonneg _)

lemma hasSum_KE (m : ℕ) {t : ℝ} (ht : 0 < t) : HasSum (kwE m t) (KE m t) :=
  (summable_kwE m ht).hasSum

/-- `Φ8` as an explicit signed sum of indicators. -/
def Φ8s (a b : ZMod 8) : ℤ :=
  (if (a, b) = (1, 0) then 1 else 0) + (if (a, b) = (1, 4) then 1 else 0) +
  (if (a, b) = (5, 0) then 1 else 0) + (if (a, b) = (5, 4) then 1 else 0) -
  (if (a, b) = (3, 2) then 1 else 0) - (if (a, b) = (3, 6) then 1 else 0) -
  (if (a, b) = (7, 2) then 1 else 0) - (if (a, b) = (7, 6) then 1 else 0)

lemma Φ8s_eq : ∀ a b : ZMod 8, Φ8s a b = Φi (r84 a) (r84 b) * ch8 (a ^ 2 + b ^ 2) := by
  decide

lemma r84_intCast (k : ℤ) : r84 (k : ZMod 8) = (k : ZMod 4) := by
  unfold r84
  rw [← ZMod.cast_eq_val, ZMod.cast_intCast (by norm_num : 4 ∣ 8)]

lemma aco_c8_eq (x : ℤ × ℤ) :
    aco x * c8 (nrm x) = x.1 * Φ8s (x.1 : ZMod 8) (x.2 : ZMod 8) := by
  rw [Φ8s_eq, r84_intCast, r84_intCast, aco_eq, c8, nrm]
  push_cast; ring

/-- The weight mod `8 m` (complex). -/
noncomputable def Φ8 (r : ZMod 8 × ZMod 8) : ℂ := (Φ8s r.1 r.2 : ℂ)

noncomputable def ΨE (m : ℕ) [NeZero m] (x : ZMod (8 * m) × ZMod (8 * m)) : ℂ :=
  Φ8 (cA x.1, cA x.2) * jw m (cB x.1, cB x.2)

lemma cA_intCast' {A B : ℕ} [NeZero A] [NeZero B] (k : ℤ) :
    cA (A := A) (B := B) (k : ZMod (A * B)) = (k : ZMod A) := map_intCast _ k
lemma cB_intCast' {A B : ℕ} [NeZero A] [NeZero B] (k : ℤ) :
    cB (A := A) (B := B) (k : ZMod (A * B)) = (k : ZMod B) := map_intCast _ k

lemma direct_weightE [NeZero m] {t : ℝ} (x : ℤ × ℤ) :
    ΨE m ((x.1 : ZMod (8 * m)), (x.2 : ZMod (8 * m))) * x.1 *
      Real.exp (-Real.pi * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) * t) = kwE m t x := by
  simp only [ΨE, cA_intCast', cB_intCast', jw_intCast, Φ8, kwE, rad, aco_c8_eq]
  push_cast; ring

/-! ## The mod-8 character -/

/-- `√2/2`. -/
noncomputable def r2 : ℝ := √2 / 2

lemma r2_sq : (r2 : ℂ) ^ 2 = 1 / 2 := by
  have : r2 ^ 2 = 1 / 2 := by
    unfold r2; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [← Complex.ofReal_pow, this]; push_cast; ring

lemma e8_eq (k : ZMod 8) : ZMod.stdAddChar k =
    (α8 k : ℂ) + (β8 k : ℂ) * r2 + I * ((γ8 k : ℂ) + (δ8 k : ℂ) * r2) := by
  set ζ : ℂ := cexp (Real.pi / 4 * I) with hζ
  have hz : ζ = r2 + I * r2 := by
    rw [hζ, Complex.exp_mul_I]
    have h4 : (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [h4, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    simp only [r2]; ring
  have hk : k = ((k.val : ℤ) : ZMod 8) := by simp
  have hexp : ZMod.stdAddChar k = ζ ^ k.val := by
    conv_lhs => rw [hk]
    rw [stdAddChar_intCast, hζ, ← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  have hr := r2_sq
  have hζ2 : ζ ^ 2 = I := by
    rw [hz]; linear_combination (2 * I) * hr + (r2 : ℂ) ^ 2 * Complex.I_sq
  have key : ∀ j : ℕ, j < 8 → ζ ^ j = (α8 (j : ZMod 8) : ℂ) + (β8 (j : ZMod 8) : ℂ) * r2 +
      I * ((γ8 (j : ZMod 8) : ℂ) + (δ8 (j : ZMod 8) : ℂ) * r2) := by
    intro j hj
    interval_cases j
    · simp [α8, β8, γ8, δ8]
    · simp [α8, β8, γ8, δ8, hz]
    · simp [α8, β8, γ8, δ8, hζ2]
    · rw [show ζ ^ 3 = ζ ^ 2 * ζ by ring, hζ2, hz]; simp [α8, β8, γ8, δ8]
      linear_combination (r2 : ℂ) * Complex.I_sq
    · rw [show ζ ^ 4 = (ζ ^ 2) ^ 2 by ring, hζ2]; simp [α8, β8, γ8, δ8]
    · rw [show ζ ^ 5 = (ζ ^ 2) ^ 2 * ζ by ring, hζ2, hz]; simp [α8, β8, γ8, δ8]; ring
    · rw [show ζ ^ 6 = (ζ ^ 2) ^ 3 by ring, hζ2]; simp [α8, β8, γ8, δ8]
    · have hI3 : I ^ 3 = -I := by rw [pow_succ, Complex.I_sq]; ring
      rw [show ζ ^ 7 = (ζ ^ 2) ^ 3 * ζ by ring, hζ2, hz, hI3]; simp [α8, β8, γ8, δ8]
      linear_combination (-(r2 : ℂ)) * Complex.I_sq
  rw [hexp, key k.val (ZMod.val_lt k), ZMod.natCast_zmod_val]

/-- The mod-8 dual, as an explicit character sum. -/
lemma dftN_Φ8 (z : ZMod 8 × ZMod 8) :
    dftN 8 Φ8 z = ZMod.stdAddChar z.1 + ZMod.stdAddChar (z.1 + 4 * z.2) +
      ZMod.stdAddChar (5 * z.1) + ZMod.stdAddChar (5 * z.1 + 4 * z.2) -
      ZMod.stdAddChar (3 * z.1 + 2 * z.2) - ZMod.stdAddChar (3 * z.1 + 6 * z.2) -
      ZMod.stdAddChar (7 * z.1 + 2 * z.2) - ZMod.stdAddChar (7 * z.1 + 6 * z.2) := by
  simp [dftN, Φ8, Φ8s, Finset.sum_add_distrib, Finset.sum_sub_distrib, add_mul, sub_mul, ite_mul]

/-- Its `√2`-decomposition. -/
lemma dftN_Φ8_eq (z1 z2 : ZMod 8) :
    dftN 8 Φ8 (z1, z2) = (D8 α8 z1 z2 : ℂ) + (D8 β8 z1 z2 : ℂ) * r2 +
      I * ((D8 γ8 z1 z2 : ℂ) + (D8 δ8 z1 z2 : ℂ) * r2) := by
  rw [dftN_Φ8]
  simp only [e8_eq, D8]
  push_cast
  ring

/-! ## Dual side, pairing, scaling -/

lemma coprime_eight (hm : Odd m) : Nat.Coprime 8 m := by
  rw [show (8 : ℕ) = 2 ^ 3 by rfl]; exact Nat.Coprime.pow_left 3 (Nat.coprime_two_left.2 hm)

lemma dual_weightE [NeZero m] (hsq : Squarefree m) (hm : Odd m) {u v : ℤ}
    (huv : u * m + v * 8 = 1) (y : ℤ × ℤ) :
    dual2 (ΨE m) y = dftN 8 Φ8 ((u : ZMod 8) * ((y.1 : ℤ) : ZMod 8),
      (u : ZMod 8) * ((y.2 : ℤ) : ZMod 8)) * (m * tw m y) := by
  have hv : v.gcd m = 1 := by
    rw [← Int.isCoprime_iff_gcd_eq_one]; exact ⟨8, u, by linarith⟩
  rw [dual2_eq_dftN]
  have := dftN_crt (coprime_eight hm) huv Φ8 (jw m)
    ((y.1 : ZMod (8 * m)), (y.2 : ZMod (8 * m)))
  simp only [cA_intCast', cB_intCast'] at this
  rw [show ΨE m = fun x ↦ Φ8 (cA x.1, cA x.2) * jw m (cB x.1, cB x.2) from rfl, this,
    dftN_jw m hsq hm, jw_scale hv (((y.1 : ℤ) : ZMod m), ((y.2 : ℤ) : ZMod m)), jw_intCast]

/-- The pairing identity in `ℂ`. -/
lemma pair8 (a b c : ZMod 8) (hc : c.val % 2 = 1) :
    -I * dftN 8 Φ8 (c * a, c * b) + I * dftN 8 Φ8 (c * -a, c * b) =
      16 * (sn4 (r84 c) : ℂ) * (Q8 a b : ℂ) := by
  have h1 := congrArg (fun z : ℤ ↦ (z : ℂ)) (pair8_γ a b c hc)
  have h2 := congrArg (fun z : ℤ ↦ (z : ℂ)) (pair8_δ a b c hc)
  have h3 := congrArg (fun z : ℤ ↦ (z : ℂ)) (pair8_α a b c hc)
  have h4 := congrArg (fun z : ℤ ↦ (z : ℂ)) (pair8_β a b c hc)
  push_cast at h1 h2 h3 h4
  rw [dftN_Φ8_eq, dftN_Φ8_eq]
  linear_combination (-I) * h3 + (-I * (r2 : ℂ)) * h4 + h1 + (r2 : ℂ) * h2 +
    (-(D8 γ8 (c * a) (c * b) : ℂ) - D8 δ8 (c * a) (c * b) * r2 +
      D8 γ8 (c * -a) (c * b) + D8 δ8 (c * -a) (c * b) * r2) * Complex.I_sq

/-- The dual weight after pairing, supported on `2ℤ²`. -/
noncomputable def Qw (m : ℕ) (s : ℝ) (y : ℤ × ℤ) : ℂ :=
  ((y.1 * Q8 (y.1 : ZMod 8) (y.2 : ZMod 8) : ℤ) : ℂ) * rad m s y

/-- The symmetrised kernel weight `x₁ χ₄(x₁) [2 ∣ x₂]`. -/
noncomputable def H8w (m : ℕ) (s : ℝ) (x : ℤ × ℤ) : ℂ :=
  ((x.1 * c4 x.1 * c4 (x.2 + 1) ^ 2 : ℤ) : ℂ) * rad m s x

lemma hasSum_H8w {s : ℝ} {K : ℂ} (h : HasSum (kwE m s) K) : HasSum (H8w m s) (2 * K) := by
  have key : ∀ a b : ZMod 8, Φ8s a b - Φ8s (-a) b = sn4 (r84 a) * sn4 (r84 b + 1) ^ 2 := by
    decide
  have h' := hasSum_avg ρ1 h (g := fun y ↦ H8w m s y / 2) fun y ↦ by
    have k := congrArg (fun z : ℤ ↦ (z : ℂ)) (key (y.1 : ZMod 8) (y.2 : ZMod 8))
    push_cast at k
    have r1 : ∀ a : ZMod 8, r84 (a + 1) = r84 a + 1 := by decide
    simp only [kwE, H8w, aco_c8_eq, c4, ρ1_apply, rad_ρ1, ← r84_intCast]
    push_cast
    simp only [r1]
    linear_combination (y.1 : ℂ) * rad m s y * k
  convert h'.mul_left 2 using 1
  funext y; ring

/-- Doubling. -/
def dbl (x : ℤ × ℤ) : ℤ × ℤ := (2 * x.1, 2 * x.2)

lemma dbl_injective : Function.Injective dbl := by
  intro x y h; simp only [dbl, Prod.mk.injEq] at h; ext <;> omega

lemma Qw_dbl (hm : Odd m) (s : ℝ) (x : ℤ × ℤ) : Qw m s (dbl x) = 2 * H8w m (4 * s) x := by
  have hQ : ∀ a b : ZMod 8, Q8 (2 * a) (2 * b) = sn4 (r84 a) * sn4 (r84 b + 1) ^ 2 := by decide
  have hJ : jacobiSym 4 m = 1 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num]
    apply jacobiSym.sq_one'
    have := Nat.coprime_two_left.2 hm
    simpa [Int.gcd, Nat.Coprime] using this
  simp only [Qw, H8w, dbl, rad, tw, c4]
  have he : Real.exp (-Real.pi * ((((2 * x.1 : ℤ)) : ℝ) ^ 2 + (((2 * x.2 : ℤ)) : ℝ) ^ 2) * s) =
      Real.exp (-Real.pi * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) * (4 * s)) := by
    congr 1; push_cast; ring
  rw [show (2 * x.1) ^ 2 + (2 * x.2) ^ 2 = 4 * (x.1 ^ 2 + x.2 ^ 2) by ring, jacobiSym.mul_left,
    hJ, one_mul, he]
  push_cast
  rw [hQ, r84_intCast, r84_intCast]
  push_cast; ring

lemma Q8_zero_of_odd : ∀ a b : ZMod 8, (a.val % 2 = 1 ∨ b.val % 2 = 1) → Q8 a b = 0 := by decide

lemma hasSum_H8w_of_Qw (hm : Odd m) {s : ℝ} {e : ℂ} (h : HasSum (Qw m s) e) :
    HasSum (H8w m (4 * s)) (e / 2) := by
  have hz : ∀ y ∉ Set.range dbl, Qw m s y = 0 := by
    intro y hy
    have hodd : y.1 % 2 = 1 ∨ y.2 % 2 = 1 := by
      by_contra hc
      push Not at hc
      exact hy ⟨(y.1 / 2, y.2 / 2), by simp only [dbl]; ext <;> simp <;> omega⟩
    have hv : ((y.1 : ZMod 8)).val % 2 = 1 ∨ ((y.2 : ZMod 8)).val % 2 = 1 := by
      have e1 := ZMod.val_intCast (n := 8) y.1
      have e2 := ZMod.val_intCast (n := 8) y.2
      push_cast at e1 e2
      omega
    simp [Qw, Q8_zero_of_odd _ _ hv]
  have h1 := (dbl_injective.hasSum_iff hz).2 h
  have h2 := h1.div_const 2
  convert h2 using 1
  funext x; simp only [Function.comp, Qw_dbl hm]; ring

lemma unit8_odd : ∀ c d : ZMod 8, c * d = 1 → c.val % 2 = 1 := by decide
lemma unit8_sn4 : ∀ c d : ZMod 8, c * d = 1 → sn4 (r84 c) = sn4 (r84 d) := by decide
lemma unit8_sq : ∀ c d : ZMod 8, c * d = 1 → sn4 (r84 c) ^ 2 = 1 := by decide

/-- **Functional equation of the even-twist kernel.** For odd squarefree `m` and `t > 0`,
`KE m (1/(16 m² t)) = χ₄(m) · 16 m² t² · KE m t`. -/
theorem KE_functional_equation (hsq : Squarefree m) (hm : Odd m) {t : ℝ} (ht : 0 < t) :
    KE m (1 / (16 * (m : ℝ) ^ 2 * t)) =
      ((ZMod.χ₄ (m : ZMod 4) : ℤ) : ℂ) * (16 * (m : ℂ) ^ 2 * (t : ℂ) ^ 2) * KE m t := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have : NeZero m := ⟨hm0⟩
  set u : ℤ := Nat.gcdB 8 m
  set v : ℤ := Nat.gcdA 8 m
  have huv : u * m + v * 8 = 1 := by
    have := Nat.gcd_eq_gcd_ab 8 m
    rw [(coprime_eight hm).gcd_eq_one] at this
    push_cast at this; linarith
  have hcm : (u : ZMod 8) * (m : ZMod 8) = 1 := by
    have := congrArg (fun z : ℤ ↦ (z : ZMod 8)) huv
    push_cast at this
    rwa [show (8 : ZMod 8) = 0 by decide, mul_zero, add_zero] at this
  set χ : ℂ := (sn4 (r84 (u : ZMod 8)) : ℂ) with hχ
  have hχ2 : χ ^ 2 = 1 := by rw [hχ]; exact_mod_cast unit8_sq _ _ hcm
  have hχm : χ = ((ZMod.χ₄ (m : ZMod 4) : ℤ) : ℂ) := by
    rw [hχ, unit8_sn4 _ _ hcm, χ₄_eq, show ((m : ℕ) : ZMod 8) = ((m : ℤ) : ZMod 8) by simp,
      r84_intCast]
    simp
  set s : ℝ := 1 / (((8 * m : ℕ) : ℝ) ^ 2 * t) with hs
  have hs0 : 0 < s := by rw [hs]; positivity
  have hdir := hasSum_lattice (ΨE m) ht
  simp only [direct_weightE] at hdir
  have hK : KE m t = kval (ΨE m) t := (hasSum_KE m ht).unique hdir
  have hdual := hasSum_lattice_dual (ΨE m) ht
  set C : ℂ := (((8 * m : ℕ) * (((8 * m : ℕ) : ℝ) ^ 2 * t) ^ (-(3 / 2 : ℝ)) *
    (((8 * m : ℕ) : ℝ) ^ 2 * t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) with hC
  have hW : HasSum (fun y ↦ C * (8 * χ * m) * Qw m s y) (kval (ΨE m) t) := by
    refine hasSum_avg ρ1 hdual fun y ↦ ?_
    have k := pair8 ((y.1 : ℤ) : ZMod 8) ((y.2 : ℤ) : ZMod 8) _ (unit8_odd _ _ hcm)
    simp only [ρ1_apply, dual_weightE hsq hm huv, Qw, rad]
    have htw : tw m (-y.1, y.2) = tw m y := by simp [tw]
    rw [htw, ← hs]
    simp only [Int.cast_neg, neg_sq]
    generalize (Real.exp (-Real.pi * ((y.1 : ℝ) ^ 2 + (y.2 : ℝ) ^ 2) * s) : ℂ) = E
    rw [hχ]
    push_cast at k ⊢
    linear_combination (C * (y.1 : ℂ) * (m * tw m y) * E) * k
  have hX : (0 : ℝ) < ((8 * m : ℕ) : ℝ) ^ 2 * t := by
    have : (0 : ℝ) < ((8 * m : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by positivity)
    positivity
  have hCr : (((8 * m : ℕ) : ℝ) * (((8 * m : ℕ) : ℝ) ^ 2 * t) ^ (-(3 / 2 : ℝ)) *
      (((8 * m : ℕ) : ℝ) ^ 2 * t) ^ (-(1 / 2 : ℝ))) = 1 / (512 * (m : ℝ) ^ 3 * t ^ 2) := by
    rw [mul_assoc, ← Real.rpow_add hX, show (-(3 / 2 : ℝ)) + -(1 / 2) = -2 by norm_num,
      Real.rpow_neg hX.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast
    field_simp
    ring
  have hCv : C = 1 / (512 * (m : ℂ) ^ 3 * (t : ℂ) ^ 2) := by
    rw [hC, hCr]; push_cast; ring
  have hχ0 : χ ≠ 0 := by rintro h; rw [h] at hχ2; norm_num at hχ2
  have hm0' : (m : ℂ) ≠ 0 := by exact_mod_cast hm0
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hC0 : C ≠ 0 := by rw [hCv]; field_simp; simp [hm0', ht0]
  have hfac : C * (8 * χ * m) ≠ 0 := by
    apply mul_ne_zero hC0; apply mul_ne_zero (mul_ne_zero (by norm_num) hχ0) hm0'
  have hW' : HasSum (Qw m s) ((C * (8 * χ * m))⁻¹ * kval (ΨE m) t) := by
    convert hW.mul_left (C * (8 * χ * m))⁻¹ using 1
    funext y; rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
  have h4s : 1 / (16 * (m : ℝ) ^ 2 * t) = 4 * s := by
    rw [hs]; push_cast; field_simp; ring
  have hH1 := hasSum_H8w_of_Qw hm hW'
  have hH2 := hasSum_H8w (hasSum_KE m (by positivity : 0 < 4 * s))
  have key := hH1.unique hH2
  rw [h4s, ← hχm, ← hK] at *
  have e : KE m (4 * s) = (C * (8 * χ * m))⁻¹ * KE m t / 4 := by
    linear_combination -key / 2
  rw [e, hCv]
  field_simp
  linear_combination (-512 * KE m t) * hχ2

end BSDTrackA.Family
