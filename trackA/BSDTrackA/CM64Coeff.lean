import BSDTrackA.CM64FE
import BSDTrackA.CM32Coeff
import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-!
# Dirichlet coefficients of the level-64 CM newform

* `hasSum_L₁`: `L₁ s = ∑_{(p,q)} aco₁ (p,q) / (p² + q²)^s` for `Re s > 3/2`, where
  `aco₁ (p,q) = p` if `p ≡ 1 (mod 4)` and `q` is even, and `0` otherwise;
* `c₁ n = χ₈ n · cfun n`, so `c₁` inherits the Hecke relations of `cfun`;
* `hasSum_c₁`: `L₁ s = ∑ c₁ n / n^s`.
-/

open Real Set Filter Complex

namespace BSDTrackA.CM64

open CM32

/-- Absolute convergence of the lattice series for `σ > 3/2`. -/
lemma summable_lattice_div (a : ℤ × ℤ → ℤ) (ha : ∀ x, |(a x : ℝ)| ≤ |(x.1 : ℝ)|)
    (h0 : ∀ x, a x = 0 ∨ 0 < nrm x) {c : ℝ} (hc : 0 < c) {σ : ℝ} (hσ : 3 / 2 < σ) :
    Summable (fun x : ℤ × ℤ ↦ ‖(a x : ℂ)‖ / (2 * π * nrm x / c) ^ σ) := by
  set K := (2 * π / c) ^ (-σ)
  have hE := EisensteinSeries.summable_one_div_norm_rpow (k := 2 * σ - 1) (by linarith)
  have hE' : Summable (fun x : ℤ × ℤ ↦ (max x.1.natAbs x.2.natAbs : ℝ) ^ (-(2 * σ - 1))) := by
    have := hE.comp_injective (finTwoArrowEquiv ℤ).symm.injective
    refine this.congr fun x ↦ ?_
    simp [EisensteinSeries.norm_eq_max_natAbs]
  refine Summable.of_nonneg_of_le (fun x ↦ by
      have := nrm_nonneg x
      have : (0 : ℝ) ≤ nrm x := by exact_mod_cast this
      positivity) (fun x ↦ ?_) (hE'.mul_left K)
  rcases h0 x with h0 | hpos
  · simp only [h0, Int.cast_zero, norm_zero, zero_div]; positivity
  set M : ℝ := max x.1.natAbs x.2.natAbs
  have hN : (0 : ℝ) < nrm x := by exact_mod_cast hpos
  have hM1 : 1 ≤ M := by
    have : x ≠ 0 := by rintro rfl; simp [nrm] at hpos
    have : x.1 ≠ 0 ∨ x.2 ≠ 0 := by
      by_contra h; push Not at h; exact this (Prod.ext h.1 h.2)
    rcases this with h | h
    · exact le_trans (show (1 : ℝ) ≤ x.1.natAbs by exact_mod_cast Int.natAbs_pos.2 h)
        (le_max_left _ _)
    · exact le_trans (show (1 : ℝ) ≤ x.2.natAbs by exact_mod_cast Int.natAbs_pos.2 h)
        (le_max_right _ _)
  have hM0 : 0 < M := by linarith
  have h1 : ‖(a x : ℂ)‖ ≤ M := by
    rw [Complex.norm_intCast]
    refine (ha x).trans ?_
    have : |(x.1 : ℝ)| = (x.1.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [this]
    exact le_max_left _ _
  have h2 : M ^ 2 ≤ nrm x := by
    simp only [nrm]; push_cast
    rcases le_total x.1.natAbs x.2.natAbs with h | h
    · rw [show M = x.2.natAbs from max_eq_right (by exact_mod_cast h)]
      have : ((x.2.natAbs : ℝ)) ^ 2 = (x.2 : ℝ) ^ 2 := by
        rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
      nlinarith [sq_nonneg (x.1 : ℝ)]
    · rw [show M = x.1.natAbs from max_eq_left (by exact_mod_cast h)]
      have : ((x.1.natAbs : ℝ)) ^ 2 = (x.1 : ℝ) ^ 2 := by
        rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
      nlinarith [sq_nonneg (x.2 : ℝ)]
  -- `‖a‖ / (λ N)^σ ≤ M / (λ M²)^σ = K · M^{1 - 2σ}`
  have hlam : 0 < 2 * π / c := by positivity
  rw [show 2 * π * (nrm x : ℝ) / c = (2 * π / c) * nrm x by ring,
    Real.mul_rpow hlam.le hN.le, div_le_iff₀ (by positivity)]
  have h3 : M ^ (2 * σ) ≤ (nrm x : ℝ) ^ σ := by
    rw [show M ^ (2 * σ) = (M ^ 2) ^ σ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]; norm_num]
    exact Real.rpow_le_rpow (by positivity) h2 (by linarith)
  have h4 : K * M ^ (-(2 * σ - 1)) * ((2 * π / c) ^ σ * M ^ (2 * σ)) = M := by
    simp only [K]
    rw [show K * M ^ (-(2 * σ - 1)) * ((2 * π / c) ^ σ * M ^ (2 * σ)) =
      ((2 * π / c) ^ (-σ) * (2 * π / c) ^ σ) * (M ^ (-(2 * σ - 1)) * M ^ (2 * σ)) by
        simp only [K]; ring]
    rw [← Real.rpow_add hlam, ← Real.rpow_add hM0]
    norm_num
  calc ‖(a x : ℂ)‖ ≤ M := h1
    _ = K * M ^ (-(2 * σ - 1)) * ((2 * π / c) ^ σ * M ^ (2 * σ)) := h4.symm
    _ ≤ K * M ^ (-(2 * σ - 1)) * ((2 * π / c) ^ σ * (nrm x : ℝ) ^ σ) := by
      gcongr

/-- Coefficient attached to `p + q i` for the level-64 form. -/
def aco₁ (x : ℤ × ℤ) : ℤ := if x.1 % 4 = 1 ∧ x.2 % 2 = 0 then x.1 else 0

lemma abs_aco₁_le (x : ℤ × ℤ) : |(aco₁ x : ℝ)| ≤ |(x.1 : ℝ)| := by
  unfold aco₁; split_ifs <;> simp

lemma aco₁_eq_zero_or_nrm_pos (x : ℤ × ℤ) : aco₁ x = 0 ∨ 0 < nrm x := by
  by_cases h : x.1 = 0
  · left; simp [aco₁, h]
  · right; unfold nrm; have : 0 < x.1 ^ 2 := by positivity
    nlinarith [sq_nonneg x.2]

/-- The `t`-expansion of `G₁`. -/
lemma hasSum_G₁_real {t : ℝ} (ht : 0 < t) :
    HasSum (fun x : ℤ × ℤ ↦ (aco₁ x : ℝ) * gw (t / 8) x) (G₁ t) := by
  set t' := t / 8
  have ht' : 0 < t' := by positivity
  set ψ : ℤ × ℤ → ℤ × ℤ := fun y ↦ (4 * y.1 + 1, 2 * y.2)
  have hψ : Function.Injective ψ := by
    intro a b h
    simp only [ψ, Prod.mk.injEq] at h
    ext <;> omega
  have hvan : ∀ x ∉ Set.range ψ, (aco₁ x : ℝ) * gw t' x = 0 := by
    intro x hx
    simp only [aco₁]
    rw [if_neg, Int.cast_zero, zero_mul]
    rintro ⟨h1, h2⟩
    exact hx ⟨((x.1 - 1) / 4, x.2 / 2), by simp only [ψ]; ext <;> simp <;> omega⟩
  have hterm : ∀ y : ℤ × ℤ, (aco₁ (ψ y) : ℝ) * gw t' (ψ y) =
      ((4 * y.1 + 1 : ℝ) * rexp (-π * (4 * y.1 + 1) ^ 2 * (2 * t'))) *
      rexp (-π * (y.2 : ℝ) ^ 2 * (8 * t')) := by
    intro y
    simp only [aco₁, ψ, gw]
    rw [if_pos ⟨by omega, by omega⟩]
    push_cast
    simp only [mul_assoc, ← Real.exp_add]
    exact congrArg₂ (· * ·) rfl (congrArg rexp (by ring))
  have hsumu : Summable (fun x : ℤ × ℤ ↦ (aco₁ x : ℝ) * gw t' x) := by
    refine Summable.of_norm_bounded (summable_abs_gw ht') fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gw_nonneg t' x)]
    exact mul_le_mul_of_nonneg_right (abs_aco₁_le x) (gw_nonneg t' x)
  have hsum := (hsumu.comp_injective hψ).congr hterm
  have hP := (hasSum_thA (by positivity : 0 < 2 * t')).mul
    (hasSum_thD (by positivity : 0 < 8 * t')) hsum
  have := (hψ.hasSum_iff hvan).1 (hP.congr_fun fun y ↦ hterm y)
  simpa [G₁, F₁, t'] using this

lemma hasSum_G₁ {t : ℝ} (ht : 0 < t) :
    HasSum (fun x : ℤ × ℤ ↦ (aco₁ x : ℂ) * rexp (-(2 * π * nrm x / 8) * t)) (G₁ t : ℂ) := by
  have h := hasSum_G₁_real ht
  rw [← hasSum_ofReal] at h
  refine h.congr_fun fun x ↦ ?_
  simp only [gw, nrm]
  push_cast
  congr 2; ring

/-- **`L₁` is the lattice Dirichlet series** for `Re s > 3/2`. -/
theorem hasSum_L₁ {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun x : ℤ × ℤ ↦ (aco₁ x : ℂ) / (nrm x : ℂ) ^ s) (L₁ s) := by
  have hc : (0 : ℝ) < 8 := by norm_num
  have hs0 : 0 < s.re := by linarith
  have hM := hasSum_mellin (a := fun x ↦ (aco₁ x : ℂ)) (p := fun x ↦ 2 * π * nrm x / 8)
    (F := fun t ↦ (G₁ t : ℂ)) (s := s)
    (fun x ↦ (aco₁_eq_zero_or_nrm_pos x).imp (fun h ↦ by simp [h]) fun h ↦ by
      have : (0 : ℝ) < nrm x := by exact_mod_cast h
      positivity)
    hs0 (fun t ht ↦ hasSum_G₁ ht)
    (summable_lattice_div aco₁ abs_aco₁_le aco₁_eq_zero_or_nrm_pos hc hs)
  have hΛ : mellin (fun t ↦ (G₁ t : ℂ)) s = Λ₁ s := by
    rw [Λ₁, isStrong_fePair.Λ_eq]; rfl
  rw [hΛ] at hM
  have hΓ := Complex.Gamma_ne_zero_of_re_pos hs0
  have := hM.mul_left (((2 * π / 8 : ℝ) : ℂ) ^ s * (Complex.Gamma s)⁻¹)
  convert this using 1
  · funext x
    rcases aco₁_eq_zero_or_nrm_pos x with h0 | hpos
    · simp [h0]
    have hN : (0 : ℝ) ≤ nrm x := by exact_mod_cast hpos.le
    have hlam : (0 : ℝ) ≤ 2 * π / 8 := by positivity
    rw [show ((2 * π * nrm x / 8 : ℝ) : ℂ) = ((2 * π / 8 : ℝ) : ℂ) * ((nrm x : ℝ) : ℂ) by
      push_cast; ring, Complex.mul_cpow_ofReal_nonneg hlam hN]
    have h1 : ((2 * π / 8 : ℝ) : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; exfalso
      exact (by positivity : (2 * π / 8 : ℝ) ≠ 0) (by exact_mod_cast h)
    rw [Complex.ofReal_intCast]
    field_simp
  · rw [L₁]; ring

/-- The `n`-th lattice coefficient of the level-64 form. -/
def c₁ (n : ℕ) : ℤ := ∑ x ∈ (box n).filter (fun x ↦ nrm x = n), aco₁ x

/-- **`L₁` is the Dirichlet series of `c₁`** for `Re s > 3/2`. -/
theorem hasSum_c₁ {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun n : ℕ ↦ (c₁ n : ℂ) / (n : ℂ) ^ s) (L₁ s) := by
  have h := (hasSum_L₁ hs).tsum_fiberwise (fun x ↦ (nrm x).toNat)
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
  rw [hset, Finset.tsum_subtype' _ (fun x ↦ (aco₁ x : ℂ) / (nrm x : ℂ) ^ s), c₁,
    Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.mem_filter] at hx
  rw [hx.2]; push_cast; rfl

/-- The sign flip `(p, q) ↦ ((-1)^{q/2} p, q)`. -/
def flip (x : ℤ × ℤ) : ℤ × ℤ := (if (x.2 / 2) % 2 = 0 then x.1 else -x.1, x.2)

lemma flip_flip (x : ℤ × ℤ) : flip (flip x) = x := by
  simp only [flip]; ext <;> simp only <;> split_ifs <;> simp

lemma nrm_flip (x : ℤ × ℤ) : nrm (flip x) = nrm x := by
  simp only [flip, nrm]; split_ifs <;> ring

lemma mem_flip {n : ℕ} {x : ℤ × ℤ} (hx : x ∈ (box n).filter (fun x ↦ nrm x = n)) :
    flip x ∈ (box n).filter (fun x ↦ nrm x = n) := by
  simp only [Finset.mem_filter, box, Finset.mem_product, Finset.mem_Icc, nrm_flip] at hx ⊢
  refine ⟨⟨?_, hx.1.2⟩, hx.2⟩
  simp only [flip]
  split_ifs <;> omega

lemma sq_add_sq_mod_eight (p q : ℤ) : (p ^ 2 + q ^ 2) % 8 = ((p % 8) ^ 2 + (q % 8) ^ 2) % 8 := by
  simp [pow_two, Int.add_emod, Int.mul_emod]

lemma nrm_mod_eight {p q : ℤ} (hp : p % 2 = 1) :
    (q % 4 = 0 → (p ^ 2 + q ^ 2) % 8 = 1) ∧ (q % 4 = 2 → (p ^ 2 + q ^ 2) % 8 = 5) ∧
      (q % 2 = 1 → (p ^ 2 + q ^ 2) % 8 = 2) := by
  rw [sq_add_sq_mod_eight]
  have e1 : q % 4 = (q % 8) % 4 := by omega
  have e2 : q % 2 = (q % 8) % 2 := by omega
  have hp' : (p % 8) % 2 = 1 := by omega
  rw [e1, e2]
  have hr0 := Int.emod_nonneg p (by norm_num : (8 : ℤ) ≠ 0)
  have hr1 := Int.emod_lt_of_pos p (by norm_num : (0 : ℤ) < 8)
  have hs0 := Int.emod_nonneg q (by norm_num : (8 : ℤ) ≠ 0)
  have hs1 := Int.emod_lt_of_pos q (by norm_num : (0 : ℤ) < 8)
  generalize p % 8 = r at *
  generalize q % 8 = s at *
  interval_cases r <;> interval_cases s <;> omega

/-- Pointwise: `aco₁ (flip x) = χ₈ (N x) · aco x`. -/
lemma aco₁_flip {n : ℕ} {x : ℤ × ℤ} (hx : nrm x = n) :
    aco₁ (flip x) = ZMod.χ₈ (n : ZMod 8) * aco x := by
  rw [ZMod.χ₈_nat_eq_if_mod_eight n]
  simp only [nrm] at hx
  have hm : x.1 % 2 = 1 → _ := fun h ↦ nrm_mod_eight (q := x.2) h
  rw [hx] at hm
  simp only [aco₁, aco, flip]
  split_ifs <;> omega

end BSDTrackA.CM64
