import BSDTrackA.CM32Theta

/-!
# The product identity `thA t · thC (4t) = 2 · thA (2t) · thB (8t)`

This is the lattice identity behind the Fricke involution of the level-32 CM newform: writing
`a = 4k+1`, `b = 2n+1`, the substitution `(p, q) = ((a+b)/2, (a-b)/2)` turns
`∑ a e^{-π(a²+b²)t}` into `2 ∑ (-1)^m (4k+1) e^{-2π((4k+1)² + 4m²)t}`.
-/

open Real Set Filter

namespace BSDTrackA.CM32

/-- The Gaussian weight `e^{-2π t (p² + q²)}`. -/
noncomputable def gw (t : ℝ) (x : ℤ × ℤ) : ℝ := rexp (-(2 * π * t) * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2))

lemma summable_abs_mul_exp {c : ℝ} (hc : 0 < c) :
    Summable (fun p : ℤ ↦ |(p : ℝ)| * rexp (-c * (p : ℝ) ^ 2)) := by
  have hn : Summable (fun n : ℕ ↦ (n : ℝ) * rexp (-c * (n : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      ((Real.summable_pow_mul_exp_neg_nat_mul 1 hc))
    simp only [pow_one]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · nlinarith [(Nat.one_le_cast (α := ℝ)).2 h]
    nlinarith
  refine Summable.of_nat_of_neg ?_ ?_
  · refine hn.congr fun n ↦ ?_
    simp
  · refine hn.congr fun n ↦ ?_
    simp

lemma summable_exp_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun p : ℤ ↦ rexp (-c * (p : ℝ) ^ 2)) := by
  have := (HurwitzZeta.hasSum_int_evenKernel (0 : ℝ) (show 0 < c / π by positivity)).summable
  refine this.congr fun p ↦ ?_
  congr 1; rw [add_zero]; field_simp

lemma summable_abs_gw {t : ℝ} (ht : 0 < t) :
    Summable (fun x : ℤ × ℤ ↦ |(x.1 : ℝ)| * gw t x) := by
  have hc : 0 < 2 * π * t := by positivity
  have := Summable.mul_of_nonneg (summable_abs_mul_exp hc) (summable_exp_sq hc)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine this.congr fun x ↦ ?_
  simp only [gw]
  rw [mul_assoc, ← Real.exp_add]
  congr 2; ring


lemma gw_swap (t : ℝ) (x : ℤ × ℤ) : gw t x.swap = gw t x := by
  simp only [gw, Prod.fst_swap, Prod.snd_swap]; ring_nf

lemma gw_nonneg (t : ℝ) (x : ℤ × ℤ) : 0 ≤ gw t x := (Real.exp_pos _).le

lemma summable_abs_gw' {t : ℝ} (ht : 0 < t) :
    Summable (fun x : ℤ × ℤ ↦ |(x.2 : ℝ)| * gw t x) := by
  have := (summable_abs_gw ht).comp_injective (Equiv.prodComm ℤ ℤ).injective
  refine this.congr fun x ↦ ?_
  simp only [Function.comp, Equiv.prodComm_apply]
  rw [gw_swap]; rfl

/-- `v (p,q) = [p + q ≡ 1 (4)] (p + q) e^{-2πt(p²+q²)}`. -/
noncomputable def vfun (t : ℝ) (x : ℤ × ℤ) : ℝ :=
  if (x.1 + x.2) % 4 = 1 then ((x.1 + x.2 : ℤ) : ℝ) * gw t x else 0

/-- `u (p,q) = [p + q ≡ 1 (4)] p e^{-2πt(p²+q²)}`. -/
noncomputable def ufun (t : ℝ) (x : ℤ × ℤ) : ℝ :=
  if (x.1 + x.2) % 4 = 1 then (x.1 : ℝ) * gw t x else 0

lemma summable_ufun {t : ℝ} (ht : 0 < t) : Summable (ufun t) := by
  refine Summable.of_norm_bounded (summable_abs_gw ht) fun x ↦ ?_
  simp only [ufun, Real.norm_eq_abs]
  split_ifs
  · rw [abs_mul, abs_of_nonneg (gw_nonneg t x)]
  · simp only [abs_zero]; exact mul_nonneg (abs_nonneg _) (gw_nonneg t x)

lemma vfun_eq (t : ℝ) (x : ℤ × ℤ) : vfun t x = ufun t x + ufun t x.swap := by
  simp only [vfun, ufun, Prod.fst_swap, Prod.snd_swap, gw_swap]
  rw [add_comm x.2 x.1]
  split_ifs
  · push_cast; ring
  · simp

lemma hasSum_vfun {t : ℝ} (ht : 0 < t) :
    HasSum (vfun t) (2 * ∑' x, ufun t x) := by
  have h1 := (summable_ufun ht).hasSum
  have h2 : HasSum (fun x : ℤ × ℤ ↦ ufun t x.swap) (∑' x, ufun t x) :=
    (Equiv.prodComm ℤ ℤ).hasSum_iff.2 h1
  convert h1.add h2 using 1
  · funext x; exact vfun_eq t x
  · ring

/-- The even-`p` part of `u` sums to zero (`p ↦ -p`). -/
lemma tsum_ufun_even {t : ℝ} :
    ∑' x, (if x.1 % 2 = 0 then ufun t x else 0) = 0 := by
  set w := fun x : ℤ × ℤ ↦ if x.1 % 2 = 0 then ufun t x else 0
  let e : ℤ × ℤ ≃ ℤ × ℤ := (Equiv.neg ℤ).prodCongr (Equiv.refl ℤ)
  have hw : ∀ x, w (e x) = - w x := by
    intro x
    simp only [w, e, ufun, Equiv.prodCongr_apply, Prod.map, Equiv.neg_apply, Equiv.refl_apply]
    have hg : gw t (-x.1, x.2) = gw t x := by simp [gw]
    rw [hg]
    by_cases h2 : x.1 % 2 = 0
    · have : ((-x.1 + x.2) % 4 = 1) ↔ ((x.1 + x.2) % 4 = 1) := by omega
      simp only [h2, show -x.1 % 2 = 0 by omega, ite_true, this]
      split_ifs <;> push_cast <;> ring
    · simp [h2]
  have := e.tsum_eq w
  simp only [hw, tsum_neg] at this
  linarith


lemma summable_of_le_abs_gw {t : ℝ} (ht : 0 < t) (f : ℤ × ℤ → ℝ)
    (hf : ∀ x, f x = 0 ∨ f x = ufun t x) : Summable f := by
  refine Summable.of_norm_bounded (summable_abs_gw ht) fun x ↦ ?_
  rcases hf x with h | h
  · rw [h, norm_zero]; exact mul_nonneg (abs_nonneg _) (gw_nonneg t x)
  · rw [h]; simp only [ufun, Real.norm_eq_abs]
    split_ifs
    · rw [abs_mul, abs_of_nonneg (gw_nonneg t x)]
    · simp only [abs_zero]; exact mul_nonneg (abs_nonneg _) (gw_nonneg t x)

lemma neg_one_pow_natAbs (m : ℤ) : (-1 : ℝ) ^ m.natAbs = if m % 2 = 0 then 1 else -1 := by
  rcases Int.emod_two_eq_zero_or_one m with h | h
  · rw [if_pos h]; exact Even.neg_one_pow (Int.natAbs_even.2 (Int.even_iff.2 h))
  · rw [if_neg (by omega)]; exact Odd.neg_one_pow (Int.natAbs_odd.2 (Int.odd_iff.2 h))

/-- The left side: `thA t · thC (4t) = ∑ v`. -/
lemma hasSum_vfun_AC {t : ℝ} (ht : 0 < t) : HasSum (vfun t) (thA t * thC (4 * t)) := by
  set φ : ℤ × ℤ → ℤ × ℤ := fun y ↦ (2 * y.1 + y.2 + 1, 2 * y.1 - y.2)
  have hφ : Function.Injective φ := by
    intro a b h
    simp only [φ, Prod.mk.injEq] at h
    ext <;> omega
  have hvan : ∀ x ∉ Set.range φ, vfun t x = 0 := by
    intro x hx
    simp only [vfun]
    rw [if_neg]
    intro h
    exact hx ⟨((x.1 + x.2 - 1) / 4, (x.1 - x.2 - 1) / 2), by
      simp only [φ]; ext <;> simp <;> omega⟩
  have hterm : ∀ y : ℤ × ℤ, vfun t (φ y) = ((4 * y.1 + 1 : ℝ) * rexp (-π * (4 * y.1 + 1) ^ 2 * t))
      * rexp (-π * (2 * y.2 + 1) ^ 2 * (4 * t) / 4) := by
    intro y
    simp only [vfun, φ, gw]
    rw [if_pos (by omega)]
    push_cast
    simp only [mul_assoc, ← Real.exp_add]
    exact congrArg₂ (· * ·) (by ring) (congrArg rexp (by ring))
  have hsum : Summable (fun y : ℤ × ℤ ↦ ((4 * y.1 + 1 : ℝ) * rexp (-π * (4 * y.1 + 1) ^ 2 * t))
      * rexp (-π * (2 * y.2 + 1) ^ 2 * (4 * t) / 4)) := by
    refine ((hasSum_vfun ht).summable.comp_injective hφ).congr fun y ↦ ?_
    exact hterm y
  have hP := (hasSum_thA ht).mul (hasSum_thC (by positivity : 0 < 4 * t)) hsum
  exact (hφ.hasSum_iff hvan).1 (hP.congr_fun fun y ↦ hterm y)

/-- The right side: `thA (2t) · thB (8t) = ∑ (odd-`p` part of `u`)`. -/
lemma hasSum_uodd_AB {t : ℝ} (ht : 0 < t) :
    HasSum (fun x ↦ if x.1 % 2 = 0 then 0 else ufun t x) (thA (2 * t) * thB (8 * t)) := by
  set uo : ℤ × ℤ → ℝ := fun x ↦ if x.1 % 2 = 0 then 0 else ufun t x
  set ψ : ℤ × ℤ → ℤ × ℤ := fun y ↦
    (if y.2 % 2 = 0 then 4 * y.1 + 1 else -(4 * y.1 + 1), 2 * y.2)
  have hψ : Function.Injective ψ := by
    intro a b h
    simp only [ψ, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hm : a.2 = b.2 := by omega
    ext
    · rw [hm] at h1; split_ifs at h1 <;> omega
    · exact hm
  have hvan : ∀ x ∉ Set.range ψ, uo x = 0 := by
    intro x hx
    simp only [uo, ufun]
    by_contra hne
    have h1 : ¬ x.1 % 2 = 0 := by intro h; simp [h] at hne
    have h2 : (x.1 + x.2) % 4 = 1 := by
      by_contra h; simp [h1, h] at hne
    apply hx
    by_cases hm : (x.2 / 2) % 2 = 0
    · refine ⟨((x.1 - 1) / 4, x.2 / 2), ?_⟩
      simp only [ψ, if_pos hm]; ext <;> simp <;> omega
    · refine ⟨((-x.1 - 1) / 4, x.2 / 2), ?_⟩
      simp only [ψ, if_neg hm]; ext <;> simp <;> omega
  have hterm : ∀ y : ℤ × ℤ, uo (ψ y) =
      ((4 * y.1 + 1 : ℝ) * rexp (-π * (4 * y.1 + 1) ^ 2 * (2 * t))) *
      (((-1 : ℝ) ^ y.2.natAbs) * rexp (-π * y.2 ^ 2 * (8 * t))) := by
    intro y
    simp only [uo, ψ, ufun, gw, neg_one_pow_natAbs]
    by_cases hm : y.2 % 2 = 0
    · rw [if_pos hm, if_neg (by omega), if_pos (by omega), if_pos hm]
      push_cast
      simp only [one_mul, mul_assoc, ← Real.exp_add]
      exact congrArg₂ (· * ·) (by ring) (congrArg rexp (by ring))
    · rw [if_neg hm, if_neg (by omega), if_pos (by omega), if_neg hm]
      push_cast
      simp only [neg_one_mul, mul_neg, neg_mul, neg_inj]
      simp only [one_mul, mul_assoc, ← Real.exp_add]
      exact congrArg₂ (· * ·) (by ring) (congrArg rexp (by ring))
  have hsum : Summable (fun y : ℤ × ℤ ↦
      ((4 * y.1 + 1 : ℝ) * rexp (-π * (4 * y.1 + 1) ^ 2 * (2 * t))) *
      (((-1 : ℝ) ^ y.2.natAbs) * rexp (-π * y.2 ^ 2 * (8 * t)))) := by
    have : Summable uo := summable_of_le_abs_gw ht uo fun x ↦ by
      simp only [uo]; split_ifs <;> simp
    exact (this.comp_injective hψ).congr hterm
  have hP := (hasSum_thA (by positivity : 0 < 2 * t)).mul
    (hasSum_thB (by positivity : 0 < 8 * t)) hsum
  exact (hψ.hasSum_iff hvan).1 (hP.congr_fun fun y ↦ hterm y)

/-- **The product identity** `thA t · thC (4t) = 2 · thA (2t) · thB (8t)`. -/
theorem thA_mul_thC {t : ℝ} (ht : 0 < t) :
    thA t * thC (4 * t) = 2 * (thA (2 * t) * thB (8 * t)) := by
  have hv := (hasSum_vfun_AC ht).unique (hasSum_vfun ht)
  rw [hv]
  congr 1
  have hsplit : ∀ x : ℤ × ℤ, ufun t x =
      (if x.1 % 2 = 0 then ufun t x else 0) + (if x.1 % 2 = 0 then 0 else ufun t x) := by
    intro x; split_ifs <;> simp
  have hse : Summable (fun x : ℤ × ℤ ↦ if x.1 % 2 = 0 then ufun t x else 0) :=
    summable_of_le_abs_gw ht _ fun x ↦ by split_ifs <;> simp
  rw [tsum_congr hsplit, hse.tsum_add (hasSum_uodd_AB ht).summable, tsum_ufun_even, zero_add,
    (hasSum_uodd_AB ht).tsum_eq]

end BSDTrackA.CM32
