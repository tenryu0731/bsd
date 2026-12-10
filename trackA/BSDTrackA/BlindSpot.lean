import Mathlib

/-!
# Lemma "blind spot" (補題 盲点, K-02): the Iwasawa main-conjecture data do not see `Ш[p]`

Campaign K-02 (bsd-research/review/K-02-degenerate-derived.md §1, log/K.md K5) showed that for
`r ≥ 1` there are two `Λ`-modules (`Λ = ℤ_p⟦T⟧`), both with a square presentation and the same
characteristic element `T^r · g`, such that in "world A" the `Γ`-coinvariants are `ℤ_p^r`
(`Ш[p^∞] = 0`) while in "world B" they are `ℤ_p^r ⊕ (ℤ/p)²` (`Ш ⊇ (ℤ/p)²`).  Hence no function of
`L_p` (all its coefficients, derived heights in the `T`-direction, `𝔪`-adic order) decides
`Ш[p] = 0` at such `p`.

This file formalises the `r = 1` core (for `r ≥ 1` add the common summand `Λ/(T)^{r-1}`) over an
arbitrary commutative ring `Λ` with an evaluation `ev : Λ → O` killing `T` (for `Λ = ℤ_p⟦T⟧`:
`ev = constantCoeff`, and `coker(N) ⊗ Λ/T = coker(ev N)` by right exactness), and **finds the
exact condition**:

* `worldB_det` / `worldA_det` — for every `g ∈ (π, T)²` (`g = π²u + πT·t + T²k`) the two
  presentations have the same determinant `T·g`;
* `worldA_range` / `worldB_range` — the coinvariants: `range(ev N_A) = 0` (so `coker = O`), and
  `range(ev N_B) = 0 ⊕ πO ⊕ πO` (so `coker = O ⊕ O/π ⊕ O/π`);
* `worldB_torsion` — the classes of `e₁, e₂` span a copy of `(O/π)²` in `coker(ev N_B)`;
* `normalForm_det` / `mem_sq_of_normalForm` — **necessity**: if `N = diag(0, π, π) + T·M`
  (the normal form of any presentation whose coinvariants are `O ⊕ (O/π)²`, after constant
  base changes) and `det N = T·g` with `T` a non-zero-divisor, then `g ∈ (π², πT, T²) = (π, T)²`;
* `PowerSeries.mem_sq_iff_coeff` (one direction): in `O⟦T⟧`, `π² ∣ g(0)` and `π ∣ g'(0)` give
  `g ∈ (π, T)²`.

**Correction of the K-02 wording.** K-02 states the blind spot for "any `g` with `v(g(0)) ≥ 2`
(including those with the functional equation)".  The exact condition is `g ∈ (p, T)²`, i.e.
`v(g(0)) ≥ 2` **and** `v(g'(0)) ≥ 1` (`ord_𝔪 g ≥ 2`, consistent with K02-3
`dim Sel_p ≤ ord_𝔪 L_p`).  For `g` with the functional equation, K02-4 gives
`v(g'(0)) ≥ v(g(0))`, so the two conditions agree there and K-02's conclusions are unchanged; for
`g` without it (`v(g(0)) ≥ 2`, `p ∤ g'(0)`) world B does not exist.

Not formalised: that the modules have no non-zero finite submodule (projective dimension 1 over
the 2-dimensional regular local ring), the functional-equation symmetry of world B
(`ι`-skew-hermitian `M`), and the rational Schneider property.  Algebra only; an obstruction to a
strategy, not progress on BSD.
-/

namespace BSDTrackA.BlindSpot

open Matrix

variable {Λ O : Type*} [CommRing Λ] [CommRing O]

/-- World A: the `1 × 1` presentation `(T·g)`. -/
def NA (T g : Λ) : Matrix (Fin 1) (Fin 1) Λ := !![T * g]

/-- World B: a `3 × 3` presentation with determinant `T·(π²u + πT·t + T²k)`. -/
def NB (T π u t k : Λ) : Matrix (Fin 3) (Fin 3) Λ :=
  !![T, T, 0; 0, T, -π; π - π * u, π, π * t + T * k]

theorem worldA_det (T g : Λ) : (NA T g).det = T * g := by
  simp [NA]

/-- **Same characteristic element.** -/
theorem worldB_det (T π u t k : Λ) :
    (NB T π u t k).det = T * (π ^ 2 * u + π * T * t + T ^ 2 * k) := by
  rw [NB, det_fin_three]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two, empty_val',
    cons_val_fin_one, head_cons, tail_cons, head_fin_const]
  ring

theorem worldA_range (ev : Λ →+* O) (T g : Λ) (hT : ev T = 0) (v : Fin 1 → O) :
    v ∈ LinearMap.range ((NA T g).map ev).mulVecLin ↔ v = 0 := by
  have : (NA T g).map ev = 0 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [NA, hT]
  rw [this]
  simp

/-- **Coinvariants of world B**: `range(ev N_B) = 0 ⊕ πO ⊕ πO`. -/
theorem worldB_range (ev : Λ →+* O) (T π u t k : Λ) (hT : ev T = 0) (v : Fin 3 → O) :
    v ∈ LinearMap.range ((NB T π u t k).map ev).mulVecLin ↔
      v 0 = 0 ∧ ev π ∣ v 1 ∧ ev π ∣ v 2 := by
  have hM : (NB T π u t k).map ev =
      !![0, 0, 0; 0, 0, -ev π; ev π - ev π * ev u, ev π, ev π * ev t] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [NB, hT]
  rw [hM, LinearMap.mem_range]
  constructor
  · rintro ⟨w, rfl⟩
    simp only [mulVecLin_apply, mulVec, dotProduct, Fin.sum_univ_three, of_apply, cons_val',
      cons_val_zero, cons_val_one, cons_val_two, empty_val', cons_val_fin_one, head_cons,
      tail_cons, head_fin_const, zero_mul, add_zero, true_and]
    exact ⟨⟨-w 2, by ring⟩, ⟨(1 - ev u) * w 0 + w 1 + ev t * w 2, by ring⟩⟩
  · rintro ⟨h0, ⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨![0, b + ev t * a, -a], ?_⟩
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three, h0, ha, hb]
    ring

/-- **`Ш ⊇ (O/π)²` in world B**: `a·e₁ + b·e₂ ∈ range(ev N_B)` iff `π ∣ a` and `π ∣ b`, so the
classes of `e₁, e₂` span `(O/π)²` in the cokernel; in world A the cokernel is `O`
(`worldA_range`). -/
theorem worldB_torsion (ev : Λ →+* O) (T π u t k : Λ) (hT : ev T = 0) (a b : O) :
    ![0, a, b] ∈ LinearMap.range ((NB T π u t k).map ev).mulVecLin ↔ ev π ∣ a ∧ ev π ∣ b := by
  rw [worldB_range ev T π u t k hT]
  simp

/-- The determinant of a presentation in normal form `diag(0, π, π) + T·M`. -/
theorem normalForm_det (T π : Λ) (M : Matrix (Fin 3) (Fin 3) Λ) :
    (diagonal ![0, π, π] + T • M).det =
      T * (π ^ 2 * M 0 0 + T * (π * (M 0 0 * M 1 1 + M 0 0 * M 2 2 - M 0 1 * M 1 0
        - M 0 2 * M 2 0)) + T ^ 2 * M.det) := by
  simp [det_fin_three]
  ring

/-- **Necessity**: if a presentation in normal form has determinant `T·g` and `T` is a
non-zero-divisor, then `g ∈ (π², πT, T²)`. -/
theorem mem_sq_of_normalForm (T π g : Λ) (hT : T ∈ nonZeroDivisors Λ)
    (M : Matrix (Fin 3) (Fin 3) Λ) (hdet : (diagonal ![0, π, π] + T • M).det = T * g) :
    ∃ u t k : Λ, g = π ^ 2 * u + π * T * t + T ^ 2 * k := by
  rw [normalForm_det] at hdet
  refine ⟨M 0 0, M 0 0 * M 1 1 + M 0 0 * M 2 2 - M 0 1 * M 1 0 - M 0 2 * M 2 0, M.det, ?_⟩
  have h := (mul_cancel_left_mem_nonZeroDivisors hT).mp hdet
  rw [← h]
  ring

/-- In `O⟦T⟧`: if `π² ∣ g(0)` and `π ∣ g'(0)` then `g ∈ (π, T)²` in the explicit form used by
world B. -/
theorem PowerSeries.mem_sq_of_coeff (π u t : O) (g : PowerSeries O)
    (h0 : PowerSeries.coeff 0 g = π ^ 2 * u) (h1 : PowerSeries.coeff 1 g = π * t) :
    ∃ k : PowerSeries O, g = PowerSeries.C π ^ 2 * PowerSeries.C u +
      PowerSeries.C π * PowerSeries.X * PowerSeries.C t + PowerSeries.X ^ 2 * k := by
  set h := PowerSeries.mk fun n => PowerSeries.coeff (n + 1) g with hh
  refine ⟨PowerSeries.mk fun n => PowerSeries.coeff (n + 1) h, ?_⟩
  have e1 := PowerSeries.eq_shift_mul_X_add_const g
  have e2 := PowerSeries.eq_shift_mul_X_add_const h
  have hc0 : PowerSeries.constantCoeff g = π ^ 2 * u := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
  have hc1 : PowerSeries.constantCoeff h = π * t := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hh, PowerSeries.coeff_mk, h1]
  rw [← hh] at e1
  rw [hc0] at e1
  rw [hc1] at e2
  conv_lhs => rw [e1, e2]
  simp only [map_mul, map_pow]
  ring

/-- **Lemma "blind spot" (`r = 1`), over `ℤ_p⟦T⟧`.** For every `g` with `p² ∣ g(0)` and
`p ∣ g'(0)` there are two square presentations with the same determinant `T·g` whose
`Γ`-coinvariants are `ℤ_p` (world A) and `ℤ_p ⊕ (ℤ/p)²` (world B).  (Necessity of the condition:
`mem_sq_of_normalForm`.) -/
theorem blind_spot (p : ℕ) [Fact p.Prime] (g : PowerSeries ℤ_[p]) (u t : ℤ_[p])
    (h0 : PowerSeries.coeff 0 g = (p : ℤ_[p]) ^ 2 * u)
    (h1 : PowerSeries.coeff 1 g = (p : ℤ_[p]) * t) :
    ∃ (NA : Matrix (Fin 1) (Fin 1) (PowerSeries ℤ_[p]))
      (NB : Matrix (Fin 3) (Fin 3) (PowerSeries ℤ_[p])),
      NA.det = PowerSeries.X * g ∧ NB.det = PowerSeries.X * g ∧
      (∀ v, v ∈ LinearMap.range (NA.map PowerSeries.constantCoeff).mulVecLin ↔ v = 0) ∧
      (∀ a b : ℤ_[p], ![0, a, b] ∈ LinearMap.range (NB.map PowerSeries.constantCoeff).mulVecLin ↔
        (p : ℤ_[p]) ∣ a ∧ (p : ℤ_[p]) ∣ b) := by
  obtain ⟨k, hk⟩ := PowerSeries.mem_sq_of_coeff (p : ℤ_[p]) u t g h0 h1
  have hX : PowerSeries.constantCoeff (PowerSeries.X : PowerSeries ℤ_[p]) = 0 := by simp
  refine ⟨NA PowerSeries.X g, NB PowerSeries.X (PowerSeries.C (p : ℤ_[p])) (PowerSeries.C u)
    (PowerSeries.C t) k, worldA_det _ _, ?_, worldA_range _ _ _ hX, fun a b => ?_⟩
  · rw [worldB_det, hk]
  · rw [worldB_torsion _ _ _ _ _ _ hX]
    simp

end BSDTrackA.BlindSpot
