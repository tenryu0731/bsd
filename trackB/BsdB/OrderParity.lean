import BSDTrackA.BSDFamily

/-!
# Parity of the analytic rank from the functional equation

`order_parity`: if `Λ` is analytic at `1`, `Λ(2 - s) = ε Λ(s)` and `ord_{s=1} Λ = k`, then
`ε = (-1)^k`.

`ECN_order_parity`: for every odd squarefree `n`, the entire continuation `L` of `L(E_n, s)`
satisfies `(-1)^{ord_{s=1} L} = χ₄(n) · (2 | n)` (the root number), for every finite order.
-/

open Complex Filter Topology

namespace BsdB.OrderParity

theorem order_parity {Λ : ℂ → ℂ} (hΛ : AnalyticAt ℂ Λ 1) {ε : ℂ}
    (hFE : ∀ s, Λ (2 - s) = ε * Λ s) {k : ℕ} (hk : analyticOrderAt Λ 1 = k) :
    ε = (-1) ^ k := by
  obtain ⟨g, hg, hg1, hev⟩ := hΛ.analyticOrderAt_eq_natCast.1 hk
  have hcont : Tendsto (fun s : ℂ => 2 - s) (𝓝 1) (𝓝 1) := by
    have : ContinuousAt (fun s : ℂ => 2 - s) 1 := by fun_prop
    simpa [show (2 : ℂ) - 1 = 1 by norm_num] using this.tendsto
  have hev2 := hcont.eventually hev
  have key : ∀ᶠ s in 𝓝[≠] (1 : ℂ), (-1) ^ k * g (2 - s) = ε * g s := by
    filter_upwards [nhdsWithin_le_nhds hev, nhdsWithin_le_nhds hev2, self_mem_nhdsWithin]
      with s h1 h2 hs
    have hs' : (s - 1) ^ k ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hs)
    rw [hFE, h1] at h2
    simp only [smul_eq_mul] at h2
    rw [show (2 - s - 1) = -(s - 1) by ring, neg_pow] at h2
    apply mul_left_cancel₀ hs'
    linear_combination -h2
  have hgc : ContinuousAt g 1 := hg.continuousAt
  have l1 : Tendsto (fun s => (-1) ^ k * g (2 - s)) (𝓝[≠] (1 : ℂ)) (𝓝 ((-1) ^ k * g 1)) := by
    have : Tendsto (fun s => g (2 - s)) (𝓝 (1 : ℂ)) (𝓝 (g 1)) := hgc.tendsto.comp hcont
    exact (this.const_mul _).mono_left nhdsWithin_le_nhds
  have l2 : Tendsto (fun s => ε * g s) (𝓝[≠] (1 : ℂ)) (𝓝 (ε * g 1)) :=
    (hgc.tendsto.const_mul _).mono_left nhdsWithin_le_nhds
  have h := tendsto_nhds_unique (l1.congr' key) l2
  exact (mul_right_cancel₀ hg1 h).symm

/-- `s ↦ A^s Γ(s)` is analytic and nonzero at `1` for `A > 0`. -/
lemma analyticAt_factor {A : ℝ} (hA : 0 < A) :
    AnalyticAt ℂ (fun s : ℂ => (A : ℂ) ^ s * Complex.Gamma s) 1 := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hopen.mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re)] with s hs
  refine DifferentiableAt.mul ?_ (Complex.differentiableAt_Gamma _ ?_)
  · exact (differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast hA.ne')))
  · intro m hm
    have : (s.re) = -(m : ℝ) := by rw [hm]; simp
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    have hs' : 0 < s.re := hs
    linarith

/-- **Parity of the analytic rank of `E_n` = root number**, for every odd squarefree `n`. -/
theorem ECN_order_parity {n : ℕ} (hsq : Squarefree n) (hn : Odd n) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∀ s : ℂ, 3 / 2 < s.re → (BsdB.ECN n).LSeries s = L s) ∧
      ∀ k : ℕ, analyticOrderAt L 1 = k →
        ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℂ) * (jacobiSym 2 n : ℂ) = (-1) ^ k := by
  obtain ⟨L, Λ, hL, hΛ, hLS, hΛL, hFE⟩ := BSDTrackA.ECN_analytic hsq hn
  refine ⟨L, hL, hLS, fun k hk => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.pos
  set A : ℝ := √32 * n / (2 * Real.pi)
  have hA : 0 < A := by positivity
  have hF := analyticAt_factor hA
  have hF1 : (A : ℂ) ^ (1 : ℂ) * Complex.Gamma 1 ≠ 0 := by
    rw [Complex.cpow_one, Complex.Gamma_one, mul_one]; exact_mod_cast hA.ne'
  have heq : Λ =ᶠ[𝓝 1] fun s => ((A : ℂ) ^ s * Complex.Gamma s) * L s := by
    have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re)] with s hs
    exact hΛL s hs
  have hord : analyticOrderAt Λ 1 = k := by
    rw [analyticOrderAt_congr heq, show (fun s => ((A : ℂ) ^ s * Complex.Gamma s) * L s) =
      (fun s => (A : ℂ) ^ s * Complex.Gamma s) * L from rfl, analyticOrderAt_mul hF (hL.analyticAt 1),
      hF.analyticOrderAt_eq_zero.2 hF1, zero_add, hk]
  exact order_parity (hΛ.analyticAt 1) hFE hord

/-- The root number `χ₄(n)·(2|n)` of `E_n` is `+1` for `n ≡ 1, 3 (mod 8)` and `-1` for
`n ≡ 5, 7 (mod 8)`. -/
lemma rootNumber_ECN {n : ℕ} (hn : Odd n) :
    ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℂ) * (jacobiSym 2 n : ℂ) =
      if n % 8 = 1 ∨ n % 8 = 3 then 1 else -1 := by
  have h4 : ZMod.χ₄ (n : ZMod 4) = if n % 4 = 1 then 1 else -1 := by
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    have : n % 2 = 1 := Nat.odd_iff.1 hn
    split_ifs <;> omega
  have h2 : jacobiSym 2 n = if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1 := by
    rw [jacobiSym.at_two hn, ZMod.χ₈_nat_eq_if_mod_eight]
    have : n % 2 = 1 := Nat.odd_iff.1 hn
    split_ifs <;> first | rfl | omega
  rw [h4, h2]
  have : n % 2 = 1 := Nat.odd_iff.1 hn
  split_ifs <;> (try norm_num) <;> omega

/-- **Analytic rank parity for `E_n`**: for `n ≡ 1, 3 (mod 8)` every finite order of vanishing of
`L(E_n, s)` at `s = 1` is even; for `n ≡ 5, 7 (mod 8)` it is odd. -/
theorem ECN_order_even_or_odd {n : ℕ} (hsq : Squarefree n) (hn : Odd n) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∀ s : ℂ, 3 / 2 < s.re → (BsdB.ECN n).LSeries s = L s) ∧
      ∀ k : ℕ, analyticOrderAt L 1 = k → (Even k ↔ (n % 8 = 1 ∨ n % 8 = 3)) := by
  obtain ⟨L, hL, hLS, hpar⟩ := ECN_order_parity hsq hn
  refine ⟨L, hL, hLS, fun k hk => ?_⟩
  have h := hpar k hk
  rw [rootNumber_ECN hn] at h
  rcases Nat.even_or_odd k with he | ho
  · rw [he.neg_one_pow] at h
    simp only [he, true_iff]
    by_contra hc
    simp only [hc, ite_false] at h
    norm_num at h
  · rw [ho.neg_one_pow] at h
    simp only [Nat.not_even_iff_odd.2 ho, false_iff]
    intro hc
    simp only [hc, ite_true] at h
    norm_num at h

end BsdB.OrderParity
