import BSDTrackA.OMA.J1728Modularity
import BSDTrackA.OMA.J0Modularity
import BSDTrackA.OMA.TunnellOddCentral
import BSDTrackA.BSDFamily
import BSDTrackA.FormalConjecturesCompat
import BSDTrackA.HasseLSeries

/-!
# Left to Solve's modularity and central-value theorems, connected to `BSDRank` (L-29)

The two imported files (`BSDTrackA.OMA.J1728Modularity`, `BSDTrackA.OMA.TunnellOddCentral`, from
lefttosolve2/open-math-agents, Apache-2.0) are stated with their own conventions. This file restates
what they give in the language of this repository (`BSDRank`, `Ln`, `WeakBSD`).

* `lSeries_entire_of_cuspForm`: a weight-2 cusp form on `Γ₀(N)` whose `q`-coefficients are the
  `W.LFunction n` gives an entire continuation of `W.LSeries` from `Re s > 3/2` (Hasse's half-plane;
  the identity theorem extends the agreement on `Re s > 2`).
* `lSeries_entire_j1728`: **every** curve `y² = x³ + a x` (`a ∈ ℚ`, `a ≠ 0`) has an entire
  continuation, so `BSDRank ↔ WeakBSD` for all of them (`bsdRank_iff_weakBSD_j1728`). This removes
  the analytic-continuation half of `BSDRank` for the whole `j = 1728` family (Banwait's curves
  `y² = x³ − D x` of ladder L1′ included). The rank half is untouched.
* `lSeries_entire_j0`: the same for **every** curve `y² = x³ + B` with `B ∈ ℤ`, `B ≠ 0` (`j = 0`;
  Left to Solve proves `a₁ = 1`, multiplicativity and agreement at prime powers; we assemble all
  coefficients), so `BSDRank ↔ WeakBSD` there too (`bsdRank_iff_weakBSD_j0`).
* `Ln_one_ne_zero_of_prime_three_mod_eight` and `bsdRank_ECN_prime_three_mod_eight`: for every prime
  `p ≡ 3 (mod 8)`, `L(E_p, 1) ≠ 0`, hence `BSDRank (y² = x³ − p² x)` holds **unconditionally**
  (Track B's `rank E_p(ℚ) = 0` and `bsdRank_ECN_iff`). Also in the `formal-conjectures` form
  (`weakBSD_ECN_prime_three_mod_eight`). Analytic rank 0: inside the known range (Coates–Wiles,
  Gross–Zagier–Kolyvagin); a formalisation, not new mathematics.
* `four_mul_Ln_one_mem_period_lattice`: for every odd squarefree `n`, `4 · L(E_n, 1) ∈ ℤ · Ω_n`
  with `Ω_n = ∫_n^∞ dx / √(x³ − n² x)`: the rank-0 leading-term rationality `R_0` with an explicit
  denominator, for the whole family.
-/

open WeierstrassCurve Complex

namespace BSDTrackA.OMA

/-- Two entire functions that agree on a right half-plane agree everywhere. -/
theorem eq_of_eq_on_re_gt {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (c : ℝ) (h : ∀ s : ℂ, c < s.re → f s = g s) (z : ℂ) : f z = g z := by
  have hev : f =ᶠ[nhds ((c + 1 : ℝ) : ℂ)] g := by
    have hm : {s : ℂ | c < s.re} ∈ nhds ((c + 1 : ℝ) : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hm] with s hs using h s hs
  exact (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z _ ↦ hf.analyticAt z)
    (fun z _ ↦ hg.analyticAt z) isPreconnected_univ (Set.mem_univ _) hev) (Set.mem_univ z)

/-- **A weight-2 cusp form on `Γ₀(N)` with the coefficients of `W` continues `L(W, s)`.**
`ModularForm.L` of the form is entire and equals `W.LSeries` on Hasse's half-plane `Re s > 3/2`. -/
theorem lSeries_entire_of_cuspForm {N : ℕ} [NeZero N] (W : WeierstrassCurve ℚ)
    (f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2)
    (hc : ∀ m : ℕ, 1 ≤ m → (UpperHalfPlane.qExpansion 1 f).coeff m = ((W.LFunction m : ℤ) : ℂ)) :
    Differentiable ℂ (ModularForm.L (two_pos : (0 : ℤ) < 2) f) ∧
      ∀ s : ℂ, 3 / 2 < s.re → ModularForm.L (two_pos : (0 : ℤ) < 2) f s = W.LSeries s := by
  have hdiff := CuspForm.differentiable_L (two_pos : (0 : ℤ) < 2) f
  -- agreement on `Re s > 2` (absolute convergence of the `q`-series)
  have h2 : ∀ s : ℂ, 2 < s.re → ModularForm.L (two_pos : (0 : ℤ) < 2) f s = W.LSeries s := by
    intro s hs
    have h := CuspForm.hasSum_L (two_pos : (0 : ℤ) < 2) f (s := s) (by push_cast; linarith)
    rw [CongruenceSubgroup.strictWidthInfty_Gamma0 N] at h
    simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at h
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
    have he : LSeries.term (Int.cast ∘ ⇑W.LFunction) s =
        fun m : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff m / (m : ℂ) ^ s := by
      funext m
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [Complex.zero_cpow hs0]
      · simp only [LSeries.term_of_ne_zero hm.ne', Function.comp_apply, hc m hm]
    unfold WeierstrassCurve.LSeries LSeries
    rw [he]
    exact h.tsum_eq.symm
  refine ⟨hdiff, fun s hs ↦ ?_⟩
  -- extend to `Re s > 3/2` by the identity theorem on the (convex) half-plane
  let U : Set ℂ := {s | 3 / 2 < s.re}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU : IsPreconnected U := (convex_halfSpace_re_gt (3 / 2)).isPreconnected
  have hW : AnalyticOnNhd ℂ W.LSeries U :=
    (HasseLSeries.lSeries_differentiableOn W).analyticOnNhd hUo
  have hev : ModularForm.L (two_pos : (0 : ℤ) < 2) f =ᶠ[nhds (3 : ℂ)] W.LSeries := by
    have hm : {s : ℂ | 2 < s.re} ∈ nhds (3 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hm] with s hs using h2 s hs
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z _ ↦ hdiff.analyticAt z) hW hU
    (show (3 : ℂ) ∈ U by norm_num [U]) hev hs

/-! ### `j = 1728`: every `y² = x³ + a x` -/

/-- **Entire continuation of `L(y² = x³ + a x, s)` for every `a ≠ 0` in `ℚ`** (modularity of the
`j = 1728` family, Left to Solve). -/
theorem lSeries_entire_j1728 (a : ℚ) (ha : a ≠ 0) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ s : ℂ, 3 / 2 < s.re → f s = (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℚ).LSeries s := by
  obtain ⟨N, hN, f, hf⟩ := OMAJ1728.OMARatQuartic.main a ha
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨hd, hL⟩ := lSeries_entire_of_cuspForm (N := N) _ f hf
  exact ⟨_, hd, hL⟩

/-- For every curve `y² = x³ + a x` over `ℚ` (`a ≠ 0`), the rank part of BSD in this repository's
form is exactly the `formal-conjectures` weak BSD: the continuation half is a theorem. -/
theorem bsdRank_iff_weakBSD_j1728 (a : ℚ) (ha : a ≠ 0) :
    BSDRank (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℚ) ↔
      FormalConjectures.WeakBSD (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℚ).toAffine := by
  rw [bsdRank_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨lSeries_entire_j1728 a ha, h⟩⟩

/-! ### `j = 0`: every `y² = x³ + B`, `B ∈ ℤ` -/

/-- Two multiplicative-type coefficient sequences that agree at `1` and at all prime powers agree
at every `m ≥ 1`. -/
theorem coeff_eq_of_primePow {a b : ℕ → ℂ} (h1 : a 1 = b 1)
    (ha : ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n)
    (hb : ∀ m n : ℕ, m.Coprime n → b (m * n) = b m * b n)
    (hp : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k → a (p ^ k) = b (p ^ k)) :
    ∀ m : ℕ, 1 ≤ m → a m = b m := by
  intro m
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hpp hk => exact fun _ ↦ hp p hpp k hk
  | zero => intro h; omega
  | one => exact fun _ ↦ h1
  | coprime m n hm hn hmn ihm ihn =>
    intro _
    rw [ha m n hmn, hb m n hmn, ihm (by omega), ihn (by omega)]

/-- **Entire continuation of `L(y² = x³ + B, s)` for every `B ≠ 0` in `ℤ`** (modularity of the
`j = 0` family, Left to Solve). -/
theorem lSeries_entire_j0 (B : ℤ) (hB : B ≠ 0) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ s : ℂ, 3 / 2 < s.re → f s = (⟨0, 0, 0, 0, (B : ℚ)⟩ : WeierstrassCurve ℚ).LSeries s := by
  obtain ⟨N, hN, f, h1, hmul, hpp⟩ := OMAJ0.DirectWeakBSD_J0FullModularityB.solution_R4H1 B hB
  have : NeZero N := ⟨hN.ne'⟩
  set W : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, (B : ℚ)⟩
  have hW := OMAJ1728.OMAHecke.isMultiplicative_LFunction W
  have hc : ∀ m : ℕ, 1 ≤ m → (UpperHalfPlane.qExpansion 1 f).coeff m = ((W.LFunction m : ℤ) : ℂ) :=
    coeff_eq_of_primePow (a := fun m ↦ (UpperHalfPlane.qExpansion 1 f).coeff m)
      (b := fun m ↦ ((W.LFunction m : ℤ) : ℂ)) (by simp [h1, hW.map_one]) hmul
      (fun m n hmn ↦ by simp [hW.map_mul_of_coprime hmn]) hpp
  obtain ⟨hd, hL⟩ := lSeries_entire_of_cuspForm (N := N) W f hc
  exact ⟨_, hd, hL⟩

/-- For every curve `y² = x³ + B` (`B ∈ ℤ`, `B ≠ 0`), `BSDRank ↔ WeakBSD`. -/
theorem bsdRank_iff_weakBSD_j0 (B : ℤ) (hB : B ≠ 0) :
    BSDRank (⟨0, 0, 0, 0, (B : ℚ)⟩ : WeierstrassCurve ℚ) ↔
      FormalConjectures.WeakBSD (⟨0, 0, 0, 0, (B : ℚ)⟩ : WeierstrassCurve ℚ).toAffine := by
  rw [bsdRank_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨lSeries_entire_j0 B hB, h⟩⟩

/-! ### `y² = x³ − p² x`, `p ≡ 3 (mod 8)`: `L(E_p,1) ≠ 0` and the rank part of BSD -/

/-- **`L(E_p, 1) ≠ 0` for every prime `p ≡ 3 (mod 8)`**, for this repository's continuation `Ln`. -/
theorem Ln_one_ne_zero_of_prime_three_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3) :
    Family.Ln p hp.squarefree (hp.odd_of_ne_two (by rintro rfl; norm_num at h8)) 1 ≠ 0 := by
  set hsq := hp.squarefree
  set hn := hp.odd_of_ne_two (by rintro rfl; norm_num at h8)
  obtain ⟨L, hLan, hLser, hL1⟩ :=
    OMATunnellOdd.TunnellOddPeriod.prime_three_mod_eight_nonvanishing p hp h8
  have hLd : Differentiable ℂ L := fun z ↦ (hLan z).differentiableAt
  have heq := eq_of_eq_on_re_gt (Family.differentiable_Ln hsq hn) hLd 2 (fun s hs ↦ by
    rw [hLser s hs, ← LSeries_ECN_eq_Ln hsq hn (s := s) (by linarith)]; rfl) 1
  rwa [heq]

/-- **The rank part of BSD holds for `y² = x³ − p² x` for every prime `p ≡ 3 (mod 8)`**
(unconditional; analytic rank `0 =` Mordell–Weil rank `0`). -/
theorem bsdRank_ECN_prime_three_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3) :
    BSDRank (BsdB.ECN p) :=
  (bsdRank_ECN_iff hp h8).2 (Ln_one_ne_zero_of_prime_three_mod_eight hp h8)

/-- The same in the `formal-conjectures` form `WeierstrassCurve.Affine.Rat.weakBSD`. -/
theorem weakBSD_ECN_prime_three_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3) :
    FormalConjectures.WeakBSD (BsdB.ECN p).toAffine :=
  weakBSD_of_bsdRank (bsdRank_ECN_prime_three_mod_eight hp h8)

/-! ### `R_0` for the whole odd family: `4 L(E_n, 1) ∈ ℤ Ω_n` -/

/-- **Rationality of `L(E_n, 1)/Ω_n` with denominator `4`**, for every odd squarefree `n`, with
`Ω_n = ∫_n^∞ dx / √(x³ − n² x)` (the real period up to the factor `2`). -/
theorem four_mul_Ln_one_mem_period_lattice {n : ℕ} (hsq : Squarefree n) (hn : Odd n) :
    ∃ z : ℤ, 4 * Family.Ln n hsq hn 1 =
      (z : ℂ) * (((∫ x in Set.Ioi (n : ℝ), (Real.sqrt (x ^ 3 - (n : ℝ) ^ 2 * x))⁻¹ : ℝ)) : ℂ) := by
  obtain ⟨L, hLan, hLser, z, hz⟩ :=
    OMATunnellOdd.TunnellOddPeriod.odd_central_value_integrality n hsq hn
  have hLd : Differentiable ℂ L := fun w ↦ (hLan w).differentiableAt
  have heq := eq_of_eq_on_re_gt (Family.differentiable_Ln hsq hn) hLd 2 (fun s hs ↦ by
    rw [hLser s hs, ← LSeries_ECN_eq_Ln hsq hn (s := s) (by linarith)]; rfl) 1
  exact ⟨z, by rw [heq, hz]; rfl⟩

end BSDTrackA.OMA
