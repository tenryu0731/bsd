import BsdB.MonskyEven
import BsdB.GeneralParity
import BSDTrackA.BSDFamilyEven

/-!
# Track B: parity for every even squarefree congruent-number curve, unconditionally

For `E_{2m} : y² = x³ - (2m)²x` with `m` odd and squarefree:

* `ECN_even_order_even_iff`: every finite order of vanishing of `L(E_{2m}, s)` at `s = 1` is
  even iff `m ≡ 1 (mod 4)` (root number `χ₄(m)`, Track A's functional equation), and the order is
  finite (`a₁ = 1`).
* `ECN_even_selmer_parity`: `#Sel⁽²⁾(E_{2m}) = 2^d` with `d` even iff `m ≡ 1 (mod 4)`.
* `ECN_even_parity`: `rank E_{2m}(ℚ) + t ≡ ord_{s=1} L(E_{2m}, s) (mod 2)` with `#Ш[2] = 2^t`.

Together with `GeneralParity.ECN_parity` this covers every squarefree `n`.
-/

open Complex Filter Topology BSDTrackA BSDTrackA.Family WeierstrassCurve

namespace BsdB.ParityEven

variable {m : ℕ}

lemma LSeries_ce_eq (hsq : Squarefree m) (hm : Odd m) {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeries (fun k => (ce m k : ℂ)) s = LnE m hsq hm s := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
  rw [LSeries, ← (hasSum_ce hsq hm hs).tsum_eq]
  congr 1
  funext k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [LSeries.term, Complex.zero_cpow hs0]
  · rw [LSeries.term_of_ne_zero hk.ne']

lemma summable_ce (hsq : Squarefree m) (hm : Odd m) :
    LSeriesSummable (fun k => (ce m k : ℂ)) 2 := by
  have hs : 3 / 2 < (2 : ℂ).re := by norm_num
  refine (hasSum_ce hsq hm hs).summable.congr (fun k => ?_)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [LSeries.term]
  · rw [LSeries.term_of_ne_zero hk.ne']

/-- **`L(E_{2m}, s)` has finite order of vanishing at `s = 1`.** -/
theorem order_ne_top (hsq : Squarefree m) (hm : Odd m) {L : ℂ → ℂ} (hL : Differentiable ℂ L)
    (hLS : ∀ s : ℂ, 3 / 2 < s.re → (BsdB.ECN (2 * m)).LSeries s = L s) :
    analyticOrderAt L 1 ≠ ⊤ := by
  intro htop
  have hev := analyticOrderAt_eq_top.1 htop
  have hzero : Set.EqOn L 0 Set.univ :=
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun z _ => hL.analyticAt z)
      isPreconnected_univ (Set.mem_univ 1) hev
  have hLS0 : (fun x : ℝ => LSeries (fun k => (ce m k : ℂ)) x) =ᶠ[atTop] 0 := by
    filter_upwards [eventually_gt_atTop (3 / 2 : ℝ)] with x hx
    have hx' : 3 / 2 < ((x : ℂ)).re := by simpa using hx
    rw [LSeries_ce_eq hsq hm hx', ← LSeries_ECN_two_eq_LnE hsq hm hx', hLS _ hx']
    exact hzero (Set.mem_univ _)
  rcases LSeries_eventually_eq_zero_iff'.1 hLS0 with h | h
  · have := h 1 one_ne_zero
    simp [ce_one] at this
  · have := (summable_ce hsq hm).abscissaOfAbsConv_le
    rw [h] at this
    exact absurd this (by simp)

/-- **Analytic rank parity for `E_{2m}`**: every finite order of vanishing of `L(E_{2m}, s)` at
`s = 1` is even iff `m ≡ 1 (mod 4)`. -/
theorem ECN_even_order_even_iff (hsq : Squarefree m) (hm : Odd m) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∀ s : ℂ, 3 / 2 < s.re → (BsdB.ECN (2 * m)).LSeries s = L s) ∧
      ∀ k : ℕ, analyticOrderAt L 1 = k → (Even k ↔ m % 4 = 1) := by
  obtain ⟨L, Λ, hL, hΛ, hLS, hΛL, hFE⟩ := BSDTrackA.ECN_even_analytic hsq hm
  refine ⟨L, hL, hLS, fun k hk => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm.pos
  set A : ℝ := 8 * m / (2 * Real.pi)
  have hA : 0 < A := by positivity
  have hF := OrderParity.analyticAt_factor hA
  have hF1 : (A : ℂ) ^ (1 : ℂ) * Complex.Gamma 1 ≠ 0 := by
    rw [Complex.cpow_one, Complex.Gamma_one, mul_one]; exact_mod_cast hA.ne'
  have heq : Λ =ᶠ[𝓝 1] fun s => ((A : ℂ) ^ s * Complex.Gamma s) * L s := by
    have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re)] with s hs
    exact hΛL s hs
  have hord : analyticOrderAt Λ 1 = k := by
    rw [analyticOrderAt_congr heq, show (fun s => ((A : ℂ) ^ s * Complex.Gamma s) * L s) =
      (fun s => (A : ℂ) ^ s * Complex.Gamma s) * L from rfl,
      analyticOrderAt_mul hF (hL.analyticAt 1),
      hF.analyticOrderAt_eq_zero.2 hF1, zero_add, hk]
  have h := OrderParity.order_parity (hΛ.analyticAt 1) hFE hord
  have h4 : ZMod.χ₄ (m : ZMod 4) = if m % 4 = 1 then 1 else -1 := by
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    have : m % 2 = 1 := Nat.odd_iff.1 hm
    split_ifs <;> omega
  rw [h4] at h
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

/-- **2-Selmer parity for `E_{2m}`.** -/
theorem ECN_even_selmer_parity (hsq : Squarefree m) (hm : Odd m) :
    ∃ d : ℕ, Nat.card (MonskyEven.SelE hsq hm) = 2 ^ d ∧ (Even d ↔ m % 4 = 1) :=
  ⟨_, MonskyEven.card_selmer2E hsq hm, MonskyEven.even_dimE_iff hsq hm⟩

/-- **Parity for every even squarefree `n = 2m`**: `rank E_{2m}(ℚ) + dim_{𝔽₂} Ш(E_{2m})[2] ≡
ord_{s=1} L(E_{2m}, s) (mod 2)`, with `#Ш[2] = 2^t` read as the index of the descent image in
the 2-Selmer group and `ord` finite. -/
theorem ECN_even_parity (hsq : Squarefree m) (hm : Odd m) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∀ z : ℂ, 3 / 2 < z.re → (BsdB.ECN (2 * m)).LSeries z = L z) ∧
      ∃ k t : ℕ, analyticOrderAt L 1 = k ∧
        ((descentHom (BsdB.ECN (2 * m)) 0 ((2 * m : ℕ) : ℚ) (-((2 * m : ℕ) : ℚ))
          (BsdB.ECN_isRoots (2 * m)) two_ne_zero
          (BsdB.CNLocal.ECN_ne₁₂ (MonskyEven.sqfree_N hsq hm))
          (BsdB.CNLocal.ECN_ne₁₃ (MonskyEven.sqfree_N hsq hm))
          (BsdB.CNLocal.ECN_ne₂₃ (MonskyEven.sqfree_N hsq hm))).range.addSubgroupOf
          (MonskyEven.SelE hsq hm)).index = 2 ^ t ∧
        (Even (Module.finrank ℤ (BsdB.ECN (2 * m)).toAffine.Point + t) ↔ Even k) := by
  obtain ⟨d, hd, hpar⟩ := ECN_even_selmer_parity hsq hm
  obtain ⟨L, hL, hLS, hord⟩ := ECN_even_order_even_iff hsq hm
  have hne := order_ne_top hsq hm hL hLS
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hne
  have hN := MonskyEven.sqfree_N hsq hm
  have hform := Selmer.two_pow_rank_add_two_mul_index (BsdB.ECN_isRoots (2 * m))
    (BsdB.CNLocal.ECN_ne₁₂ hN) (BsdB.CNLocal.ECN_ne₁₃ hN) (BsdB.CNLocal.ECN_ne₂₃ hN)
  rw [hd] at hform
  set r := Module.finrank ℤ (BsdB.ECN (2 * m)).toAffine.Point
  obtain ⟨t, -, ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left _ hform)
  rw [ht, ← pow_add] at hform
  have hrt : r + 2 + t = d := Nat.pow_right_injective (le_refl 2) hform
  refine ⟨L, hL, hLS, k, t, hk.symm, ht, ?_⟩
  rw [hord k hk.symm, ← hpar, ← hrt]
  constructor
  · rintro ⟨j, hj⟩; exact ⟨j + 1, by omega⟩
  · rintro ⟨j, hj⟩; exact ⟨j - 1, by omega⟩

/-- **Parity for every squarefree congruent-number curve** `y² = x³ - n²x`:
`rank E_n(ℚ) + t ≡ ord_{s=1} L(E_n, s) (mod 2)`, `#Ш(E_n)[2] = 2^t`, `ord` finite. -/
theorem ECN_parity_squarefree {n : ℕ} (hn : Squarefree n) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∀ z : ℂ, 3 / 2 < z.re → (BsdB.ECN n).LSeries z = L z) ∧
      ∃ k t : ℕ, analyticOrderAt L 1 = k ∧
        ((descentHom (BsdB.ECN n) 0 (n : ℚ) (-(n : ℚ)) (BsdB.ECN_isRoots n) two_ne_zero
          (BsdB.CNLocal.ECN_ne₁₂ hn) (BsdB.CNLocal.ECN_ne₁₃ hn)
          (BsdB.CNLocal.ECN_ne₂₃ hn)).range.addSubgroupOf
          (Selmer.selmer2 (BsdB.ECN_isRoots n) (BsdB.CNLocal.ECN_ne₁₂ hn)
            (BsdB.CNLocal.ECN_ne₁₃ hn) (BsdB.CNLocal.ECN_ne₂₃ hn))).index = 2 ^ t ∧
        (Even (Module.finrank ℤ (BsdB.ECN n).toAffine.Point + t) ↔ Even k) := by
  rcases Nat.even_or_odd n with hev | hodd
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by obtain ⟨r, hr⟩ := hev; omega⟩
    have hm : Odd m := by
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | h
      · exfalso
        have := hn 2 ⟨r, by ring⟩
        exact absurd (Nat.isUnit_iff.1 this) (by norm_num)
      · exact h
    have hsq : Squarefree m := hn.squarefree_of_dvd (dvd_mul_left m 2)
    exact ECN_even_parity hsq hm
  · exact GeneralParity.ECN_parity hn hodd

end BsdB.ParityEven
