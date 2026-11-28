import BsdB.PrimeSelmer
import Mathlib.NumberTheory.LSeries.Injectivity

/-!
# Track B: the parity statement for `E_p`, unconditionally

* `order_ne_top`: the entire continuation of `L(E_n, s)` (`n` odd squarefree) does not vanish
  identically near `s = 1`, since its Dirichlet coefficients start with `a₁ = 1`
  (identity theorem + `LSeries_eventually_eq_zero_iff'`). So `ord_{s=1} L(E_n, s)` is finite.
* `ECN_prime_parity`: for every odd prime `p`, with `k = ord_{s=1} L(E_p, s)` and
  `#Ш(E_p)[2] = 2^t` (the index of the descent image in `Sel⁽²⁾`),
  `rank E_p(ℚ) + t ≡ k (mod 2)`.
-/

open Complex Filter Topology BSDTrackA BSDTrackA.Family

namespace BsdB.ParityFinite

variable {n : ℕ}

lemma LSeries_cn_eq (hsq : Squarefree n) (hn : Odd n) {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeries (fun m => (cn n m : ℂ)) s = Ln n hsq hn s := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
  rw [LSeries, ← (hasSum_cn hsq hn hs).tsum_eq]
  congr 1
  funext m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [LSeries.term, Complex.zero_cpow hs0]
  · rw [LSeries.term_of_ne_zero hm.ne']

lemma summable_cn (hsq : Squarefree n) (hn : Odd n) :
    LSeriesSummable (fun m => (cn n m : ℂ)) 2 := by
  have hs : 3 / 2 < (2 : ℂ).re := by norm_num
  refine (hasSum_cn hsq hn hs).summable.congr (fun m => ?_)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [LSeries.term]
  · rw [LSeries.term_of_ne_zero hm.ne']

/-- **`L(E_n, s)` has finite order of vanishing at `s = 1`.** -/
theorem order_ne_top (hsq : Squarefree n) (hn : Odd n) {L : ℂ → ℂ} (hL : Differentiable ℂ L)
    (hLS : ∀ s : ℂ, 3 / 2 < s.re → (BsdB.ECN n).LSeries s = L s) :
    analyticOrderAt L 1 ≠ ⊤ := by
  intro htop
  have hev := analyticOrderAt_eq_top.1 htop
  have hzero : Set.EqOn L 0 Set.univ :=
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun z _ => hL.analyticAt z)
      isPreconnected_univ (Set.mem_univ 1) hev
  have hLS0 : (fun x : ℝ => LSeries (fun m => (cn n m : ℂ)) x) =ᶠ[atTop] 0 := by
    filter_upwards [eventually_gt_atTop (3 / 2 : ℝ)] with x hx
    have hx' : 3 / 2 < ((x : ℂ)).re := by simpa using hx
    rw [LSeries_cn_eq hsq hn hx', ← LSeries_ECN_eq_Ln hsq hn hx', hLS _ hx']
    exact hzero (Set.mem_univ _)
  rcases LSeries_eventually_eq_zero_iff'.1 hLS0 with h | h
  · have := h 1 one_ne_zero
    simp [cn, CM32.cfun_one, jacobiSym.one_left] at this
  · have := (summable_cn hsq hn).abscissaOfAbsConv_le
    rw [h] at this
    exact absurd this (by simp)

/-- **Parity for `E_p`, every odd prime `p`**: `rank E_p(ℚ) + dim_{𝔽₂} Ш(E_p)[2] ≡
ord_{s=1} L(E_p, s) (mod 2)`, with `#Ш[2] = 2^t` read as the index of the descent image in the
2-Selmer group and `ord` finite. -/
theorem ECN_prime_parity {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∀ z : ℂ, 3 / 2 < z.re → (BsdB.ECN p).LSeries z = L z) ∧
      ∃ k t : ℕ, analyticOrderAt L 1 = k ∧
        ((descentHom (BsdB.ECN p) 0 (p : ℚ) (-(p : ℚ)) (BsdB.ECN_isRoots p) two_ne_zero
          (BsdB.CNLocal.ECN_ne₁₂ hp.squarefree) (BsdB.CNLocal.ECN_ne₁₃ hp.squarefree)
          (BsdB.CNLocal.ECN_ne₂₃ hp.squarefree)).range.addSubgroupOf
          (PrimeSelmer.Sel hp)).index = 2 ^ t ∧
        (Even (Module.finrank ℤ (BsdB.ECN p).toAffine.Point + t) ↔ Even k) := by
  obtain ⟨s, hs, L, hL, hLS, hpar⟩ := PrimeSelmer.ECN_prime_selmer_parity hp hp2
  have hne := order_ne_top hp.squarefree (hp.odd_of_ne_two hp2) hL hLS
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hne
  have hform := Selmer.two_pow_rank_add_two_mul_index (BsdB.ECN_isRoots p)
    (BsdB.CNLocal.ECN_ne₁₂ hp.squarefree) (BsdB.CNLocal.ECN_ne₁₃ hp.squarefree)
    (BsdB.CNLocal.ECN_ne₂₃ hp.squarefree)
  rw [hs] at hform
  set r := Module.finrank ℤ (BsdB.ECN p).toAffine.Point
  set idx := ((descentHom (BsdB.ECN p) 0 (p : ℚ) (-(p : ℚ)) (BsdB.ECN_isRoots p) two_ne_zero
    (BsdB.CNLocal.ECN_ne₁₂ hp.squarefree) (BsdB.CNLocal.ECN_ne₁₃ hp.squarefree)
    (BsdB.CNLocal.ECN_ne₂₃ hp.squarefree)).range.addSubgroupOf (PrimeSelmer.Sel hp)).index
  obtain ⟨t, -, ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left _ hform)
  rw [ht, ← pow_add] at hform
  have hrt : r + 2 + t = s + 2 := Nat.pow_right_injective (le_refl 2) hform
  refine ⟨L, hL, hLS, k, t, hk.symm, ht, ?_⟩
  rw [hpar k hk.symm, show r + t = s by omega]

end BsdB.ParityFinite
