import BSDTrackA.FamilyCoeff
import BsdB.CNCoeff
import BsdB.RankPrime

/-!
# Analytic continuation and functional equation for all congruent-number curves `y² = x³ - n² x`

**Theorem** (`BSDTrackA.ECN_analytic`). For every odd squarefree `n`, the Hasse–Weil L-series of
`E_n : y² = x³ - n² x` (Mathlib's `WeierstrassCurve.LSeries`) extends to an entire function `L`,
and `Λ(s) = (√(32 n²)/(2π))^s Γ(s) L(s)` extends to an entire function with
`Λ(2 - s) = χ₄(n) J(2 | n) Λ(s)`.

**Theorem** (`BSDTrackA.bsdRank_ECN_iff`). For every prime `p ≡ 3 (mod 8)`, the rank part of
BSD for `E_p` is equivalent to `L(E_p, 1) ≠ 0` (Track B: `rank E_p(ℚ) = 0`).

Ingredients: the theta kernel `K n` of `E_n` with its functional equation (Fourier eigenvector
`J(x₁² + x₂² | n)`, CRT, `(1 + i)`-rotation), the Mellin transform, the Dirichlet coefficients
`J(m | n) · cfun m` with their Hecke relations, and Track B's coefficient interface
`LFunction_ECN_eq_of`.
-/

open WeierstrassCurve Real

namespace BSDTrackA

open Family

variable {n : ℕ}

lemma LFunction_ECN_eq_cn (hsq : Squarefree n) (hn : Odd n) :
    ∀ k, 0 < k → (BsdB.ECN n).LFunction k = cn n k :=
  BsdB.LFunction_ECN_eq_of n hsq (cn n) (cn_one n) (fun _ _ h ↦ cn_mul n h) (cn_bad hn)
    (fun p hp h3 hpn ↦ cn_prime_three p hp h3 hpn) (fun p hp h1 hpn ↦ cn_prime_one hn p hp h1 hpn)

lemma LSeries_ECN_eq_Ln (hsq : Squarefree n) (hn : Odd n) {s : ℂ} (hs : 3 / 2 < s.re) :
    (BsdB.ECN n).LSeries s = Ln n hsq hn s := by
  rw [WeierstrassCurve.LSeries]
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
  rw [LSeries_congr (g := fun m ↦ (cn n m : ℂ)) (fun {m} hm ↦ by
    simp [LFunction_ECN_eq_cn hsq hn m (Nat.pos_of_ne_zero hm)]) s]
  rw [LSeries, ← (hasSum_cn hsq hn hs).tsum_eq]
  congr 1
  funext m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [LSeries.term, Complex.zero_cpow hs0]
  · rw [LSeries.term_of_ne_zero hm.ne']

/-- **Analytic continuation and functional equation of `L(y² = x³ - n² x, s)` for every odd
squarefree `n`.** -/
theorem ECN_analytic (hsq : Squarefree n) (hn : Odd n) :
    ∃ L Λ : ℂ → ℂ, Differentiable ℂ L ∧ Differentiable ℂ Λ ∧
      (∀ s : ℂ, 3 / 2 < s.re → (BsdB.ECN n).LSeries s = L s) ∧
      (∀ s : ℂ, 0 < s.re →
        Λ s = ((√32 * n / (2 * π) : ℝ) : ℂ) ^ s * Complex.Gamma s * L s) ∧
      ∀ s : ℂ, Λ (2 - s) =
        ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℂ) * (jacobiSym 2 n : ℂ) * Λ s := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hc := cN_pos hn0
  refine ⟨Ln n hsq hn, Λn n hsq hn, differentiable_Ln hsq hn, differentiable_Λn hsq hn,
    fun s hs ↦ LSeries_ECN_eq_Ln hsq hn hs, fun s hs ↦ ?_,
    fun s ↦ Λn_functional_equation hsq hn s⟩
  have hΓ := Complex.Gamma_ne_zero_of_re_pos hs
  have ha : (0 : ℝ) ≤ 2 * π / cN n := by positivity
  have hb : (0 : ℝ) ≤ √32 * n / (2 * π) := by positivity
  have hab : ((√32 * n / (2 * π) : ℝ) : ℂ) ^ s * ((2 * π / cN n : ℝ) : ℂ) ^ s = 1 := by
    rw [← Complex.mul_cpow_ofReal_nonneg hb ha]
    have : √32 * n / (2 * π) * (2 * π / cN n) = 1 := by
      unfold cN; field_simp
    rw [← Complex.ofReal_mul, this]; simp
  rw [Ln]
  field_simp
  linear_combination (Λn n hsq hn s) * hab.symm

/-- **For every prime `p ≡ 3 (mod 8)`, the rank part of BSD for `y² = x³ - p² x` is equivalent
to the non-vanishing of `L(E_p, 1)`.** -/
theorem bsdRank_ECN_iff {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3) :
    BSDRank (BsdB.ECN p) ↔
      Ln p hp.squarefree (hp.odd_of_ne_two (by rintro rfl; norm_num at h8)) 1 ≠ 0 := by
  set hsq := hp.squarefree
  set hn := hp.odd_of_ne_two (by rintro rfl; norm_num at h8)
  have hL := differentiable_Ln hsq hn
  rw [BSDRank, BsdB.mwRank_ECN_of_prime_three_mod_eight hp h8]
  constructor
  · rintro ⟨f, hf, hfL, hord⟩
    -- `f = Ln` by the identity theorem
    have heq : ∀ z, f z = Ln p hsq hn z := by
      have hev : f =ᶠ[nhds (2 : ℂ)] Ln p hsq hn := by
        have : {s : ℂ | 3 / 2 < s.re} ∈ nhds (2 : ℂ) :=
          (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
        filter_upwards [this] with s hs
        rw [hfL s hs, LSeries_ECN_eq_Ln hsq hn hs]
      have := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
        (fun z _ ↦ hf.analyticAt z) (fun z _ ↦ hL.analyticAt z) isPreconnected_univ
        (Set.mem_univ 2) hev
      exact fun z ↦ this (Set.mem_univ z)
    have h0 : f 1 ≠ 0 := by
      have := (hf.analyticAt 1).analyticOrderAt_eq_zero.1
      simpa using this (by simpa using hord)
    rwa [heq] at h0
  · intro h
    refine ⟨Ln p hsq hn, hL, fun s hs ↦ (LSeries_ECN_eq_Ln hsq hn hs).symm, ?_⟩
    simpa using (hL.analyticAt 1).analyticOrderAt_eq_zero.2 h

end BSDTrackA
