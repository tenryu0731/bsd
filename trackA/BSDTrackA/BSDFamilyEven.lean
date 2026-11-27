import BSDTrackA.FamilyEvenCoeff
import BSDTrackA.BSDFamilyNeg
import BsdB.RankTwoP37

/-!
# Even congruent-number curves `y² = x³ - (2m)² x`, `m` odd squarefree

**Theorem** (`BSDTrackA.ECN_even_analytic`). The Hasse–Weil L-series of `E_{2m}` extends to an
entire function `L`, and `Λ(s) = (8m/(2π))^s Γ(s) L(s)` (conductor `64 m²`) extends to an entire
function with `Λ(2 - s) = χ₄(m) Λ(s)`.

**Theorem** (`BSDTrackA.bsdRank_ECN_two_iff`). For every prime `p ≡ 5 (mod 8)`, the rank part of
BSD for `y² = x³ - (2p)² x` is equivalent to `L(E_{2p}, 1) ≠ 0` (Track B: rank 0).

**Theorem** (`BSDTrackA.LnE_one_eq_zero_of_mod_four`). For `m ≡ 3 (mod 4)` the root number is
`-1`, so `L(E_{2m}, 1) = 0`.
-/

open WeierstrassCurve Real

namespace BSDTrackA

open Family

variable {m : ℕ}

lemma squarefree_two_mul (hsq : Squarefree m) (hm : Odd m) : Squarefree (2 * m) :=
  Nat.squarefree_mul_iff.2 ⟨Nat.coprime_two_left.2 hm, Nat.squarefree_two, hsq⟩

lemma LFunction_ECN_two_eq_ce (hsq : Squarefree m) (hm : Odd m) :
    ∀ k, 0 < k → (BsdB.ECN (2 * m)).LFunction k = ce m k :=
  BsdB.LFunction_ECN_eq_of (2 * m) (squarefree_two_mul hsq hm) (ce m) (ce_one m)
    (fun _ _ h ↦ ce_mul m h) (ce_bad hm)
    (fun p hp h3 hpn ↦ ce_prime_three p hp h3 hpn) (fun p hp h1 hpn ↦ ce_prime_one hm p hp h1 hpn)

lemma LSeries_ECN_two_eq_LnE (hsq : Squarefree m) (hm : Odd m) {s : ℂ} (hs : 3 / 2 < s.re) :
    (BsdB.ECN (2 * m)).LSeries s = LnE m hsq hm s := by
  rw [WeierstrassCurve.LSeries]
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
  rw [LSeries_congr (g := fun k ↦ (ce m k : ℂ)) (fun {k} hk ↦ by
    simp [LFunction_ECN_two_eq_ce hsq hm k (Nat.pos_of_ne_zero hk)]) s]
  rw [LSeries, ← (hasSum_ce hsq hm hs).tsum_eq]
  congr 1
  funext k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [LSeries.term, Complex.zero_cpow hs0]
  · rw [LSeries.term_of_ne_zero hk.ne']

/-- **Analytic continuation and functional equation of `L(y² = x³ - (2m)² x, s)` for every odd
squarefree `m`.** -/
theorem ECN_even_analytic (hsq : Squarefree m) (hm : Odd m) :
    ∃ L Λ : ℂ → ℂ, Differentiable ℂ L ∧ Differentiable ℂ Λ ∧
      (∀ s : ℂ, 3 / 2 < s.re → (BsdB.ECN (2 * m)).LSeries s = L s) ∧
      (∀ s : ℂ, 0 < s.re →
        Λ s = ((8 * m / (2 * π) : ℝ) : ℂ) ^ s * Complex.Gamma s * L s) ∧
      ∀ s : ℂ, Λ (2 - s) = ((ZMod.χ₄ (m : ZMod 4) : ℤ) : ℂ) * Λ s := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hc := cE_pos hm0
  refine ⟨LnE m hsq hm, ΛE m hsq hm, differentiable_LnE hsq hm, differentiable_ΛE hsq hm,
    fun s hs ↦ LSeries_ECN_two_eq_LnE hsq hm hs, fun s hs ↦ ?_,
    fun s ↦ ΛE_functional_equation hsq hm s⟩
  have hΓ := Complex.Gamma_ne_zero_of_re_pos hs
  have hmR : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
  have ha : (0 : ℝ) ≤ 2 * π / cE m := by positivity
  have hb : (0 : ℝ) ≤ 8 * m / (2 * π) := by positivity
  have hab : ((8 * m / (2 * π) : ℝ) : ℂ) ^ s * ((2 * π / cE m : ℝ) : ℂ) ^ s = 1 := by
    rw [← Complex.mul_cpow_ofReal_nonneg hb ha]
    have : 8 * m / (2 * π) * (2 * π / cE m) = 1 := by
      unfold cE; field_simp
    rw [← Complex.ofReal_mul, this]; simp
  rw [LnE]
  field_simp
  linear_combination (ΛE m hsq hm s) * hab.symm

/-- `BSDRank (ECN (2m))` is `ord_{s=1} LnE = rank` (identity theorem). -/
theorem bsdRank_ECN_two_iff_order (hsq : Squarefree m) (hm : Odd m) :
    BSDRank (BsdB.ECN (2 * m)) ↔
      analyticOrderAt (LnE m hsq hm) 1 = (mwRank (BsdB.ECN (2 * m)) : ℕ∞) := by
  have hL := differentiable_LnE hsq hm
  constructor
  · rintro ⟨f, hf, hfL, hord⟩
    have hev : f =ᶠ[nhds (2 : ℂ)] LnE m hsq hm := by
      have : {s : ℂ | 3 / 2 < s.re} ∈ nhds (2 : ℂ) :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
      filter_upwards [this] with s hs
      rw [hfL s hs, LSeries_ECN_two_eq_LnE hsq hm hs]
    have heq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun z _ ↦ hf.analyticAt z) (fun z _ ↦ hL.analyticAt z) isPreconnected_univ
      (Set.mem_univ 2) hev
    have : f = LnE m hsq hm := funext fun z ↦ heq (Set.mem_univ z)
    rwa [← this]
  · intro h
    exact ⟨LnE m hsq hm, hL, fun s hs ↦ (LSeries_ECN_two_eq_LnE hsq hm hs).symm, h⟩

/-- **For every prime `p ≡ 5 (mod 8)`, the rank part of BSD for `y² = x³ - (2p)² x` is equivalent
to `L(E_{2p}, 1) ≠ 0`.** -/
theorem bsdRank_ECN_two_iff {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 5) :
    BSDRank (BsdB.ECN (2 * p)) ↔
      LnE p hp.squarefree (hp.odd_of_ne_two (by rintro rfl; norm_num at h8)) 1 ≠ 0 := by
  set hsq := hp.squarefree
  set hn := hp.odd_of_ne_two (by rintro rfl; norm_num at h8)
  have hA := (differentiable_LnE hsq hn).analyticAt 1
  rw [bsdRank_ECN_two_iff_order hsq hn, mwRank, BsdB.ECN_two_mul_rank_zero_of_prime_five_mod_eight hp h8]
  simpa using hA.analyticOrderAt_eq_zero

/-- **Root number `-1` for `m ≡ 3 (mod 4)`: `L(y² = x³ - (2m)² x, 1) = 0`.** -/
theorem LnE_one_eq_zero_of_mod_four (hsq : Squarefree m) (hm : Odd m) (h4 : m % 4 = 3) :
    LnE m hsq hm 1 = 0 := by
  have h := ΛE_functional_equation hsq hm 1
  have hε : εE m = -1 := by
    rw [εE, ZMod.χ₄_nat_eq_if_mod_four, if_neg (by omega), if_neg (by omega)]; norm_num
  rw [hε, show (2 : ℂ) - 1 = 1 by norm_num] at h
  have h0 : ΛE m hsq hm 1 = 0 := by linear_combination h / 2
  simp [LnE, h0]

/-- **For every prime `p ≡ 3 (mod 4)`, BSD (rank part) for `y² = x³ - (2p)² x` is equivalent to
`L'(E_{2p}, 1) ≠ 0` and `rank E_{2p}(ℚ) = 1`** (root number `-1`; Track B: rank `≤ 1`). -/
theorem bsdRank_ECN_two_iff_of_root_number_neg {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 3) :
    BSDRank (BsdB.ECN (2 * p)) ↔
      deriv (LnE p hp.squarefree (hp.odd_of_ne_two (by rintro rfl; omega))) 1 ≠ 0 ∧
        mwRank (BsdB.ECN (2 * p)) = 1 := by
  set hsq := hp.squarefree
  set hn := hp.odd_of_ne_two (by rintro rfl; omega)
  have hA := (differentiable_LnE hsq hn).analyticAt 1
  have h0 := LnE_one_eq_zero_of_mod_four hsq hn h4
  have hle : mwRank (BsdB.ECN (2 * p)) ≤ 1 := by
    rcases (by omega : p % 8 = 3 ∨ p % 8 = 7) with h | h
    · exact BsdB.ECN_two_mul_rank_le_one_of_prime_three_mod_eight hp h
    · exact BsdB.ECN_two_mul_rank_le_one_of_prime_seven_mod_eight hp h
  have hdo := hA.analyticOrderAt_deriv_add_one
  simp only [h0, sub_zero] at hdo
  have hd0 : analyticOrderAt (deriv (LnE p hsq hn)) 1 = 0 ↔ deriv (LnE p hsq hn) 1 ≠ 0 :=
    ((differentiable_LnE hsq hn).analyticAt 1).deriv.analyticOrderAt_eq_zero
  rw [bsdRank_ECN_two_iff_order hsq hn, ← hdo]
  constructor
  · intro h
    have hr : (mwRank (BsdB.ECN (2 * p)) : ℕ∞) = 1 := by
      have : (1 : ℕ∞) ≤ mwRank (BsdB.ECN (2 * p)) := by rw [← h]; exact le_add_self
      have h2 : (mwRank (BsdB.ECN (2 * p)) : ℕ∞) ≤ 1 := by exact_mod_cast hle
      exact le_antisymm h2 this
    refine ⟨hd0.1 ?_, by exact_mod_cast hr⟩
    rw [hr] at h
    exact enat_add_one_eq_one h
  · rintro ⟨hd, hr⟩
    rw [hd0.2 hd, hr]; simp

end BSDTrackA
