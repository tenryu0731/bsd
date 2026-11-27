import BSDTrackA.BSDFamily
import BsdB.RankPrime57

/-!
# Root number `-1`: primes `p ≡ 5, 7 (mod 8)`

For these `p`, `ε = χ₄(p) J(2|p) = -1`, so `L(E_p, 1) = 0` by the functional equation, and
Track B shows `rank E_p(ℚ) ≤ 1`. Hence the rank part of BSD for `E_p : y² = x³ - p² x` is
equivalent to `L'(E_p, 1) ≠ 0` together with `rank E_p(ℚ) = 1`.
-/

open WeierstrassCurve Real

namespace BSDTrackA

open Family

variable {n : ℕ}

/-- `BSDRank (ECN n)` is the statement `ord_{s=1} Ln = rank` for the specific continuation `Ln`
(identity theorem). -/
theorem bsdRank_ECN_iff_order (hsq : Squarefree n) (hn : Odd n) :
    BSDRank (BsdB.ECN n) ↔ analyticOrderAt (Ln n hsq hn) 1 = (mwRank (BsdB.ECN n) : ℕ∞) := by
  have hL := differentiable_Ln hsq hn
  constructor
  · rintro ⟨f, hf, hfL, hord⟩
    have hev : f =ᶠ[nhds (2 : ℂ)] Ln n hsq hn := by
      have : {s : ℂ | 3 / 2 < s.re} ∈ nhds (2 : ℂ) :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
      filter_upwards [this] with s hs
      rw [hfL s hs, LSeries_ECN_eq_Ln hsq hn hs]
    have heq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun z _ ↦ hf.analyticAt z) (fun z _ ↦ hL.analyticAt z) isPreconnected_univ
      (Set.mem_univ 2) hev
    have : f = Ln n hsq hn := funext fun z ↦ heq (Set.mem_univ z)
    rwa [← this]
  · intro h
    exact ⟨Ln n hsq hn, hL, fun s hs ↦ (LSeries_ECN_eq_Ln hsq hn hs).symm, h⟩

lemma enat_add_one_eq_one {x : ℕ∞} (h : x + 1 = 1) : x = 0 := by
  induction x using ENat.recTopCoe with
  | top => simp at h
  | coe m => norm_cast at h ⊢; omega

/-- Root number `-1` forces `Ln n 1 = 0`. -/
theorem Ln_one_eq_zero (hsq : Squarefree n) (hn : Odd n) (hε : εn n = -1) :
    Ln n hsq hn 1 = 0 := by
  have h := Λn_functional_equation hsq hn 1
  rw [hε, show (2 : ℂ) - 1 = 1 by norm_num] at h
  have h0 : Λn n hsq hn 1 = 0 := by linear_combination h / 2
  simp [Ln, h0]

lemma εn_of_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 5 ∨ p % 8 = 7) : εn p = -1 := by
  have hodd : Odd p := hp.odd_of_ne_two (by rintro rfl; omega)
  rw [εn, jacobiSym.at_two hodd, ZMod.χ₄_nat_eq_if_mod_four, ZMod.χ₈_nat_eq_if_mod_eight]
  rcases h8 with h | h
  · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]; norm_num
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; norm_num

/-- **For every prime `p ≡ 5, 7 (mod 8)`, BSD (rank part) for `y² = x³ - p² x` is equivalent to
`L'(E_p, 1) ≠ 0` and `rank E_p(ℚ) = 1`.** -/
theorem bsdRank_ECN_iff_of_root_number_neg {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 5 ∨ p % 8 = 7) :
    BSDRank (BsdB.ECN p) ↔
      deriv (Ln p hp.squarefree (hp.odd_of_ne_two (by rintro rfl; omega))) 1 ≠ 0 ∧
        mwRank (BsdB.ECN p) = 1 := by
  set hsq := hp.squarefree
  set hn := hp.odd_of_ne_two (by rintro rfl; omega)
  have hA := (differentiable_Ln hsq hn).analyticAt 1
  have h0 := Ln_one_eq_zero hsq hn (εn_of_mod_eight hp h8)
  have hle : mwRank (BsdB.ECN p) ≤ 1 := by
    rcases h8 with h | h
    · exact BsdB.ECN_rank_le_one_of_prime_five_mod_eight hp h
    · exact BsdB.ECN_rank_le_one_of_prime_seven_mod_eight hp h
  have hdo := hA.analyticOrderAt_deriv_add_one
  simp only [h0, sub_zero] at hdo
  have hd0 : analyticOrderAt (deriv (Ln p hsq hn)) 1 = 0 ↔ deriv (Ln p hsq hn) 1 ≠ 0 :=
    ((differentiable_Ln hsq hn).analyticAt 1).deriv.analyticOrderAt_eq_zero
  rw [bsdRank_ECN_iff_order hsq hn, ← hdo]
  constructor
  · intro h
    have hr : (mwRank (BsdB.ECN p) : ℕ∞) = 1 := by
      have : (1 : ℕ∞) ≤ mwRank (BsdB.ECN p) := by rw [← h]; exact le_add_self
      have h2 : (mwRank (BsdB.ECN p) : ℕ∞) ≤ 1 := by exact_mod_cast hle
      exact le_antisymm h2 this
    refine ⟨hd0.1 ?_, by exact_mod_cast hr⟩
    rw [hr] at h
    exact enat_add_one_eq_one h
  · rintro ⟨hd, hr⟩
    rw [hd0.2 hd, hr]; simp
