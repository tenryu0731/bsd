import BSDTrackA.WNum
import BSDTrackA.WGalois
import BSDTrackA.BSD41Rank2

/-!
# `L(E₄₁, 1) = 0` and the rank part of BSD for `y² = x³ - 41² x` (unconditional)

Track E (E-01).

* `WSum.Ln_one_eq_S`: `L(E₄₁, 1) = S / 164`, `S = Σ_p Ψ(p) E₁*(z_p)` real.
* `WGal.S_eq_zero_of_lt`: `S` is, up to the factor `-164/v`, the value at the identity embedding of
  an algebraic integer `γ` (built from `164`-division points of `y² = x³ - x`) all of whose
  conjugates have absolute value `C · 164 |S| / |v|`, `C = 2²⁰ - 1`.  So `C · 164 |S| < |v|`
  forces `γ = 0`, hence `S = 0`.
* `WNum.abs_Ln_one_re_le`: `|L(E₄₁, 1)| ≤ 2 β₊ · 10⁻¹⁰` (rational certificate).
* `norm_vS_ge_one`: `|v| ≥ 1`, from `|v|⁴ = 15 |G₄|` and `Re G₄ ≥ 63/125`.

No Tunnell / Waldspurger, no Shimura reciprocity: the vanishing is the norm argument plus a
numerical bound.
-/

open Complex PeriodPair

namespace BSDTrackA.Vanish41

open BSDTrackA.ZhaoW BSDTrackA.WUnif BSDTrackA.WInt BSDTrackA.WSum BSDTrackA.WGal BSDTrackA.Family

/-- `Re G₄(ℤ[i]) ≥ 63/125` (the argument of `G_four_re_pos`, with the constant kept). -/
theorem G_four_re_ge : 63 / 125 ≤ (Lg.G 4).re := by
  set S := (∑' n : ℕ, u n) + ∑' n : ℕ, u (-((n : ℤ) + 1))
  have hU : HasSum (fun x : ℤ × ℤ ↦ u x.1 * u x.2) (S * S) :=
    hasSum_u.mul hasSum_u (summable_mul_of_summable_norm
      (by simpa only [Real.norm_eq_abs] using hasSum_u.summable.abs)
      (by simpa only [Real.norm_eq_abs] using hasSum_u.summable.abs))
  have hc : HasSum (fun x : ℤ × ℤ ↦ -(2 / 5) * (u x.1 * u x.2) +
      (if x ∈ box1 then (F4 x).re + 2 / 5 * (u x.1 * u x.2) else 0))
      (-(2 / 5) * (S * S) + 23 / 5) := by
    refine (hU.mul_left _).add ?_
    have h : HasSum (fun x : ℤ × ℤ ↦ if x ∈ box1 then (F4 x).re + 2 / 5 * (u x.1 * u x.2) else 0)
        (∑ x ∈ box1, if x ∈ box1 then (F4 x).re + 2 / 5 * (u x.1 * u x.2) else 0) :=
      hasSum_sum_of_ne_finset_zero (fun x hx ↦ by simp [hx])
    rw [Finset.sum_ite_mem, Finset.inter_self, box1_value] at h
    exact h
  have hle := hasSum_le (fun x ↦ ?_) hc (Complex.hasSum_re hasSum_F4)
  · have h1 := S_le
    have h0 := S_nonneg
    nlinarith
  · by_cases hx : x ∈ box1
    · simp only [hx, ite_true]; linarith
    · simp only [hx, ite_false, add_zero]
      have hk := key_ineq x.1 x.2 (notMem_box1 hx)
      have h1 : -‖F4 x‖ ≤ (F4 x).re := by
        have := Complex.abs_re_le_norm (F4 x); rw [abs_le] at this; exact this.1
      have hn := norm_F4 x
      have hp : 0 < (x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2 := by
        rcases notMem_box1 hx with h | h
        · have : (2 : ℝ) ≤ |(x.1 : ℝ)| := by exact_mod_cast h
          nlinarith [sq_abs (x.1 : ℝ), sq_nonneg (x.2 : ℝ)]
        · have : (2 : ℝ) ≤ |(x.2 : ℝ)| := by exact_mod_cast h
          nlinarith [sq_abs (x.2 : ℝ), sq_nonneg (x.1 : ℝ)]
      have h2 : ‖F4 x‖ ≤ 2 / 5 * (u x.1 * u x.2) := by
        rw [hn, u, u, div_mul_div_comm, one_mul, mul_one_div, div_le_div_iff₀ (by positivity)
          (by positivity)]
        linarith
      linarith

/-- `|v| ≥ 1`. -/
theorem norm_vS_ge_one : 1 ≤ ‖vS‖ := by
  have h4 : vS ^ 4 = 15 * Lg.G 4 := by
    rw [show vS ^ 4 = (vS ^ 2) ^ 2 by ring, vS_sq, cS_sq, PeriodPair.g₂]; ring
  have hn : ‖vS‖ ^ 4 = 15 * ‖Lg.G 4‖ := by
    rw [← norm_pow, h4, norm_mul]; norm_num
  have hre : (Lg.G 4).re ≤ ‖Lg.G 4‖ := Complex.re_le_norm _
  have hG := G_four_re_ge
  by_contra h
  push Not at h
  have : ‖vS‖ ^ 4 < 1 := pow_lt_one₀ (norm_nonneg _) h (by norm_num)
  linarith

lemma norm_Cc : ‖Cc‖ = 1048575 := by
  rw [show Cc = ((1048575 : ℝ) : ℂ) by unfold Cc; push_cast; norm_num, Complex.norm_real]
  norm_num

/-- **`L(E₄₁, 1) = 0`** (unconditional). -/
theorem Ln41_one_eq_zero : Ln 41 BsdB.Rank41.sq41 BsdB.Rank41.odd41 1 = 0 := by
  have hS := Ln_one_eq_S BsdB.Rank41.sq41 BsdB.Rank41.odd41
  have hre := WNum.abs_Ln_one_re_le BsdB.Rank41.sq41 BsdB.Rank41.odd41
  have hSre : S.re = 164 * (Ln 41 BsdB.Rank41.sq41 BsdB.Rank41.odd41 1).re := by
    rw [hS, Complex.div_re]; simp; ring
  have hSn : ‖S‖ = 164 * |(Ln 41 BsdB.Rank41.sq41 BsdB.Rank41.odd41 1).re| := by
    rw [S_eq_re, Complex.norm_real, Real.norm_eq_abs, hSre, abs_mul]
    norm_num
  have hv := norm_vS_ge_one
  have hlt : ‖Cc‖ * 164 * ‖S‖ < ‖vS‖ := by
    rw [norm_Cc, hSn]
    refine lt_of_lt_of_le ?_ hv
    have hb : ((WNum.bh : ℚ) : ℝ) = 169317185143230421 / 6250000000000000000 := by
      unfold WNum.bh; push_cast; rfl
    rw [hb] at hre
    nlinarith [abs_nonneg (Ln 41 BsdB.Rank41.sq41 BsdB.Rank41.odd41 1).re]
  rw [hS, S_eq_zero_of_lt hlt, zero_div]

end BSDTrackA.Vanish41

namespace BSDTrackA

/-- **BSD (rank part) for the rank-2 curve `y² = x³ - 41²x`, unconditionally:
`ord_{s=1} L(E₄₁, s) = 2 = rank E₄₁(ℚ)`.** -/
theorem bsdRank_ECN_41 : BSDRank (BsdB.ECN 41) :=
  bsdRank_ECN41_iff_L_one.2 Vanish41.Ln41_one_eq_zero

end BSDTrackA
