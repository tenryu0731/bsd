import BsdB.LocalImage
import BsdB.RankPrime

/-!
# The 2-Selmer local condition of `E_n : y² = x³ - n²x` at odd `p ∣ n`

For squarefree `n` and an odd prime `p ∣ n`, the roots `0, n, -n` are equidistant in `ℚ_[p]`
at distance `‖p‖ = p⁻¹`, so by `LocalImage.mem_localCond_iff` the local condition is exactly
"the localisation lies in the image of `E_n[2]`".
-/

open WeierstrassCurve BSDTrackA

namespace BsdB.CNLocal

variable {p : ℕ} [hp : Fact p.Prime]

lemma norm_natCast_of_squarefree {n : ℕ} (hn : Squarefree n) (hpn : p ∣ n) :
    ‖(n : ℚ_[p])‖ = (p : ℝ) ^ (-((1 : ℕ) : ℤ)) := by
  have hn0 : n ≠ 0 := by rintro rfl; exact not_squarefree_zero hn
  have hc : (n : ℚ_[p]) ≠ 0 := by exact_mod_cast hn0
  rw [Padic.norm_eq_zpow_neg_valuation hc, Padic.valuation_natCast]
  have h1 : multiplicity p n = 1 := by
    have hle : multiplicity p n ≤ 1 := by
      by_contra hc'
      have : p ^ 2 ∣ n := pow_dvd_of_le_multiplicity (by omega)
      have := hn p (by rw [← sq]; exact this)
      exact hp.out.one_lt.ne' (Nat.isUnit_iff.1 this)
    have hge : 1 ≤ multiplicity p n :=
      multiplicity_pos_of_dvd hpn (Nat.finiteMultiplicity_iff.2 ⟨hp.out.one_lt.ne', Nat.pos_of_ne_zero hn0⟩)
    omega
  rw [h1]

lemma norm_two_padic (hp2 : p ≠ 2) : ‖(2 : ℚ_[p])‖ = 1 := by
  have := PadicSq.norm_two_eq_one (p := p) hp2
  rw [PadicInt.norm_def] at this
  exact_mod_cast this

variable {n : ℕ}

lemma ECN_ne₁₂ (hn : Squarefree n) : (0 : ℚ) ≠ n := by
  have : n ≠ 0 := by rintro rfl; exact not_squarefree_zero hn
  exact_mod_cast this.symm

lemma ECN_ne₁₃ (hn : Squarefree n) : (0 : ℚ) ≠ -n := by
  have : n ≠ 0 := by rintro rfl; exact not_squarefree_zero hn
  have : (n : ℚ) ≠ 0 := by exact_mod_cast this
  intro h; exact this (by linarith)

lemma ECN_ne₂₃ (hn : Squarefree n) : (n : ℚ) ≠ -n := by
  have : n ≠ 0 := by rintro rfl; exact not_squarefree_zero hn
  have : (n : ℚ) ≠ 0 := by exact_mod_cast this
  intro h; exact this (by linarith)

/-- **Local condition of `Sel⁽²⁾(E_n)` at an odd prime `p ∣ n`** (`n` squarefree): it is the image
of `E_n[2]`, i.e. the four classes `(1,1)`, `δ(0,0) = (n², -n) ~ (1, -n)`, `δ(n,0) = (n, 2n²) ~ (n, 2)`,
`δ(-n,0) = (-n, -2n)`. -/
theorem ECN_mem_localCond_iff (hp2 : p ≠ 2) (hn : Squarefree n) (hpn : p ∣ n)
    (d : Additive (SqClass ℚ) × Additive (SqClass ℚ)) :
    d ∈ Selmer.localCond (ECN_isRoots n) (ECN_ne₁₂ hn) (ECN_ne₁₃ hn) (ECN_ne₂₃ hn)
        (Rat.castHom ℚ_[p]) ↔
      Selmer.locMap (Rat.castHom ℚ_[p]) d ∈
        LocalImage.torsImage ((0 : ℚ) : ℚ_[p]) ((n : ℚ) : ℚ_[p]) ((-n : ℚ) : ℚ_[p]) := by
  have hN := norm_natCast_of_squarefree hn hpn
  have h2 := norm_two_padic (p := p) hp2
  refine LocalImage.mem_localCond_iff hp2 _ _ _ _ (k := 1) odd_one ?_ ?_ ?_ d
  · push_cast; rw [zero_sub, norm_neg, hN]; norm_num
  · push_cast; rw [zero_sub, neg_neg, hN]; norm_num
  · push_cast; rw [show (n : ℚ_[p]) - -n = 2 * n by ring, norm_mul, h2, one_mul, hN]; norm_num

end BsdB.CNLocal
