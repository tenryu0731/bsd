import BsdB.LocalImage
import BsdB.GoodPrime

/-!
# Local descent images at an odd prime when two roots are closer than the third

Let `p` be odd and `W/ℚ_[p]` have roots `e₁, e₂, e₃` with `‖e₁ - e₂‖ < ‖e₁ - e₃‖`
(so also `‖e₂ - e₃‖ = ‖e₁ - e₃‖`). This is the configuration at primes of multiplicative
reduction (and more generally whenever exactly one pair of roots is `p`-adically closest).

* `cluster_cases`: for an affine point `(x, y)` with `x ≠ eᵢ`, the pair
  `(d₁, d₂) = ([x - e₁], [x - e₂])` is the descent image of a 2-torsion point, or one of two
  exceptional shapes (`d₁ = d₂`, or `d₁ d₂ = [e₁ - e₃]`), each of which forces `v(e₁ - e₃)` to be
  even.
* `range_descentHom_eq_torsImage_cluster`: if `v(e₁ - e₃)` is **odd**, the local image is exactly
  the image of `W[2]`.

The proof is a case analysis on `‖x - e₁‖` against the two distances, using Hensel
(`PadicSq.sqClass_eq_of_norm_sub_lt`).
-/

open WeierstrassCurve WeierstrassCurve.Affine BSDTrackA

namespace BsdB.LocalImageCluster

open LocalImage

variable {p : ℕ} [hp : Fact p.Prime]

/-- If `‖Y‖² = ‖z‖ · ‖w‖²` with `Y, z, w ≠ 0`, then `v(z)` is even. -/
lemma even_val_of_norm_sq {Y z w : ℚ_[p]} (hY : Y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0)
    (h : ‖Y‖ ^ 2 = ‖z‖ * ‖w‖ ^ 2) : Even z.valuation := by
  rw [Padic.norm_eq_zpow_neg_valuation hY, Padic.norm_eq_zpow_neg_valuation hz,
    Padic.norm_eq_zpow_neg_valuation hw, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
    ← zpow_mul, ← zpow_add₀ (by exact_mod_cast hp.out.ne_zero)] at h
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have := zpow_right_injective₀ (by linarith : (0 : ℝ) < p) (ne_of_gt hp1) h
  push_cast at this
  exact ⟨Y.valuation - w.valuation, by omega⟩

lemma even_val_of_sqClass_eq_one {z : ℚ_[p]} (hz : z ≠ 0) (h : sqClass z = 1) :
    Even z.valuation := by
  obtain ⟨r, hr⟩ := (sqClass_eq_one_iff hz).1 h
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact hz hr.symm
  exact even_val_of_norm_sq (w := 1) hr0 hz one_ne_zero (by rw [← hr, norm_pow]; simp)

lemma norm_add_of_lt {a b : ℚ_[p]} (h : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ := by
  rw [Padic.add_eq_max_of_ne (ne_of_gt h), max_eq_left h.le]

/-! ### Classes of even valuation: `{1, ν}` -/

/-- An element of even valuation has the square class of a unit. -/
lemma exists_unit_of_even {a : ℚ_[p]} (ha : a ≠ 0) (hva : Even a.valuation) :
    ∃ U : ℤ_[p], ‖U‖ = 1 ∧ sqClass a = sqClass (U : ℚ_[p]) := by
  obtain ⟨j, hj⟩ := hva
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  set c : ℚ_[p] := (p : ℚ_[p]) ^ j with hc
  have hc0 : c ≠ 0 := zpow_ne_zero _ hp0
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hnu : ‖a / c ^ 2‖ = 1 := by
    rw [norm_div, norm_pow, hc, Padic.norm_p_zpow, Padic.norm_eq_zpow_neg_valuation ha, hj,
      ← zpow_natCast, ← zpow_mul, div_eq_one_iff_eq (zpow_ne_zero _ hpr.ne')]
    congr 1; push_cast; ring
  refine ⟨⟨a / c ^ 2, (PadicInt.mem_subring_iff p).2 hnu.le⟩, hnu, ?_⟩
  show sqClass a = sqClass (a / c ^ 2)
  rw [div_eq_mul_inv, ← inv_pow, sqClass_mul_sq ha (inv_ne_zero hc0)]

/-- **There are only two square classes of even valuation** (`p` odd): two non-trivial ones agree. -/
lemma evenClass_eq (hp2 : p ≠ 2) {a b : ℚ_[p]} (ha : a ≠ 0) (hb : b ≠ 0)
    (hva : Even a.valuation) (hvb : Even b.valuation) (ha1 : sqClass a ≠ 1) (hb1 : sqClass b ≠ 1) :
    sqClass a = sqClass b := by
  obtain ⟨U, hU, hUa⟩ := exists_unit_of_even ha hva
  obtain ⟨V, hV, hVb⟩ := exists_unit_of_even hb hvb
  rw [hUa, hVb, GoodPrime.sqClass_eq_iff_toZMod hp2 hU hV]
  have h1 : ‖(1 : ℤ_[p])‖ = 1 := norm_one
  have hU1 : sqClass (PadicInt.toZMod U) ≠ 1 := by
    intro h; apply ha1
    rw [hUa, show (1 : SqClass ℚ_[p]) = sqClass ((1 : ℤ_[p]) : ℚ_[p]) by
      rw [PadicInt.coe_one, GoodPrime.sqClass_one'], GoodPrime.sqClass_eq_iff_toZMod hp2 hU h1,
      map_one, GoodPrime.sqClass_one', h]
  have hV1 : sqClass (PadicInt.toZMod V) ≠ 1 := by
    intro h; apply hb1
    rw [hVb, show (1 : SqClass ℚ_[p]) = sqClass ((1 : ℤ_[p]) : ℚ_[p]) by
      rw [PadicInt.coe_one, GoodPrime.sqClass_one'], GoodPrime.sqClass_eq_iff_toZMod hp2 hV h1,
      map_one, GoodPrime.sqClass_one', h]
  have hU0 := (GoodPrime.norm_eq_one_iff_toZMod_ne_zero U).1 hU
  have hg : ¬ IsSquare (PadicInt.toZMod U) := by
    rintro ⟨r, hr⟩; apply hU1
    rw [sqClass_eq_one_iff hU0]; exact ⟨r, by rw [hr]; ring⟩
  rcases GoodPrime.sqClass_zmod_cases hp2 hg (sqClass (PadicInt.toZMod V)) with h | h
  · exact absurd h hV1
  · exact h.symm

/-- Square classes of even valuation are `1` or a fixed non-trivial one. -/
lemma evenClass_cases (hp2 : p ≠ 2) {a b : ℚ_[p]} (ha : a ≠ 0) (hb : b ≠ 0)
    (hva : Even a.valuation) (hvb : Even b.valuation) (hb1 : sqClass b ≠ 1) :
    sqClass a = 1 ∨ sqClass a = sqClass b := by
  by_cases ha1 : sqClass a = 1
  · exact Or.inl ha1
  · exact Or.inr (evenClass_eq hp2 ha hb hva hvb ha1 hb1)

variable {e₁ e₂ e₃ : ℚ_[p]}

/-- **Cluster case analysis** at an odd prime, for `‖e₁ - e₂‖ < ‖e₁ - e₃‖`. -/
theorem cluster_cases (hp2 : p ≠ 2) (h₁₂ : e₁ ≠ e₂) (hρ : ‖e₁ - e₂‖ < ‖e₁ - e₃‖) {x Y : ℚ_[p]}
    (hx₁ : x ≠ e₁) (hx₂ : x ≠ e₂) (hx₃ : x ≠ e₃)
    (hY : (x - e₁) * (x - e₂) * (x - e₃) = Y ^ 2) :
    (Additive.ofMul (sqClass (x - e₁)), Additive.ofMul (sqClass (x - e₂))) ∈ torsImage e₁ e₂ e₃ ∨
    (sqClass (x - e₁) = sqClass (x - e₂) ∧ ‖x - e₁‖ = ‖e₁ - e₃‖ ∧ Even (e₁ - e₃).valuation) ∨
    (sqClass (x - e₁) * sqClass (x - e₂) = sqClass (e₁ - e₃) ∧ ‖x - e₁‖ = ‖e₁ - e₂‖ ∧
      Even (e₁ - e₃).valuation) ∨
    (sqClass (x - e₁) = sqClass (x - e₂) ∧ sqClass (e₁ - e₃) = 1) := by
  set R := ‖e₁ - e₃‖ with hR
  set ρ := ‖e₁ - e₂‖ with hρdef
  have hρ0 : 0 < ρ := norm_pos_iff.2 (sub_ne_zero.2 h₁₂)
  have h₁₃ : e₁ ≠ e₃ := by
    intro h; rw [hR, h, sub_self, norm_zero] at hρ; linarith
  have d₂₃ : ‖e₂ - e₃‖ = R := by
    rw [show e₂ - e₃ = (e₁ - e₃) + -(e₁ - e₂) by ring, norm_add_of_lt (by rw [norm_neg]; exact hρ)]
  have d₂₁ : ‖e₂ - e₁‖ = ρ := by rw [norm_sub_rev]
  have d₃₁ : ‖e₃ - e₁‖ = R := by rw [norm_sub_rev]
  have d₃₂ : ‖e₃ - e₂‖ = R := by rw [norm_sub_rev]; exact d₂₃
  have ha : x - e₁ ≠ 0 := sub_ne_zero.2 hx₁
  have hb : x - e₂ ≠ 0 := sub_ne_zero.2 hx₂
  have hc : x - e₃ ≠ 0 := sub_ne_zero.2 hx₃
  have hz : e₁ - e₃ ≠ 0 := sub_ne_zero.2 h₁₃
  have hY0 : Y ≠ 0 := by
    intro h0; rw [h0] at hY; simp at hY
    rcases hY with (h | h) | h
    · exact ha h
    · exact hb h
    · exact hc h
  have hYn : ‖Y‖ ^ 2 = ‖x - e₁‖ * ‖x - e₂‖ * ‖x - e₃‖ := by
    rw [← norm_pow, ← hY, norm_mul, norm_mul]
  have pa : sqClass (x - e₁) = sqClass (x - e₂) * sqClass (x - e₃) := by
    rw [← sqClass_mul hb hc]
    exact sqClass_eq_of_mul_eq_sq ha (mul_ne_zero hb hc) (by rw [← hY]; ring)
  have pb : sqClass (x - e₂) = sqClass (x - e₁) * sqClass (x - e₃) := by
    rw [← sqClass_mul ha hc]
    exact sqClass_eq_of_mul_eq_sq hb (mul_ne_zero ha hc) (by rw [← hY]; ring)
  rcases lt_trichotomy ‖x - e₁‖ R with hlt | heq1 | hgt
  · -- `x` is in the disc of radius `R` around the cluster `{e₁, e₂}`
    have hc' : sqClass (x - e₃) = sqClass (e₁ - e₃) := sqClass_sub_eq hp2 hlt
    have hprod : sqClass (x - e₁) * sqClass (x - e₂) = sqClass (e₁ - e₃) := by
      rw [pa, hc', mul_comm (sqClass (x - e₂)), mul_assoc, SqClass.mul_self, mul_one]
    rcases lt_trichotomy ‖x - e₁‖ ρ with hlt' | heq' | hgt'
    · -- close to `e₁`
      left
      have hb' : sqClass (x - e₂) = sqClass (e₁ - e₂) := sqClass_sub_eq hp2 hlt'
      rw [pa, hb', hc', ← sqClass_mul (sub_ne_zero.2 h₁₂) hz]
      exact mem_torsImage₁
    · have hb_le : ‖x - e₂‖ ≤ ρ := by
        rw [show x - e₂ = (x - e₁) + (e₁ - e₂) by ring]
        exact le_trans (Padic.nonarchimedean _ _) (max_le heq'.le le_rfl)
      rcases hb_le.lt_or_eq with hblt | hbeq
      · -- close to `e₂`
        left
        have ha' : sqClass (x - e₁) = sqClass (e₂ - e₁) :=
          sqClass_sub_eq hp2 (by rw [d₂₁]; exact hblt)
        have hc'' : sqClass (x - e₃) = sqClass (e₂ - e₃) :=
          sqClass_sub_eq hp2 (by rw [d₂₃]; exact hblt.trans hρ)
        rw [pb, ha', hc'', ← sqClass_mul (sub_ne_zero.2 (Ne.symm h₁₂)) (sub_ne_zero.2 ?_)]
        · exact mem_torsImage₂
        · intro h; rw [h, sub_self, norm_zero] at d₂₃; linarith
      · -- `‖x - e₁‖ = ‖x - e₂‖ = ρ`
        right; right; left
        refine ⟨hprod, heq', even_val_of_norm_sq hY0 hz ha ?_⟩
        have hc_eq : ‖x - e₃‖ = R := by
          rw [show x - e₃ = (e₁ - e₃) + (x - e₁) by ring, norm_add_of_lt hlt]
        rw [hYn, heq', hbeq, hc_eq]; ring
    · -- between the two radii: forces `[e₁ - e₃] = 1`
      right; right; right
      have hb' : sqClass (x - e₂) = sqClass (x - e₁) := sqClass_sub_eq_far hp2 hgt'
      refine ⟨hb'.symm, ?_⟩
      rw [← hprod, hb', SqClass.mul_self]
  · -- `‖x - e₁‖ = R`
    have hb' : sqClass (x - e₂) = sqClass (x - e₁) :=
      sqClass_sub_eq_far hp2 (by rw [heq1]; exact hρ)
    have hc_le : ‖x - e₃‖ ≤ R := by
      rw [show x - e₃ = (x - e₁) + (e₁ - e₃) by ring]
      exact le_trans (Padic.nonarchimedean _ _) (max_le heq1.le le_rfl)
    rcases hc_le.lt_or_eq with hclt | hceq
    · -- close to `e₃`
      left
      have ha' : sqClass (x - e₁) = sqClass (e₃ - e₁) := sqClass_sub_eq hp2 (by rw [d₃₁]; exact hclt)
      have hb'' : sqClass (x - e₂) = sqClass (e₃ - e₂) :=
        sqClass_sub_eq hp2 (by rw [d₃₂]; exact hclt)
      rw [ha', hb'']
      exact mem_torsImage₃
    · right; left
      refine ⟨hb'.symm, heq1, even_val_of_norm_sq hY0 hz ha ?_⟩
      have hb_eq : ‖x - e₂‖ = R := by
        rw [show x - e₂ = (x - e₁) + (e₁ - e₂) by ring, norm_add_of_lt (by rw [heq1]; exact hρ),
          heq1]
      rw [hYn, heq1, hb_eq, hceq]; ring
  · -- far from all roots
    left
    have hb' : sqClass (x - e₂) = sqClass (x - e₁) :=
      sqClass_sub_eq_far hp2 (hρ.trans hgt)
    have hc' : sqClass (x - e₃) = sqClass (x - e₁) := sqClass_sub_eq_far hp2 hgt
    have h1 : sqClass (x - e₁) = 1 := by
      have := pa
      rw [hb', hc', SqClass.mul_self] at this
      exact this
    rw [hb', h1]
    exact mem_torsImage₀

variable {W : WeierstrassCurve ℚ_[p]}

/-- Every local point maps to the image of `W[2]` or to `([x - e₁], [x - e₂])` for an affine point
with `x ≠ eᵢ`. -/
lemma descentHom_cases (h : IsRoots W e₁ e₂ e₃) (h₁₂ : e₁ ≠ e₂)
    (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) (P : W.toAffine.Point) :
    descentHom W e₁ e₂ e₃ h two_ne_zero h₁₂ h₁₃ h₂₃ P ∈ torsImage e₁ e₂ e₃ ∨
    ∃ x Y : ℚ_[p], x ≠ e₁ ∧ x ≠ e₂ ∧ x ≠ e₃ ∧ (x - e₁) * (x - e₂) * (x - e₃) = Y ^ 2 ∧
      descentHom W e₁ e₂ e₃ h two_ne_zero h₁₂ h₁₃ h₂₃ P =
        (Additive.ofMul (sqClass (x - e₁)), Additive.ofMul (sqClass (x - e₂))) := by
  have hd : descentHom W e₁ e₂ e₃ h two_ne_zero h₁₂ h₁₃ h₂₃ P =
      (Additive.ofMul (deltaPt W e₁ e₂ e₃ P), Additive.ofMul (deltaPt W e₂ e₁ e₃ P)) := rfl
  rw [hd]
  rcases P with _ | ⟨x, y, hxy⟩
  · exact Or.inl mem_torsImage₀
  simp only [deltaPt_some]
  by_cases hx₁ : x = e₁
  · subst hx₁
    rw [delta_self, delta_of_ne h₁₂]
    exact Or.inl mem_torsImage₁
  by_cases hx₂ : x = e₂
  · subst hx₂
    rw [delta_of_ne (Ne.symm h₁₂), delta_self]
    exact Or.inl mem_torsImage₂
  by_cases hx₃ : x = e₃
  · subst hx₃
    rw [delta_of_ne (Ne.symm h₁₃), delta_of_ne (Ne.symm h₂₃)]
    exact Or.inl mem_torsImage₃
  rw [delta_of_ne hx₁, delta_of_ne hx₂]
  have heq := (h.equation_iff two_ne_zero x y).1 hxy.1
  refine Or.inr ⟨x, (2 * y + W.a₁ * x + W.a₃) / 2, hx₁, hx₂, hx₃, ?_, rfl⟩
  rw [div_pow]; field_simp; linear_combination -heq

/-- **Exact local image** in the cluster configuration when `v(e₁ - e₃)` is odd. -/
theorem range_descentHom_eq_torsImage_cluster (hp2 : p ≠ 2) (h : IsRoots W e₁ e₂ e₃)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) (hρ : ‖e₁ - e₂‖ < ‖e₁ - e₃‖)
    (hodd : ¬ Even (e₁ - e₃).valuation) :
    Set.range (descentHom W e₁ e₂ e₃ h two_ne_zero h₁₂ h₁₃ h₂₃) = torsImage e₁ e₂ e₃ := by
  refine le_antisymm ?_ (torsImage_subset_range h h₁₂ h₁₃ h₂₃)
  rintro _ ⟨P, rfl⟩
  rcases descentHom_cases h h₁₂ h₁₃ h₂₃ P with h1 | ⟨x, Y, hx₁, hx₂, hx₃, hY, hP⟩
  · exact h1
  rw [hP]
  rcases cluster_cases hp2 h₁₂ hρ hx₁ hx₂ hx₃ hY with h1 | h1 | h1 | h1
  · exact h1
  · exact absurd h1.2.2 hodd
  · exact absurd h1.2.2 hodd
  · exact absurd (even_val_of_sqClass_eq_one (sub_ne_zero.2 h₁₃) h1.2) hodd

lemma sqClass_two_three (hp2 : p ≠ 2) (hρ : ‖e₁ - e₂‖ < ‖e₁ - e₃‖) :
    sqClass (e₂ - e₃) = sqClass (e₁ - e₃) :=
  PadicSq.sqClass_eq_of_norm_sub_lt hp2 (by
    rw [show e₂ - e₃ - (e₁ - e₃) = -(e₁ - e₂) by ring, norm_neg]; exact hρ)

lemma sqClass_three_two (hp2 : p ≠ 2) (hρ : ‖e₁ - e₂‖ < ‖e₁ - e₃‖) :
    sqClass (e₃ - e₂) = sqClass (e₃ - e₁) := by
  refine PadicSq.sqClass_eq_of_norm_sub_lt hp2 ?_
  rw [show e₃ - e₂ - (e₃ - e₁) = e₁ - e₂ by ring, norm_sub_rev e₃ e₁]; exact hρ

/-- **Cluster, `[e₁ - e₃] = 1`**: the local image lies on the diagonal `{(d, d)}`. -/
theorem descentHom_diag_cluster (hp2 : p ≠ 2) (h : IsRoots W e₁ e₂ e₃)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) (hρ : ‖e₁ - e₂‖ < ‖e₁ - e₃‖)
    (hε : sqClass (e₁ - e₃) = 1) (P : W.toAffine.Point) :
    Additive.toMul (descentHom W e₁ e₂ e₃ h two_ne_zero h₁₂ h₁₃ h₂₃ P).1 =
      Additive.toMul (descentHom W e₁ e₂ e₃ h two_ne_zero h₁₂ h₁₃ h₂₃ P).2 := by
  have h12 := sub_ne_zero.2 h₁₂
  have h13 := sub_ne_zero.2 h₁₃
  have h23 := sub_ne_zero.2 h₂₃
  have tors : ∀ d ∈ torsImage e₁ e₂ e₃, Additive.toMul d.1 = Additive.toMul d.2 := by
    rintro d (rfl | rfl | rfl | rfl)
    · rfl
    · show sqClass ((e₁ - e₂) * (e₁ - e₃)) = sqClass (e₁ - e₂)
      rw [sqClass_mul h12 h13, hε, mul_one]
    · show sqClass (e₂ - e₁) = sqClass ((e₂ - e₁) * (e₂ - e₃))
      rw [sqClass_mul (sub_ne_zero.2 (Ne.symm h₁₂)) h23, sqClass_two_three hp2 hρ, hε, mul_one]
    · show sqClass (e₃ - e₁) = sqClass (e₃ - e₂)
      rw [sqClass_three_two hp2 hρ]
  rcases descentHom_cases h h₁₂ h₁₃ h₂₃ P with h1 | ⟨x, Y, hx₁, hx₂, hx₃, hY, hP⟩
  · exact tors _ h1
  rw [hP]
  show sqClass (x - e₁) = sqClass (x - e₂)
  rcases cluster_cases hp2 h₁₂ hρ hx₁ hx₂ hx₃ hY with h1 | h1 | h1 | h1
  · exact tors _ h1
  · exact h1.1
  · rw [GoodPrime.sqClass_eq_iff_eq_mul', h1.1, hε]
  · exact h1.1

/-- The four classes `{(1,1), (ε,ε), (t, tε), (tε, t)}`, `t = [e₁ - e₂]`, `ε = [e₁ - e₃]`. -/
noncomputable def clusterImage (e₁ e₂ e₃ : ℚ_[p]) :
    Set (Additive (SqClass ℚ_[p]) × Additive (SqClass ℚ_[p])) :=
  {(Additive.ofMul 1, Additive.ofMul 1),
   (Additive.ofMul (sqClass (e₁ - e₃)), Additive.ofMul (sqClass (e₁ - e₃))),
   (Additive.ofMul (sqClass (e₁ - e₂)), Additive.ofMul (sqClass (e₁ - e₂) * sqClass (e₁ - e₃))),
   (Additive.ofMul (sqClass (e₁ - e₂) * sqClass (e₁ - e₃)), Additive.ofMul (sqClass (e₁ - e₂)))}

/-- **Cluster, `v(e₁ - e₃)` even and `[e₁ - e₃] ≠ 1`**: the local image lies in the explicit
four-element group `clusterImage`. -/
theorem descentHom_mem_clusterImage (hp2 : p ≠ 2) (h : IsRoots W e₁ e₂ e₃)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) (hρ : ‖e₁ - e₂‖ < ‖e₁ - e₃‖)
    (hev : Even (e₁ - e₃).valuation) (hε : sqClass (e₁ - e₃) ≠ 1) (P : W.toAffine.Point) :
    descentHom W e₁ e₂ e₃ h two_ne_zero h₁₂ h₁₃ h₂₃ P ∈ clusterImage e₁ e₂ e₃ := by
  have h12 := sub_ne_zero.2 h₁₂
  have h13 := sub_ne_zero.2 h₁₃
  have h23 := sub_ne_zero.2 h₂₃
  set t := sqClass (e₁ - e₂) with ht
  set ε := sqClass (e₁ - e₃) with hεdef
  have hm1 : (-1 : ℚ_[p]) ≠ 0 := by norm_num
  have hvm : Even (-1 : ℚ_[p]).valuation := by
    rw [show (-1 : ℚ_[p]) = -(1 : ℚ_[p]) by ring, Selmer.val_neg, Padic.valuation_one]
    exact ⟨0, rfl⟩
  -- `[-1] ∈ {1, ε}`
  have hm := evenClass_cases hp2 hm1 h13 hvm hev hε
  have neg_cls : ∀ z : ℚ_[p], z ≠ 0 → sqClass (-z) = sqClass (-1 : ℚ_[p]) * sqClass z := by
    intro z hz; rw [← sqClass_mul hm1 hz]; ring_nf
  -- membership helpers
  have m0 : (Additive.ofMul (1 : SqClass ℚ_[p]), Additive.ofMul (1 : SqClass ℚ_[p])) ∈
      clusterImage e₁ e₂ e₃ := Or.inl rfl
  have m1 : (Additive.ofMul ε, Additive.ofMul ε) ∈ clusterImage e₁ e₂ e₃ := Or.inr (Or.inl rfl)
  have m2 : (Additive.ofMul t, Additive.ofMul (t * ε)) ∈ clusterImage e₁ e₂ e₃ :=
    Or.inr (Or.inr (Or.inl rfl))
  have m3 : (Additive.ofMul (t * ε), Additive.ofMul t) ∈ clusterImage e₁ e₂ e₃ :=
    Or.inr (Or.inr (Or.inr rfl))
  have hεε : ε * ε = 1 := SqClass.mul_self ε
  have tors : ∀ d ∈ torsImage e₁ e₂ e₃, d ∈ clusterImage e₁ e₂ e₃ := by
    rintro d (rfl | rfl | rfl | rfl)
    · exact m0
    · rw [sqClass_mul h12 h13]; exact m3
    · rw [sqClass_mul (sub_ne_zero.2 (Ne.symm h₁₂)) h23, sqClass_two_three hp2 hρ,
        show e₂ - e₁ = -(e₁ - e₂) by ring, neg_cls _ h12]
      rcases hm with hm | hm
      · rw [hm, one_mul]; exact m2
      · rw [hm, mul_comm ε t, mul_assoc, hεε, mul_one]; exact m3
    · rw [sqClass_three_two hp2 hρ, show e₃ - e₁ = -(e₁ - e₃) by ring, neg_cls _ h13]
      rcases hm with hm | hm
      · rw [hm, one_mul]; exact m1
      · rw [hm, hεε]; exact m0
  rcases descentHom_cases h h₁₂ h₁₃ h₂₃ P with h1 | ⟨x, Y, hx₁, hx₂, hx₃, hY, hP⟩
  · exact tors _ h1
  rw [hP]
  have ha : x - e₁ ≠ 0 := sub_ne_zero.2 hx₁
  have hval : ∀ {a b : ℚ_[p]}, a ≠ 0 → b ≠ 0 → ‖a‖ = ‖b‖ → a.valuation = b.valuation := by
    intro a b ha hb hab
    rw [Padic.norm_eq_zpow_neg_valuation ha, Padic.norm_eq_zpow_neg_valuation hb] at hab
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    have := zpow_right_injective₀ (by linarith : (0 : ℝ) < p) (ne_of_gt hp1) hab
    simpa using this
  rcases cluster_cases hp2 h₁₂ hρ hx₁ hx₂ hx₃ hY with h1 | ⟨hd, hn, -⟩ | ⟨hd, hn, -⟩ | ⟨-, h1⟩
  · exact tors _ h1
  · -- `d₁ = d₂` of even valuation
    rw [← hd]
    have hv : Even (x - e₁).valuation := by rw [hval ha h13 hn]; exact hev
    rcases evenClass_cases hp2 ha h13 hv hev hε with h2 | h2
    · rw [h2]; exact m0
    · rw [h2]; exact m1
  · -- `d₁ d₂ = ε` with `v(x - e₁) = v(e₁ - e₂)`
    rw [← hεdef] at hd
    have hd2 : sqClass (x - e₂) = sqClass (x - e₁) * ε := by
      rw [← hd, ← mul_assoc, SqClass.mul_self, one_mul]
    rw [hd2]
    have hv : Even ((x - e₁) * (e₁ - e₂)).valuation := by
      rw [Padic.valuation_mul ha h12, hval ha h12 hn]; exact ⟨_, rfl⟩
    rcases evenClass_cases hp2 (mul_ne_zero ha h12) h13 hv hev hε with h2 | h2
    · have : sqClass (x - e₁) = t := by
        rw [GoodPrime.sqClass_eq_iff_eq_mul', ht, ← sqClass_mul ha h12, h2]
      rw [this]; exact m2
    · have : sqClass (x - e₁) = t * ε := by
        rw [sqClass_mul ha h12, ← hεdef] at h2
        rw [← h2, mul_comm (sqClass (x - e₁)) t, ← mul_assoc, SqClass.mul_self, one_mul]
      rw [this, mul_assoc, hεε, mul_one]; exact m3
  · exact absurd h1 hε

/-! ### Equidistant roots at even distance -/

/-- Equidistant case analysis (any parity of the distance). -/
theorem equidistant_cases (hp2 : p ≠ 2) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    (d₁₃ : ‖e₁ - e₃‖ = ‖e₁ - e₂‖) (d₂₃ : ‖e₂ - e₃‖ = ‖e₁ - e₂‖) {x Y : ℚ_[p]}
    (hx₁ : x ≠ e₁) (hx₂ : x ≠ e₂) (hx₃ : x ≠ e₃)
    (hY : (x - e₁) * (x - e₂) * (x - e₃) = Y ^ 2) :
    (Additive.ofMul (sqClass (x - e₁)), Additive.ofMul (sqClass (x - e₂))) ∈ torsImage e₁ e₂ e₃ ∨
    (‖x - e₁‖ = ‖e₁ - e₂‖ ∧ ‖x - e₂‖ = ‖e₁ - e₂‖) := by
  set ρ := ‖e₁ - e₂‖ with hρ
  have ha : x - e₁ ≠ 0 := sub_ne_zero.2 hx₁
  have hb : x - e₂ ≠ 0 := sub_ne_zero.2 hx₂
  have hc : x - e₃ ≠ 0 := sub_ne_zero.2 hx₃
  have pa : sqClass (x - e₁) = sqClass ((x - e₂) * (x - e₃)) :=
    sqClass_eq_of_mul_eq_sq ha (mul_ne_zero hb hc) (by rw [← hY]; ring)
  have pb : sqClass (x - e₂) = sqClass ((x - e₁) * (x - e₃)) :=
    sqClass_eq_of_mul_eq_sq hb (mul_ne_zero ha hc) (by rw [← hY]; ring)
  have d₂₁ : ‖e₂ - e₁‖ = ρ := by rw [norm_sub_rev]
  have d₃₁ : ‖e₃ - e₁‖ = ρ := by rw [norm_sub_rev]; exact d₁₃
  have d₃₂ : ‖e₃ - e₂‖ = ρ := by rw [norm_sub_rev]; exact d₂₃
  rcases lt_trichotomy ‖x - e₁‖ ρ with hlt | heq1 | hgt
  · left
    have hb' : sqClass (x - e₂) = sqClass (e₁ - e₂) := sqClass_sub_eq hp2 hlt
    have hc' : sqClass (x - e₃) = sqClass (e₁ - e₃) := sqClass_sub_eq hp2 (by rw [d₁₃]; exact hlt)
    rw [pa, sqClass_mul hb hc, hb', hc', ← sqClass_mul (sub_ne_zero.2 h₁₂) (sub_ne_zero.2 h₁₃)]
    exact mem_torsImage₁
  · have hb_le : ‖x - e₂‖ ≤ ρ := by
      rw [show x - e₂ = (x - e₁) + (e₁ - e₂) by ring]
      exact le_trans (Padic.nonarchimedean _ _) (max_le heq1.le le_rfl)
    rcases hb_le.lt_or_eq with hblt | hbeq
    · left
      have hc_le : ‖x - e₂‖ < ‖e₂ - e₃‖ := by rw [d₂₃]; exact hblt
      have ha' : sqClass (x - e₁) = sqClass (e₂ - e₁) := sqClass_sub_eq hp2 (by rw [d₂₁]; exact hblt)
      have hc' : sqClass (x - e₃) = sqClass (e₂ - e₃) := sqClass_sub_eq hp2 hc_le
      rw [pb, sqClass_mul ha hc, ha', hc', ← sqClass_mul (sub_ne_zero.2 (Ne.symm h₁₂))
        (sub_ne_zero.2 h₂₃)]
      exact mem_torsImage₂
    · exact Or.inr ⟨heq1, hbeq⟩
  · left
    have hb' : sqClass (x - e₂) = sqClass (x - e₁) := sqClass_sub_eq_far hp2 hgt
    have hc' : sqClass (x - e₃) = sqClass (x - e₁) := sqClass_sub_eq_far hp2 (by rw [d₁₃]; exact hgt)
    have h1 : sqClass (x - e₁) = 1 := by
      have := pa
      rw [sqClass_mul hb hc, hb', hc', SqClass.mul_self] at this
      exact this
    rw [hb', h1]
    exact mem_torsImage₀

/-- A pair of square classes represented by elements of even valuation. -/
def EvenPair (d : Additive (SqClass ℚ_[p]) × Additive (SqClass ℚ_[p])) : Prop :=
  ∃ a b : ℚ_[p], a ≠ 0 ∧ b ≠ 0 ∧ Even a.valuation ∧ Even b.valuation ∧
    d = (Additive.ofMul (sqClass a), Additive.ofMul (sqClass b))

lemma val_eq_of_norm_eq {a b : ℚ_[p]} (ha : a ≠ 0) (hb : b ≠ 0) (hab : ‖a‖ = ‖b‖) :
    a.valuation = b.valuation := by
  rw [Padic.norm_eq_zpow_neg_valuation ha, Padic.norm_eq_zpow_neg_valuation hb] at hab
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have := zpow_right_injective₀ (by linarith : (0 : ℝ) < p) (ne_of_gt hp1) hab
  simpa using this

/-- **Equidistant roots at even distance** (this includes good reduction): the local image consists
of pairs of classes of even valuation, i.e. of unit classes up to squares. -/
theorem descentHom_evenPair (hp2 : p ≠ 2) (h : IsRoots W e₁ e₂ e₃) (h₁₂ : e₁ ≠ e₂)
    (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    (d₁₃ : ‖e₁ - e₃‖ = ‖e₁ - e₂‖) (d₂₃ : ‖e₂ - e₃‖ = ‖e₁ - e₂‖)
    (hev : Even (e₁ - e₂).valuation) (P : W.toAffine.Point) :
    EvenPair (descentHom W e₁ e₂ e₃ h two_ne_zero h₁₂ h₁₃ h₂₃ P) := by
  have h12 := sub_ne_zero.2 h₁₂
  have h13 := sub_ne_zero.2 h₁₃
  have h23 := sub_ne_zero.2 h₂₃
  have h21 := sub_ne_zero.2 (Ne.symm h₁₂)
  have h31 := sub_ne_zero.2 (Ne.symm h₁₃)
  have h32 := sub_ne_zero.2 (Ne.symm h₂₃)
  have ev : ∀ z : ℚ_[p], z ≠ 0 → ‖z‖ = ‖e₁ - e₂‖ → Even z.valuation := fun z hz hn => by
    rw [val_eq_of_norm_eq hz h12 hn]; exact hev
  have e13 := ev _ h13 d₁₃
  have e23 := ev _ h23 d₂₃
  have e21 := ev _ h21 (by rw [norm_sub_rev])
  have e31 := ev _ h31 (by rw [norm_sub_rev]; exact d₁₃)
  have e32 := ev _ h32 (by rw [norm_sub_rev]; exact d₂₃)
  have emul : ∀ a b : ℚ_[p], a ≠ 0 → b ≠ 0 → Even a.valuation → Even b.valuation →
      Even (a * b).valuation := fun a b ha hb hva hvb => by
    rw [Padic.valuation_mul ha hb]; exact hva.add hvb
  have tors : ∀ d ∈ torsImage e₁ e₂ e₃, EvenPair d := by
    rintro d (rfl | rfl | rfl | rfl)
    · refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_, ?_, ?_⟩
      · rw [Padic.valuation_one]; exact ⟨0, rfl⟩
      · rw [Padic.valuation_one]; exact ⟨0, rfl⟩
      · rw [GoodPrime.sqClass_one']
    · exact ⟨_, _, mul_ne_zero h12 h13, h12, emul _ _ h12 h13 hev e13, hev, rfl⟩
    · exact ⟨_, _, h21, mul_ne_zero h21 h23, e21, emul _ _ h21 h23 e21 e23, rfl⟩
    · exact ⟨_, _, h31, h32, e31, e32, rfl⟩
  rcases descentHom_cases h h₁₂ h₁₃ h₂₃ P with h1 | ⟨x, Y, hx₁, hx₂, hx₃, hY, hP⟩
  · exact tors _ h1
  rw [hP]
  rcases equidistant_cases hp2 h₁₂ h₁₃ h₂₃ d₁₃ d₂₃ hx₁ hx₂ hx₃ hY with h1 | ⟨n1, n2⟩
  · exact tors _ h1
  · exact ⟨_, _, sub_ne_zero.2 hx₁, sub_ne_zero.2 hx₂, ev _ (sub_ne_zero.2 hx₁) n1,
      ev _ (sub_ne_zero.2 hx₂) n2, rfl⟩

end BsdB.LocalImageCluster
