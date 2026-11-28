import BsdB.LocalImageCluster
import BsdB.PadicSq2

/-!
# Local descent images at any prime from a finite cover

For any prime `p` (including `p = 2`) let `c_p = 1` for odd `p` and `c_2 = 1/4`; then
`‖x - y‖ < c_p ‖y‖` forces `[x] = [y]` (`hensel`).

`descentHom_mem_cover`: if `‖eᵢ‖ < c_p B` and every `x` with `‖x‖ ≤ B` lies within `c_p² m` of some
point of a set `C` (where `m ≤ ‖eᵢ - eⱼ‖`), then every local point maps to `(1,1)`, to the image of
`W[2]`, or to `([x₀ - e₁], [x₀ - e₂])` for some `x₀ ∈ C` with `[x₀ - e₁][x₀ - e₂][x₀ - e₃] = 1`.

With `C` an explicit finite set of rationals this makes the local condition of the 2-Selmer group a
finite computation at **every** prime, uniformly in the configuration of the roots.
-/

open WeierstrassCurve WeierstrassCurve.Affine BSDTrackA

namespace BsdB.LocalCover

open LocalImage LocalImageCluster

variable {p : ℕ} [hp : Fact p.Prime]

/-- The Hensel constant: `1` for odd `p`, `1/4` for `p = 2`. -/
noncomputable def cp (p : ℕ) : ℝ := if p = 2 then 1 / 4 else 1

omit hp in
lemma cp_pos : 0 < cp p := by unfold cp; split_ifs <;> norm_num

omit hp in
lemma cp_le_one : cp p ≤ 1 := by unfold cp; split_ifs <;> norm_num

lemma hensel {x y : ℚ_[p]} (h : ‖x - y‖ < cp p * ‖y‖) : sqClass x = sqClass y := by
  unfold cp at h
  split_ifs at h with hp2
  · subst hp2
    exact PadicSq2.sqClass_eq_of_norm_sub_lt (by linarith)
  · exact PadicSq.sqClass_eq_of_norm_sub_lt hp2 (by linarith)

variable {e₁ e₂ e₃ : ℚ_[p]}

/-- The shape of the conclusion. -/
def CoverImage (e₁ e₂ e₃ : ℚ_[p]) (C : Set ℚ_[p])
    (d : Additive (SqClass ℚ_[p]) × Additive (SqClass ℚ_[p])) : Prop :=
  d ∈ torsImage e₁ e₂ e₃ ∨
  ∃ x₀ ∈ C, x₀ ≠ e₁ ∧ x₀ ≠ e₂ ∧ x₀ ≠ e₃ ∧
    sqClass (x₀ - e₁) * sqClass (x₀ - e₂) * sqClass (x₀ - e₃) = 1 ∧
    d = (Additive.ofMul (sqClass (x₀ - e₁)), Additive.ofMul (sqClass (x₀ - e₂)))

lemma near₁ {x : ℚ_[p]} (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) {Y : ℚ_[p]}
    (hx₁ : x ≠ e₁) (hx₂ : x ≠ e₂) (hx₃ : x ≠ e₃)
    (hY : (x - e₁) * (x - e₂) * (x - e₃) = Y ^ 2)
    (n₂ : ‖x - e₁‖ < cp p * ‖e₁ - e₂‖) (n₃ : ‖x - e₁‖ < cp p * ‖e₁ - e₃‖) :
    (Additive.ofMul (sqClass (x - e₁)), Additive.ofMul (sqClass (x - e₂))) ∈ torsImage e₁ e₂ e₃ := by
  have ha : x - e₁ ≠ 0 := sub_ne_zero.2 hx₁
  have hb : x - e₂ ≠ 0 := sub_ne_zero.2 hx₂
  have hc : x - e₃ ≠ 0 := sub_ne_zero.2 hx₃
  have pa : sqClass (x - e₁) = sqClass ((x - e₂) * (x - e₃)) :=
    sqClass_eq_of_mul_eq_sq ha (mul_ne_zero hb hc) (by rw [← hY]; ring)
  have hb' : sqClass (x - e₂) = sqClass (e₁ - e₂) :=
    hensel (by rw [show x - e₂ - (e₁ - e₂) = x - e₁ by ring]; exact n₂)
  have hc' : sqClass (x - e₃) = sqClass (e₁ - e₃) :=
    hensel (by rw [show x - e₃ - (e₁ - e₃) = x - e₁ by ring]; exact n₃)
  rw [pa, sqClass_mul hb hc, hb', hc', ← sqClass_mul (sub_ne_zero.2 h₁₂) (sub_ne_zero.2 h₁₃)]
  exact mem_torsImage₁

lemma near₂ {x : ℚ_[p]} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) {Y : ℚ_[p]}
    (hx₁ : x ≠ e₁) (hx₂ : x ≠ e₂) (hx₃ : x ≠ e₃)
    (hY : (x - e₁) * (x - e₂) * (x - e₃) = Y ^ 2)
    (n₁ : ‖x - e₂‖ < cp p * ‖e₂ - e₁‖) (n₃ : ‖x - e₂‖ < cp p * ‖e₂ - e₃‖) :
    (Additive.ofMul (sqClass (x - e₁)), Additive.ofMul (sqClass (x - e₂))) ∈ torsImage e₁ e₂ e₃ := by
  have ha : x - e₁ ≠ 0 := sub_ne_zero.2 hx₁
  have hb : x - e₂ ≠ 0 := sub_ne_zero.2 hx₂
  have hc : x - e₃ ≠ 0 := sub_ne_zero.2 hx₃
  have pb : sqClass (x - e₂) = sqClass ((x - e₁) * (x - e₃)) :=
    sqClass_eq_of_mul_eq_sq hb (mul_ne_zero ha hc) (by rw [← hY]; ring)
  have ha' : sqClass (x - e₁) = sqClass (e₂ - e₁) :=
    hensel (by rw [show x - e₁ - (e₂ - e₁) = x - e₂ by ring]; exact n₁)
  have hc' : sqClass (x - e₃) = sqClass (e₂ - e₃) :=
    hensel (by rw [show x - e₃ - (e₂ - e₃) = x - e₂ by ring]; exact n₃)
  rw [pb, sqClass_mul ha hc, ha', hc', ← sqClass_mul (sub_ne_zero.2 (Ne.symm h₁₂))
    (sub_ne_zero.2 h₂₃)]
  exact mem_torsImage₂

lemma near₃ {x : ℚ_[p]}
    (n₁ : ‖x - e₃‖ < cp p * ‖e₃ - e₁‖) (n₂ : ‖x - e₃‖ < cp p * ‖e₃ - e₂‖) :
    (Additive.ofMul (sqClass (x - e₁)), Additive.ofMul (sqClass (x - e₂))) ∈ torsImage e₁ e₂ e₃ := by
  have ha' : sqClass (x - e₁) = sqClass (e₃ - e₁) :=
    hensel (by rw [show x - e₁ - (e₃ - e₁) = x - e₃ by ring]; exact n₁)
  have hb' : sqClass (x - e₂) = sqClass (e₃ - e₂) :=
    hensel (by rw [show x - e₂ - (e₃ - e₂) = x - e₃ by ring]; exact n₂)
  rw [ha', hb']
  exact mem_torsImage₃

variable {W : WeierstrassCurve ℚ_[p]}

/-- **Local image from a finite cover**, at any prime. -/
theorem descentHom_mem_cover (h : IsRoots W e₁ e₂ e₃) (h₁₂ : e₁ ≠ e₂)
    (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) {B m : ℝ} {C : Set ℚ_[p]}
    (hB₁ : ‖e₁‖ < cp p * B) (hB₂ : ‖e₂‖ < cp p * B) (hB₃ : ‖e₃‖ < cp p * B)
    (hm₁₂ : m ≤ ‖e₁ - e₂‖) (hm₁₃ : m ≤ ‖e₁ - e₃‖) (hm₂₃ : m ≤ ‖e₂ - e₃‖)
    (hC : ∀ x : ℚ_[p], ‖x‖ ≤ B → ∃ x₀ ∈ C, ‖x - x₀‖ < cp p * (cp p * m))
    (P : W.toAffine.Point) :
    CoverImage e₁ e₂ e₃ C (descentHom W e₁ e₂ e₃ h two_ne_zero h₁₂ h₁₃ h₂₃ P) := by
  have hc0 := cp_pos (p := p)
  have hc1 := cp_le_one (p := p)
  rcases descentHom_cases h h₁₂ h₁₃ h₂₃ P with h1 | ⟨x, Y, hx₁, hx₂, hx₃, hY, hP⟩
  · exact Or.inl h1
  rw [hP]
  have ha : x - e₁ ≠ 0 := sub_ne_zero.2 hx₁
  have hb : x - e₂ ≠ 0 := sub_ne_zero.2 hx₂
  have hc : x - e₃ ≠ 0 := sub_ne_zero.2 hx₃
  have hprod : sqClass (x - e₁) * sqClass (x - e₂) * sqClass (x - e₃) = 1 := by
    rw [← sqClass_mul ha hb, ← sqClass_mul (mul_ne_zero ha hb) hc, hY, sqClass_sq]
  -- far region
  by_cases hfar : B < ‖x‖
  · left
    have hx0 : x ≠ 0 := by rintro rfl; simp at hfar; nlinarith [hc0, norm_nonneg e₁]
    have f : ∀ e : ℚ_[p], ‖e‖ < cp p * B → sqClass (x - e) = sqClass x := fun e he =>
      hensel (by
        rw [show x - e - x = -e by ring, norm_neg]
        exact lt_of_lt_of_le he (mul_le_mul_of_nonneg_left hfar.le hc0.le))
    have h1 : sqClass x = 1 := by
      have := hprod
      rw [f _ hB₁, f _ hB₂, f _ hB₃, SqClass.mul_self, one_mul] at this
      exact this
    rw [f _ hB₁, f _ hB₂, h1]
    exact mem_torsImage₀
  push_neg at hfar
  -- near a root
  by_cases n1 : ‖x - e₁‖ < cp p * ‖e₁ - e₂‖ ∧ ‖x - e₁‖ < cp p * ‖e₁ - e₃‖
  · exact Or.inl (near₁ h₁₂ h₁₃ hx₁ hx₂ hx₃ hY n1.1 n1.2)
  by_cases n2 : ‖x - e₂‖ < cp p * ‖e₂ - e₁‖ ∧ ‖x - e₂‖ < cp p * ‖e₂ - e₃‖
  · exact Or.inl (near₂ h₁₂ h₂₃ hx₁ hx₂ hx₃ hY n2.1 n2.2)
  by_cases n3 : ‖x - e₃‖ < cp p * ‖e₃ - e₁‖ ∧ ‖x - e₃‖ < cp p * ‖e₃ - e₂‖
  · exact Or.inl (near₃ n3.1 n3.2)
  -- middle region: use the cover
  right
  have lb : ∀ {e e' e'' : ℚ_[p]}, m ≤ ‖e - e'‖ → m ≤ ‖e - e''‖ →
      ¬ (‖x - e‖ < cp p * ‖e - e'‖ ∧ ‖x - e‖ < cp p * ‖e - e''‖) → cp p * m ≤ ‖x - e‖ := by
    intro e e' e'' h1 h2 hn
    rw [not_and_or, not_lt, not_lt] at hn
    rcases hn with hn | hn
    · exact le_trans (mul_le_mul_of_nonneg_left h1 hc0.le) hn
    · exact le_trans (mul_le_mul_of_nonneg_left h2 hc0.le) hn
  have l1 := lb hm₁₂ hm₁₃ n1
  have l2 := lb (by rw [norm_sub_rev]; exact hm₁₂) hm₂₃ n2
  have l3 := lb (by rw [norm_sub_rev]; exact hm₁₃) (by rw [norm_sub_rev]; exact hm₂₃) n3
  obtain ⟨x₀, hx₀C, hx₀⟩ := hC x hfar
  have close : ∀ e : ℚ_[p], cp p * m ≤ ‖x - e‖ →
      ‖x₀ - e‖ = ‖x - e‖ ∧ sqClass (x - e) = sqClass (x₀ - e) := by
    intro e he
    have hlt : ‖x - x₀‖ < cp p * ‖x - e‖ :=
      lt_of_lt_of_le hx₀ (mul_le_mul_of_nonneg_left he hc0.le)
    have hlt' : ‖-(x - x₀)‖ < ‖x - e‖ := by
      rw [norm_neg]; exact lt_of_lt_of_le hlt (by nlinarith [norm_nonneg (x - e)])
    have hn : ‖x₀ - e‖ = ‖x - e‖ := by
      rw [show x₀ - e = (x - e) + -(x - x₀) by ring, norm_add_of_lt hlt']
    refine ⟨hn, hensel ?_⟩
    rw [show x - e - (x₀ - e) = x - x₀ by ring, hn]; exact hlt
  obtain ⟨c1, d1⟩ := close e₁ l1
  obtain ⟨c2, d2⟩ := close e₂ l2
  obtain ⟨c3, d3⟩ := close e₃ l3
  have ne : ∀ e : ℚ_[p], ‖x₀ - e‖ = ‖x - e‖ → x - e ≠ 0 → x₀ ≠ e := fun e h1 h2 h3 => by
    rw [h3, sub_self, norm_zero] at h1; exact h2 (norm_eq_zero.1 h1.symm)
  refine ⟨x₀, hx₀C, ne _ c1 ha, ne _ c2 hb, ne _ c3 hc, ?_, ?_⟩
  · rw [← d1, ← d2, ← d3]; exact hprod
  · rw [d1, d2]

end BsdB.LocalCover
