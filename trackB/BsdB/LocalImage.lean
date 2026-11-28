import BsdB.Selmer2
import BsdB.PadicSq

/-!
# Local descent images at an odd prime with equidistant roots

Let `p` be odd and `W/ℚ_[p]` have the three roots `e₁, e₂, e₃` with
`‖eᵢ - eⱼ‖ = ρ = p ^ (-k)` for all `i ≠ j`, where `k` is **odd**.
(Example: `y² = x³ - n²x` at `p ∣ n`, `n` squarefree: roots `0, ±n`, `ρ = ‖p‖`.)

`descentHom_mem_torsImage`: the image of the local descent map is exactly the image of `W[2]`,
the four classes `(1,1)`, `δ(T₁)`, `δ(T₂)`, `δ(T₃)`. The proof is a case analysis on which root
`x(P)` is closest to, using Hensel (`PadicSq.sqClass_eq_of_norm_sub_lt`); the equidistant case is
excluded because `‖y‖² = ρ³` is impossible for odd `k`.
-/

open WeierstrassCurve WeierstrassCurve.Affine BSDTrackA

namespace BsdB.LocalImage

variable {p : ℕ} [hp : Fact p.Prime]

lemma sqClass_sub_eq (hp2 : p ≠ 2) {x e e' : ℚ_[p]} (h : ‖x - e‖ < ‖e - e'‖) :
    sqClass (x - e') = sqClass (e - e') :=
  PadicSq.sqClass_eq_of_norm_sub_lt hp2 (by rw [show x - e' - (e - e') = x - e by ring]; exact h)

lemma sqClass_sub_eq_far (hp2 : p ≠ 2) {x e e' : ℚ_[p]} (h : ‖e - e'‖ < ‖x - e‖) :
    sqClass (x - e') = sqClass (x - e) :=
  PadicSq.sqClass_eq_of_norm_sub_lt hp2 (by rw [show x - e' - (x - e) = e - e' by ring]; exact h)

lemma not_norm_sq_eq_cube {k : ℕ} (hk : Odd k) {Y : ℚ_[p]} (hY : Y ≠ 0) :
    ‖Y‖ ^ 2 ≠ ((p : ℝ) ^ (-(k : ℤ))) ^ 3 := by
  intro hc
  rw [Padic.norm_eq_zpow_neg_valuation hY, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
    ← zpow_mul] at hc
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have := zpow_right_injective₀ (by linarith : (0 : ℝ) < p) (ne_of_gt hp1) hc
  obtain ⟨j, rfl⟩ := hk
  push_cast at this
  omega

variable {W : WeierstrassCurve ℚ_[p]} {e₁ e₂ e₃ : ℚ_[p]}

/-- The image of `W[2]` under the descent map. -/
noncomputable def torsImage (e₁ e₂ e₃ : ℚ_[p]) : Set (Additive (SqClass ℚ_[p]) × Additive (SqClass ℚ_[p])) :=
  {(Additive.ofMul 1, Additive.ofMul 1),
   (Additive.ofMul (sqClass ((e₁ - e₂) * (e₁ - e₃))), Additive.ofMul (sqClass (e₁ - e₂))),
   (Additive.ofMul (sqClass (e₂ - e₁)), Additive.ofMul (sqClass ((e₂ - e₁) * (e₂ - e₃)))),
   (Additive.ofMul (sqClass (e₃ - e₁)), Additive.ofMul (sqClass (e₃ - e₂)))}

lemma mem_torsImage₀ : (Additive.ofMul 1, Additive.ofMul 1) ∈ torsImage e₁ e₂ e₃ := Or.inl rfl
lemma mem_torsImage₁ :
    (Additive.ofMul (sqClass ((e₁ - e₂) * (e₁ - e₃))), Additive.ofMul (sqClass (e₁ - e₂))) ∈
      torsImage e₁ e₂ e₃ := Or.inr (Or.inl rfl)
lemma mem_torsImage₂ :
    (Additive.ofMul (sqClass (e₂ - e₁)), Additive.ofMul (sqClass ((e₂ - e₁) * (e₂ - e₃)))) ∈
      torsImage e₁ e₂ e₃ := Or.inr (Or.inr (Or.inl rfl))
lemma mem_torsImage₃ :
    (Additive.ofMul (sqClass (e₃ - e₁)), Additive.ofMul (sqClass (e₃ - e₂))) ∈
      torsImage e₁ e₂ e₃ := Or.inr (Or.inr (Or.inr rfl))

/-- **Local image at an odd prime with equidistant roots at odd distance**: every point maps to
the descent image of a 2-torsion point. -/
theorem descentHom_mem_torsImage (hp2 : p ≠ 2) (h : IsRoots W e₁ e₂ e₃) (h₁₂ : e₁ ≠ e₂)
    (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) {k : ℕ} (hk : Odd k)
    (d₁₂ : ‖e₁ - e₂‖ = (p : ℝ) ^ (-(k : ℤ))) (d₁₃ : ‖e₁ - e₃‖ = (p : ℝ) ^ (-(k : ℤ)))
    (d₂₃ : ‖e₂ - e₃‖ = (p : ℝ) ^ (-(k : ℤ))) (P : W.toAffine.Point) :
    descentHom W e₁ e₂ e₃ h two_ne_zero h₁₂ h₁₃ h₂₃ P ∈ torsImage e₁ e₂ e₃ := by
  set ρ : ℝ := (p : ℝ) ^ (-(k : ℤ)) with hρ
  have hd : descentHom W e₁ e₂ e₃ h two_ne_zero h₁₂ h₁₃ h₂₃ P =
      (Additive.ofMul (deltaPt W e₁ e₂ e₃ P), Additive.ofMul (deltaPt W e₂ e₁ e₃ P)) := rfl
  rw [hd]
  rcases P with _ | ⟨x, y, hxy⟩
  · exact mem_torsImage₀
  simp only [deltaPt_some]
  have heq := (h.equation_iff two_ne_zero x y).1 hxy.1
  set Y := (2 * y + W.a₁ * x + W.a₃) / 2 with hYdef
  have hY : (x - e₁) * (x - e₂) * (x - e₃) = Y ^ 2 := by
    rw [hYdef, div_pow]; field_simp; linear_combination -heq
  by_cases hx₁ : x = e₁
  · subst hx₁
    rw [delta_self, delta_of_ne h₁₂]
    exact mem_torsImage₁
  by_cases hx₂ : x = e₂
  · subst hx₂
    rw [delta_of_ne (Ne.symm h₁₂), delta_self]
    exact mem_torsImage₂
  by_cases hx₃ : x = e₃
  · subst hx₃
    rw [delta_of_ne (Ne.symm h₁₃), delta_of_ne (Ne.symm h₂₃)]
    exact mem_torsImage₃
  rw [delta_of_ne hx₁, delta_of_ne hx₂]
  have ha : x - e₁ ≠ 0 := sub_ne_zero.2 hx₁
  have hb : x - e₂ ≠ 0 := sub_ne_zero.2 hx₂
  have hc : x - e₃ ≠ 0 := sub_ne_zero.2 hx₃
  have hY0 : Y ≠ 0 := by
    intro h0; rw [h0] at hY; simp at hY
    rcases hY with (h | h) | h
    · exact ha h
    · exact hb h
    · exact hc h
  -- `sqClass a = sqClass (b * c)` and permutations
  have pa : sqClass (x - e₁) = sqClass ((x - e₂) * (x - e₃)) :=
    sqClass_eq_of_mul_eq_sq ha (mul_ne_zero hb hc) (by rw [← hY]; ring)
  have pb : sqClass (x - e₂) = sqClass ((x - e₁) * (x - e₃)) :=
    sqClass_eq_of_mul_eq_sq hb (mul_ne_zero ha hc) (by rw [← hY]; ring)
  have d₂₁ : ‖e₂ - e₁‖ = ρ := by rw [norm_sub_rev]; exact d₁₂
  have d₃₁ : ‖e₃ - e₁‖ = ρ := by rw [norm_sub_rev]; exact d₁₃
  have d₃₂ : ‖e₃ - e₂‖ = ρ := by rw [norm_sub_rev]; exact d₂₃
  rcases lt_trichotomy ‖x - e₁‖ ρ with hlt | heq1 | hgt
  · -- `x` is close to `e₁`
    have hb' : sqClass (x - e₂) = sqClass (e₁ - e₂) := sqClass_sub_eq hp2 (by rw [d₁₂]; exact hlt)
    have hc' : sqClass (x - e₃) = sqClass (e₁ - e₃) := sqClass_sub_eq hp2 (by rw [d₁₃]; exact hlt)
    rw [pa, sqClass_mul hb hc, hb', hc', ← sqClass_mul (sub_ne_zero.2 h₁₂) (sub_ne_zero.2 h₁₃)]
    exact mem_torsImage₁
  · -- `‖x - e₁‖ = ρ`
    have hb_le : ‖x - e₂‖ ≤ ρ := by
      rw [show x - e₂ = (x - e₁) + (e₁ - e₂) by ring]
      exact le_trans (Padic.nonarchimedean _ _) (max_le heq1.le d₁₂.le)
    have hc_le : ‖x - e₃‖ ≤ ρ := by
      rw [show x - e₃ = (x - e₁) + (e₁ - e₃) by ring]
      exact le_trans (Padic.nonarchimedean _ _) (max_le heq1.le d₁₃.le)
    rcases hb_le.lt_or_eq with hblt | hbeq
    · -- close to `e₂`
      have ha' : sqClass (x - e₁) = sqClass (e₂ - e₁) := sqClass_sub_eq hp2 (by rw [d₂₁]; exact hblt)
      have hc' : sqClass (x - e₃) = sqClass (e₂ - e₃) := sqClass_sub_eq hp2 (by rw [d₂₃]; exact hblt)
      rw [pb, sqClass_mul ha hc, ha', hc', ← sqClass_mul (sub_ne_zero.2 (Ne.symm h₁₂))
        (sub_ne_zero.2 h₂₃)]
      exact mem_torsImage₂
    rcases hc_le.lt_or_eq with hclt | hceq
    · -- close to `e₃`
      have ha' : sqClass (x - e₁) = sqClass (e₃ - e₁) := sqClass_sub_eq hp2 (by rw [d₃₁]; exact hclt)
      have hb' : sqClass (x - e₂) = sqClass (e₃ - e₂) := sqClass_sub_eq hp2 (by rw [d₃₂]; exact hclt)
      rw [ha', hb']
      exact mem_torsImage₃
    · exfalso
      apply not_norm_sq_eq_cube hk hY0
      rw [← norm_pow, ← hY, norm_mul, norm_mul, heq1, hbeq, hceq]
      ring
  · -- `x` is far from all roots
    have hb' : sqClass (x - e₂) = sqClass (x - e₁) :=
      sqClass_sub_eq_far hp2 (by rw [d₁₂]; exact hgt)
    have hc' : sqClass (x - e₃) = sqClass (x - e₁) :=
      sqClass_sub_eq_far hp2 (by rw [d₁₃]; exact hgt)
    have h1 : sqClass (x - e₁) = 1 := by
      have := pa
      rw [sqClass_mul hb hc, hb', hc', SqClass.mul_self] at this
      exact this
    rw [hb', h1]
    exact mem_torsImage₀

/-- The descent images of the 2-torsion points are attained. -/
theorem torsImage_subset_range (h : IsRoots W e₁ e₂ e₃) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃)
    (h₂₃ : e₂ ≠ e₃) :
    torsImage e₁ e₂ e₃ ⊆ Set.range (descentHom W e₁ e₂ e₃ h two_ne_zero h₁₂ h₁₃ h₂₃) := by
  rintro d (rfl | rfl | rfl | rfl)
  · exact ⟨0, rfl⟩
  · refine ⟨twoTorsionPt h two_ne_zero h₁₂ h₁₃ h₂₃ e₁ (Or.inl rfl), ?_⟩
    show (Additive.ofMul (delta e₁ e₂ e₃ e₁), Additive.ofMul (delta e₂ e₁ e₃ e₁)) = _
    rw [delta_self, delta_of_ne h₁₂]
  · refine ⟨twoTorsionPt h two_ne_zero h₁₂ h₁₃ h₂₃ e₂ (Or.inr (Or.inl rfl)), ?_⟩
    show (Additive.ofMul (delta e₁ e₂ e₃ e₂), Additive.ofMul (delta e₂ e₁ e₃ e₂)) = _
    rw [delta_self, delta_of_ne (Ne.symm h₁₂)]
  · refine ⟨twoTorsionPt h two_ne_zero h₁₂ h₁₃ h₂₃ e₃ (Or.inr (Or.inr rfl)), ?_⟩
    show (Additive.ofMul (delta e₁ e₂ e₃ e₃), Additive.ofMul (delta e₂ e₁ e₃ e₃)) = _
    rw [delta_of_ne (Ne.symm h₁₃), delta_of_ne (Ne.symm h₂₃)]

/-- **Exact local image** at an odd prime where the roots are equidistant at odd distance. -/
theorem range_descentHom_eq_torsImage (hp2 : p ≠ 2) (h : IsRoots W e₁ e₂ e₃) (h₁₂ : e₁ ≠ e₂)
    (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) {k : ℕ} (hk : Odd k)
    (d₁₂ : ‖e₁ - e₂‖ = (p : ℝ) ^ (-(k : ℤ))) (d₁₃ : ‖e₁ - e₃‖ = (p : ℝ) ^ (-(k : ℤ)))
    (d₂₃ : ‖e₂ - e₃‖ = (p : ℝ) ^ (-(k : ℤ))) :
    Set.range (descentHom W e₁ e₂ e₃ h two_ne_zero h₁₂ h₁₃ h₂₃) = torsImage e₁ e₂ e₃ :=
  le_antisymm (by
      rintro _ ⟨P, rfl⟩
      exact descentHom_mem_torsImage hp2 h h₁₂ h₁₃ h₂₃ hk d₁₂ d₁₃ d₂₃ P)
    (torsImage_subset_range h h₁₂ h₁₃ h₂₃)

/-- The **local condition of the 2-Selmer group** at such a prime. -/
theorem mem_localCond_iff {W : WeierstrassCurve ℚ} {e₁ e₂ e₃ : ℚ} (hp2 : p ≠ 2)
    (h : IsRoots W e₁ e₂ e₃) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) {k : ℕ} (hk : Odd k)
    (d₁₂ : ‖((e₁ - e₂ : ℚ) : ℚ_[p])‖ = (p : ℝ) ^ (-(k : ℤ)))
    (d₁₃ : ‖((e₁ - e₃ : ℚ) : ℚ_[p])‖ = (p : ℝ) ^ (-(k : ℤ)))
    (d₂₃ : ‖((e₂ - e₃ : ℚ) : ℚ_[p])‖ = (p : ℝ) ^ (-(k : ℤ)))
    (d : Additive (SqClass ℚ) × Additive (SqClass ℚ)) :
    d ∈ Selmer.localCond h h₁₂ h₁₃ h₂₃ (Rat.castHom ℚ_[p]) ↔
      Selmer.locMap (Rat.castHom ℚ_[p]) d ∈
        torsImage ((e₁ : ℚ_[p])) ((e₂ : ℚ_[p])) ((e₃ : ℚ_[p])) := by
  have key := range_descentHom_eq_torsImage (W := W.map (Rat.castHom ℚ_[p])) hp2
    (h.map (Rat.castHom ℚ_[p])) (fun h' => h₁₂ ((Rat.castHom ℚ_[p]).injective h'))
    (fun h' => h₁₃ ((Rat.castHom ℚ_[p]).injective h'))
    (fun h' => h₂₃ ((Rat.castHom ℚ_[p]).injective h')) hk
    (by simpa using d₁₂) (by simpa using d₁₃) (by simpa using d₂₃)
  show Selmer.locMap (Rat.castHom ℚ_[p]) d ∈
      (AddMonoidHom.range (G := (W.map (Rat.castHom ℚ_[p])).toAffine.Point)
        (Selmer.descentL h h₁₂ h₁₃ h₂₃ (Rat.castHom ℚ_[p]))) ↔ _
  rw [AddMonoidHom.mem_range]
  constructor
  · rintro ⟨P, hP⟩
    have : Selmer.locMap (Rat.castHom ℚ_[p]) d ∈ Set.range (descentHom (W.map (Rat.castHom ℚ_[p]))
        _ _ _ (h.map (Rat.castHom ℚ_[p])) two_ne_zero _ _ _) := ⟨P, hP⟩
    rw [key] at this
    simpa using this
  · intro hd
    have hd' : Selmer.locMap (Rat.castHom ℚ_[p]) d ∈ torsImage
        ((Rat.castHom ℚ_[p]) e₁) ((Rat.castHom ℚ_[p]) e₂) ((Rat.castHom ℚ_[p]) e₃) := by
      simpa using hd
    rw [← key] at hd'
    obtain ⟨P, hP⟩ := hd'
    exact ⟨P, hP⟩

end BsdB.LocalImage
