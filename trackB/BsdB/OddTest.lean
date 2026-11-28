import BsdB.LocalCoverQ

/-!
# A computable local test at odd primes, from the classification of root configurations

For `W/ℚ` with integer roots and an odd prime `p`, `oddTest` decides membership in an explicit
four-element superset of the local image at `p`, with no enumeration: the case is read off the
`p`-adic valuations of the root differences (equidistant / one pair closer; parity of the distance;
square class of the far difference), using `LocalImage` and `LocalImageCluster`.

`oddTest_of_mem_localCond`: the test is sound for the local condition of `Sel⁽²⁾`.
-/

open WeierstrassCurve WeierstrassCurve.Affine BSDTrackA

namespace BsdB.OddTest

open LocalImage LocalImageCluster LocalCoverQ SelTest

/-! ### Permuting the roots -/

section Perm

variable {F : Type*} [Field F] {W : WeierstrassCurve F} {e₁ e₂ e₃ : F}

lemma deltaPt_swap (P : W.toAffine.Point) : deltaPt W e₁ e₃ e₂ P = deltaPt W e₁ e₂ e₃ P := by
  rcases P with _ | ⟨x, y, hxy⟩
  · rfl
  · simp only [deltaPt_some]
    by_cases hx : x = e₁
    · rw [hx, delta_self, delta_self, mul_comm]
    · rw [delta_of_ne hx, delta_of_ne hx]

lemma deltaPt_three (h : IsRoots W e₁ e₂ e₃) (h2 : (2 : F) ≠ 0) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃)
    (h₂₃ : e₂ ≠ e₃) (P : W.toAffine.Point) :
    deltaPt W e₃ e₁ e₂ P = deltaPt W e₁ e₂ e₃ P * deltaPt W e₂ e₁ e₃ P := by
  have s12 := sub_ne_zero.2 h₁₂
  have s13 := sub_ne_zero.2 h₁₃
  have s23 := sub_ne_zero.2 h₂₃
  have s21 := sub_ne_zero.2 (Ne.symm h₁₂)
  have s31 := sub_ne_zero.2 (Ne.symm h₁₃)
  have s32 := sub_ne_zero.2 (Ne.symm h₂₃)
  rcases P with _ | ⟨x, y, hxy⟩
  · exact (one_mul 1).symm
  simp only [deltaPt_some]
  by_cases hx₁ : x = e₁
  · rw [hx₁, delta_of_ne h₁₃, delta_self, delta_of_ne h₁₂, sqClass_mul s12 s13,
      mul_right_comm, SqClass.mul_self, one_mul]
  by_cases hx₂ : x = e₂
  · rw [hx₂, delta_of_ne h₂₃, delta_of_ne (Ne.symm h₁₂), delta_self, sqClass_mul s21 s23,
      ← mul_assoc, SqClass.mul_self, one_mul]
  by_cases hx₃ : x = e₃
  · rw [hx₃, delta_self, delta_of_ne (Ne.symm h₁₃), delta_of_ne (Ne.symm h₂₃), sqClass_mul s31 s32]
  rw [delta_of_ne hx₁, delta_of_ne hx₂, delta_of_ne hx₃]
  have heq := (h.equation_iff h2 x y).1 hxy.1
  set Y := (2 * y + W.a₁ * x + W.a₃) / 2 with hYdef
  have hY : (x - e₁) * (x - e₂) * (x - e₃) = Y ^ 2 := by
    rw [hYdef, div_pow]; field_simp; linear_combination -heq
  have ha := sub_ne_zero.2 hx₁
  have hb := sub_ne_zero.2 hx₂
  have hc := sub_ne_zero.2 hx₃
  rw [← sqClass_mul ha hb]
  exact sqClass_eq_of_mul_eq_sq hc (mul_ne_zero ha hb) (by rw [← hY]; ring)

end Perm

/-! ### Integer representatives -/

def unitReps (g : ℤ) : List (ℤ × ℤ) := [(1, 1), (1, g), (g, 1), (g, g)]
def diagReps (p : ℕ) (g : ℤ) : List (ℤ × ℤ) :=
  [(1, 1), (g, g), ((p : ℤ), (p : ℤ)), ((p : ℤ) * g, (p : ℤ) * g)]
def clusterReps (ε t : ℤ) : List (ℤ × ℤ) := [(1, 1), (ε, ε), (t, t * ε), (t * ε, t)]

/-- Representatives of (a superset of) the local image for roots `(f₁, f₂, f₃)`, assuming
`v(f₁ - f₂)` is the largest of the three valuations. -/
def repsFor (p : ℕ) (g f₁ f₂ f₃ : ℤ) : List (ℤ × ℤ) :=
  if (split p (f₁ - f₂)).1 = (split p (f₁ - f₃)).1 then
    (if (split p (f₁ - f₃)).1 % 2 = 1 then torsPairs f₁ f₂ f₃ else unitReps g)
  else if (split p (f₁ - f₃)).1 % 2 = 1 then torsPairs f₁ f₂ f₃
  else if sqT p (f₁ - f₃) then diagReps p g else clusterReps (f₁ - f₃) (f₁ - f₂)

variable {p : ℕ} [hp : Fact p.Prime]

/-- `(d₁, d₂)` is represented by a pair of the list. -/
def InReps (p : ℕ) [Fact p.Prime] (R : List (ℤ × ℤ)) (d₁ d₂ : SqClass ℚ_[p]) : Prop :=
  ∃ r ∈ R, r.1 ≠ 0 ∧ r.2 ≠ 0 ∧ d₁ = sqClass (((r.1 : ℤ) : ℚ) : ℚ_[p]) ∧
    d₂ = sqClass (((r.2 : ℤ) : ℚ) : ℚ_[p])

lemma cI (z : ℤ) : (((z : ℤ) : ℚ) : ℚ_[p]) = (z : ℚ_[p]) := by push_cast; rfl

lemma norm_int {D : ℤ} (hD : D ≠ 0) :
    ‖(((D : ℤ) : ℚ) : ℚ_[p])‖ = (p : ℝ) ^ (-((split p D).1 : ℤ)) := by
  have hD' : (((D : ℤ) : ℚ) : ℚ_[p]) ≠ 0 := by exact_mod_cast hD
  rw [Padic.norm_eq_zpow_neg_valuation hD', val_split hD]

lemma norm_lt_iff {D D' : ℤ} (hD : D ≠ 0) (hD' : D' ≠ 0) :
    ‖(((D : ℤ) : ℚ) : ℚ_[p])‖ < ‖(((D' : ℤ) : ℚ) : ℚ_[p])‖ ↔ (split p D').1 < (split p D).1 := by
  rw [norm_int hD, norm_int hD']
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  rw [zpow_lt_zpow_iff_right₀ hp1]
  omega

lemma norm_eq_iff {D D' : ℤ} (hD : D ≠ 0) (hD' : D' ≠ 0) :
    ‖(((D : ℤ) : ℚ) : ℚ_[p])‖ = ‖(((D' : ℤ) : ℚ) : ℚ_[p])‖ ↔ (split p D).1 = (split p D').1 := by
  rw [norm_int hD, norm_int hD']
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  constructor
  · intro h
    have := zpow_right_injective₀ (by linarith : (0 : ℝ) < p) (ne_of_gt hp1) h
    simp only [neg_inj, Nat.cast_inj] at this
    exact this
  · intro h; rw [h]

/-- Square classes of even valuation are `1` or `[g]`. -/
lemma even_cases (hp2 : p ≠ 2) {g : ℤ} (hg : sqT p g = false) (hgp : ¬ (p : ℤ) ∣ g)
    {a : ℚ_[p]} (ha : a ≠ 0) (hva : Even a.valuation) :
    sqClass a = 1 ∨ sqClass a = sqClass (((g : ℤ) : ℚ) : ℚ_[p]) := by
  have hg0 : g ≠ 0 := by rintro rfl; exact hgp (dvd_zero _)
  have hg' : (((g : ℤ) : ℚ) : ℚ_[p]) ≠ 0 := by exact_mod_cast hg0
  refine evenClass_cases hp2 ha hg' hva ?_ ?_
  · rw [val_split hg0, split_not_dvd' hgp]; exact ⟨0, rfl⟩
  · intro h1; rw [sqT_iff hg0] at h1; rw [h1] at hg; simp at hg
where
  split_not_dvd' {w : ℤ} (hw : ¬ (p : ℤ) ∣ w) : ((split p w).1 : ℤ) = 0 := by
    have hw0 : w ≠ 0 := by rintro rfl; exact hw (dvd_zero _)
    have hs := split_spec p w
    by_contra h0
    have hpos : 0 < (split p w).1 := by omega
    apply hw
    rw [hs]
    exact Dvd.dvd.mul_right (dvd_pow_self _ (by omega)) _

/-- Every square class is `1, [g], [p]` or `[pg]`. -/
lemma all_cases (hp2 : p ≠ 2) {g : ℤ} (hg : sqT p g = false) (hgp : ¬ (p : ℤ) ∣ g)
    (c : SqClass ℚ_[p]) :
    ∃ r ∈ [1, g, (p : ℤ), (p : ℤ) * g], r ≠ 0 ∧ c = sqClass (((r : ℤ) : ℚ) : ℚ_[p]) := by
  have hg0 : g ≠ 0 := by rintro rfl; exact hgp (dvd_zero _)
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  obtain ⟨u, rfl⟩ := SqClass.mk_surjective c
  have hu : (u : ℚ_[p]) ≠ 0 := u.ne_zero
  have hsq : SqClass.mk u = sqClass (u : ℚ_[p]) := by rw [sqClass_of_ne hu]; congr 1; ext; simp
  rw [hsq]
  have hpp : (((p : ℤ) : ℚ) : ℚ_[p]) ≠ 0 := by exact_mod_cast hp0
  have h1 : sqClass (((1 : ℤ) : ℚ) : ℚ_[p]) = 1 := by push_cast; exact GoodPrime.sqClass_one'
  by_cases hev : Even (u : ℚ_[p]).valuation
  · rcases even_cases hp2 hg hgp hu hev with h | h
    · exact ⟨1, by simp, one_ne_zero, by rw [h, h1]⟩
    · exact ⟨g, by simp, hg0, h⟩
  · have hv : Even ((u : ℚ_[p]) * (((p : ℤ) : ℚ) : ℚ_[p])).valuation := by
      rw [Padic.valuation_mul hu hpp, show (((p : ℤ) : ℚ) : ℚ_[p]) = (p : ℚ_[p]) by push_cast; rfl,
        Padic.valuation_p]
      rcases Int.not_even_iff_odd.1 hev with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
    have hsplit : sqClass (u : ℚ_[p]) =
        sqClass ((u : ℚ_[p]) * (((p : ℤ) : ℚ) : ℚ_[p])) * sqClass (((p : ℤ) : ℚ) : ℚ_[p]) := by
      rw [sqClass_mul hu hpp, mul_assoc, SqClass.mul_self, mul_one]
    rcases even_cases hp2 hg hgp (mul_ne_zero hu hpp) hv with h | h
    · refine ⟨p, by simp, hp0, ?_⟩
      rw [hsplit, h, one_mul]
    · have hg' : (((g : ℤ) : ℚ) : ℚ_[p]) ≠ 0 := by exact_mod_cast hg0
      refine ⟨(p : ℤ) * g, by simp, mul_ne_zero hp0 hg0, ?_⟩
      rw [hsplit, h, ← sqClass_mul hg' hpp]
      congr 1; push_cast; ring

lemma sub_cast (a b : ℤ) :
    (((a : ℤ) : ℚ) : ℚ_[p]) - (((b : ℤ) : ℚ) : ℚ_[p]) = (((a - b : ℤ) : ℚ) : ℚ_[p]) := by
  push_cast; ring

lemma mul_cast (a b : ℤ) :
    (((a : ℤ) : ℚ) : ℚ_[p]) * (((b : ℤ) : ℚ) : ℚ_[p]) = (((a * b : ℤ) : ℚ) : ℚ_[p]) := by
  push_cast; ring

lemma one_cast : sqClass ((((1 : ℤ) : ℚ)) : ℚ_[p]) = 1 := by
  push_cast; exact GoodPrime.sqClass_one'

section Sound

variable {f₁ f₂ f₃ : ℤ}

lemma tors_inReps (n12 : f₁ - f₂ ≠ 0) (n13 : f₁ - f₃ ≠ 0) (n23 : f₂ - f₃ ≠ 0)
    {d : Additive (SqClass ℚ_[p]) × Additive (SqClass ℚ_[p])}
    (hd : d ∈ torsImage (((f₁ : ℤ) : ℚ) : ℚ_[p]) (((f₂ : ℤ) : ℚ) : ℚ_[p]) (((f₃ : ℤ) : ℚ) : ℚ_[p])) :
    InReps p (torsPairs f₁ f₂ f₃) (Additive.toMul d.1) (Additive.toMul d.2) := by
  have n21 : f₂ - f₁ ≠ 0 := fun h0 => n12 (by linear_combination -h0)
  have n31 : f₃ - f₁ ≠ 0 := fun h0 => n13 (by linear_combination -h0)
  have n32 : f₃ - f₂ ≠ 0 := fun h0 => n23 (by linear_combination -h0)
  rcases hd with rfl | rfl | rfl | rfl
  · exact ⟨(1, 1), by simp [torsPairs], one_ne_zero, one_ne_zero, one_cast.symm, one_cast.symm⟩
  · refine ⟨((f₁ - f₂) * (f₁ - f₃), f₁ - f₂), by simp [torsPairs], mul_ne_zero n12 n13, n12, ?_, ?_⟩
    · show sqClass (_ * _) = _; rw [sub_cast, sub_cast, mul_cast]
    · show sqClass _ = _; rw [sub_cast]
  · refine ⟨(f₂ - f₁, (f₂ - f₁) * (f₂ - f₃)), by simp [torsPairs], n21, mul_ne_zero n21 n23, ?_, ?_⟩
    · show sqClass _ = _; rw [sub_cast]
    · show sqClass (_ * _) = _; rw [sub_cast, sub_cast, mul_cast]
  · refine ⟨(f₃ - f₁, f₃ - f₂), by simp [torsPairs], n31, n32, ?_, ?_⟩
    · show sqClass _ = _; rw [sub_cast]
    · show sqClass _ = _; rw [sub_cast]

variable {Wp : WeierstrassCurve ℚ_[p]}

/-- **Soundness of `repsFor`** at an odd prime, when `v(f₁ - f₂)` is the largest valuation. -/
theorem reps_sound (hp2 : p ≠ 2)
    (h : IsRoots Wp (((f₁ : ℤ) : ℚ) : ℚ_[p]) (((f₂ : ℤ) : ℚ) : ℚ_[p]) (((f₃ : ℤ) : ℚ) : ℚ_[p]))
    (h₁₂ : (((f₁ : ℤ) : ℚ) : ℚ_[p]) ≠ (((f₂ : ℤ) : ℚ) : ℚ_[p]))
    (h₁₃ : (((f₁ : ℤ) : ℚ) : ℚ_[p]) ≠ (((f₃ : ℤ) : ℚ) : ℚ_[p]))
    (h₂₃ : (((f₂ : ℤ) : ℚ) : ℚ_[p]) ≠ (((f₃ : ℤ) : ℚ) : ℚ_[p]))
    (n12 : f₁ - f₂ ≠ 0) (n13 : f₁ - f₃ ≠ 0) (n23 : f₂ - f₃ ≠ 0)
    (htop₁ : (split p (f₁ - f₃)).1 ≤ (split p (f₁ - f₂)).1)
    (htop₂ : (split p (f₂ - f₃)).1 ≤ (split p (f₁ - f₂)).1)
    {g : ℤ} (hg : sqT p g = false) (hgp : ¬ (p : ℤ) ∣ g) (P : Wp.toAffine.Point) :
    InReps p (repsFor p g f₁ f₂ f₃) (deltaPt Wp (((f₁ : ℤ) : ℚ) : ℚ_[p]) (((f₂ : ℤ) : ℚ) : ℚ_[p])
      (((f₃ : ℤ) : ℚ) : ℚ_[p]) P) (deltaPt Wp (((f₂ : ℤ) : ℚ) : ℚ_[p])
      (((f₁ : ℤ) : ℚ) : ℚ_[p]) (((f₃ : ℤ) : ℚ) : ℚ_[p]) P) := by
  have hg0 : g ≠ 0 := by rintro rfl; exact hgp (dvd_zero _)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hd : descentHom Wp _ _ _ h two_ne_zero h₁₂ h₁₃ h₂₃ P =
      (Additive.ofMul (deltaPt Wp _ _ _ P), Additive.ofMul (deltaPt Wp (((f₂ : ℤ) : ℚ) : ℚ_[p])
        (((f₁ : ℤ) : ℚ) : ℚ_[p]) (((f₃ : ℤ) : ℚ) : ℚ_[p]) P)) := rfl
  set k := (split p (f₁ - f₃)).1 with hk
  have N12 := norm_int (p := p) n12
  have N13 := norm_int (p := p) n13
  have N23 := norm_int (p := p) n23
  rw [← sub_cast] at N12 N13 N23
  have V13 : ((((f₁ : ℤ) : ℚ) : ℚ_[p]) - (((f₃ : ℤ) : ℚ) : ℚ_[p])).valuation = k := by
    rw [sub_cast, val_split n13]
  have V12 : ((((f₁ : ℤ) : ℚ) : ℚ_[p]) - (((f₂ : ℤ) : ℚ) : ℚ_[p])).valuation =
      (split p (f₁ - f₂)).1 := by rw [sub_cast, val_split n12]
  unfold repsFor
  split_ifs with hA hodd hodd' hsq
  · -- equidistant, odd distance
    have hk23 : (split p (f₂ - f₃)).1 = k := by
      have hle : ‖(((f₂ : ℤ) : ℚ) : ℚ_[p]) - (((f₃ : ℤ) : ℚ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
        rw [show (((f₂ : ℤ) : ℚ) : ℚ_[p]) - (((f₃ : ℤ) : ℚ) : ℚ_[p]) =
          ((((f₁ : ℤ) : ℚ) : ℚ_[p]) - (((f₃ : ℤ) : ℚ) : ℚ_[p])) +
          -((((f₁ : ℤ) : ℚ) : ℚ_[p]) - (((f₂ : ℤ) : ℚ) : ℚ_[p])) by ring]
        refine le_trans (Padic.nonarchimedean _ _) (max_le (le_of_eq N13) ?_)
        rw [norm_neg, N12, hA]
      rw [N23, zpow_le_zpow_iff_right₀ hp1] at hle
      omega
    have hrange := range_descentHom_eq_torsImage hp2 h h₁₂ h₁₃ h₂₃ (k := k) (Nat.odd_iff.2 hodd)
      (by rw [N12, hA]) N13 (by rw [N23, hk23])
    have hmem : descentHom Wp _ _ _ h two_ne_zero h₁₂ h₁₃ h₂₃ P ∈
        torsImage (((f₁ : ℤ) : ℚ) : ℚ_[p]) (((f₂ : ℤ) : ℚ) : ℚ_[p]) (((f₃ : ℤ) : ℚ) : ℚ_[p]) := by
      rw [← hrange]; exact ⟨P, rfl⟩
    rw [hd] at hmem
    exact tors_inReps n12 n13 n23 hmem
  · -- equidistant, even distance
    have hk23 : (split p (f₂ - f₃)).1 = k := by
      have hle : ‖(((f₂ : ℤ) : ℚ) : ℚ_[p]) - (((f₃ : ℤ) : ℚ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
        rw [show (((f₂ : ℤ) : ℚ) : ℚ_[p]) - (((f₃ : ℤ) : ℚ) : ℚ_[p]) =
          ((((f₁ : ℤ) : ℚ) : ℚ_[p]) - (((f₃ : ℤ) : ℚ) : ℚ_[p])) +
          -((((f₁ : ℤ) : ℚ) : ℚ_[p]) - (((f₂ : ℤ) : ℚ) : ℚ_[p])) by ring]
        refine le_trans (Padic.nonarchimedean _ _) (max_le (le_of_eq N13) ?_)
        rw [norm_neg, N12, hA]
      rw [N23, zpow_le_zpow_iff_right₀ hp1] at hle
      omega
    have hev : Even ((((f₁ : ℤ) : ℚ) : ℚ_[p]) - (((f₂ : ℤ) : ℚ) : ℚ_[p])).valuation := by
      rw [V12, hA]; exact ⟨(k / 2 : ℕ), by omega⟩
    obtain ⟨a, b, ha, hb, hva, hvb, hab⟩ := descentHom_evenPair hp2 h h₁₂ h₁₃ h₂₃
      (by rw [N13, N12, hA]) (by rw [N23, N12, hA, hk23]) hev P
    rw [hd, Prod.mk.injEq] at hab
    have e1 := Additive.ofMul.injective hab.1
    have e2 := Additive.ofMul.injective hab.2
    rw [e1, e2]
    rcases even_cases hp2 hg hgp ha hva with h1 | h1 <;>
      rcases even_cases hp2 hg hgp hb hvb with h2 | h2 <;> rw [h1, h2]
    · exact ⟨(1, 1), by simp [unitReps], one_ne_zero, one_ne_zero, one_cast.symm, one_cast.symm⟩
    · exact ⟨(1, g), by simp [unitReps], one_ne_zero, hg0, one_cast.symm, rfl⟩
    · exact ⟨(g, 1), by simp [unitReps], hg0, one_ne_zero, rfl, one_cast.symm⟩
    · exact ⟨(g, g), by simp [unitReps], hg0, hg0, rfl, rfl⟩
  · -- cluster, odd distance
    have hρ : ‖(((f₁ : ℤ) : ℚ) : ℚ_[p]) - (((f₂ : ℤ) : ℚ) : ℚ_[p])‖ <
        ‖(((f₁ : ℤ) : ℚ) : ℚ_[p]) - (((f₃ : ℤ) : ℚ) : ℚ_[p])‖ := by
      rw [N12, N13, zpow_lt_zpow_iff_right₀ hp1]; omega
    have hrange := range_descentHom_eq_torsImage_cluster hp2 h h₁₂ h₁₃ h₂₃ hρ (by
      rw [V13]; intro he; obtain ⟨j, hj⟩ := he; omega)
    have hmem : descentHom Wp _ _ _ h two_ne_zero h₁₂ h₁₃ h₂₃ P ∈
        torsImage (((f₁ : ℤ) : ℚ) : ℚ_[p]) (((f₂ : ℤ) : ℚ) : ℚ_[p]) (((f₃ : ℤ) : ℚ) : ℚ_[p]) := by
      rw [← hrange]; exact ⟨P, rfl⟩
    rw [hd] at hmem
    exact tors_inReps n12 n13 n23 hmem
  · -- cluster, even distance, `[e₁ - e₃] = 1`: diagonal
    have hρ : ‖(((f₁ : ℤ) : ℚ) : ℚ_[p]) - (((f₂ : ℤ) : ℚ) : ℚ_[p])‖ <
        ‖(((f₁ : ℤ) : ℚ) : ℚ_[p]) - (((f₃ : ℤ) : ℚ) : ℚ_[p])‖ := by
      rw [N12, N13, zpow_lt_zpow_iff_right₀ hp1]; omega
    have hε : sqClass ((((f₁ : ℤ) : ℚ) : ℚ_[p]) - (((f₃ : ℤ) : ℚ) : ℚ_[p])) = 1 := by
      rw [sub_cast, sqT_iff n13]; exact hsq
    have hdiag := descentHom_diag_cluster hp2 h h₁₂ h₁₃ h₂₃ hρ hε P
    rw [hd] at hdiag
    simp only [toMul_ofMul] at hdiag
    rw [← hdiag]
    obtain ⟨r, hr, hr0, hc⟩ := all_cases hp2 hg hgp (deltaPt Wp _ _ _ P)
    refine ⟨(r, r), ?_, hr0, hr0, hc, hc⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [diagReps]
  · -- cluster, even distance, `[e₁ - e₃] ≠ 1`
    have hρ : ‖(((f₁ : ℤ) : ℚ) : ℚ_[p]) - (((f₂ : ℤ) : ℚ) : ℚ_[p])‖ <
        ‖(((f₁ : ℤ) : ℚ) : ℚ_[p]) - (((f₃ : ℤ) : ℚ) : ℚ_[p])‖ := by
      rw [N12, N13, zpow_lt_zpow_iff_right₀ hp1]; omega
    have hε : sqClass ((((f₁ : ℤ) : ℚ) : ℚ_[p]) - (((f₃ : ℤ) : ℚ) : ℚ_[p])) ≠ 1 := by
      rw [sub_cast, Ne, sqT_iff n13]; exact hsq
    have hev : Even ((((f₁ : ℤ) : ℚ) : ℚ_[p]) - (((f₃ : ℤ) : ℚ) : ℚ_[p])).valuation := by
      rw [V13]; exact ⟨(k / 2 : ℕ), by omega⟩
    have hmem := descentHom_mem_clusterImage hp2 h h₁₂ h₁₃ h₂₃ hρ hev hε P
    rw [hd] at hmem
    have E : sqClass ((((f₁ : ℤ) : ℚ) : ℚ_[p]) - (((f₃ : ℤ) : ℚ) : ℚ_[p])) =
        sqClass ((((f₁ - f₃ : ℤ) : ℚ)) : ℚ_[p]) := by rw [sub_cast]
    have T : sqClass ((((f₁ : ℤ) : ℚ) : ℚ_[p]) - (((f₂ : ℤ) : ℚ) : ℚ_[p])) =
        sqClass ((((f₁ - f₂ : ℤ) : ℚ)) : ℚ_[p]) := by rw [sub_cast]
    have TE : sqClass ((((f₁ - f₂ : ℤ) : ℚ)) : ℚ_[p]) * sqClass ((((f₁ - f₃ : ℤ) : ℚ)) : ℚ_[p]) =
        sqClass (((((f₁ - f₂) * (f₁ - f₃) : ℤ) : ℚ)) : ℚ_[p]) := by
      rw [← sqClass_mul (by exact_mod_cast n12) (by exact_mod_cast n13), mul_cast]
    simp only [clusterImage, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
      EmbeddingLike.apply_eq_iff_eq] at hmem
    rw [E, T, TE] at hmem
    rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨(1, 1), by simp [clusterReps], one_ne_zero, one_ne_zero, h1.trans one_cast.symm,
        h2.trans one_cast.symm⟩
    · exact ⟨(f₁ - f₃, f₁ - f₃), by simp [clusterReps], n13, n13, h1, h2⟩
    · exact ⟨(f₁ - f₂, (f₁ - f₂) * (f₁ - f₃)), by simp [clusterReps], n12, mul_ne_zero n12 n13,
        h1, h2⟩
    · exact ⟨((f₁ - f₂) * (f₁ - f₃), f₁ - f₂), by simp [clusterReps], mul_ne_zero n12 n13, n12,
        h1, h2⟩

end Sound

/-! ### The test -/

/-- The local test at an odd prime `p` (with a fixed non-residue `g`). -/
def oddTest (p : ℕ) (g E₁ E₂ E₃ a b : ℤ) : Bool :=
  if (split p (E₁ - E₃)).1 ≤ (split p (E₁ - E₂)).1 ∧ (split p (E₂ - E₃)).1 ≤ (split p (E₁ - E₂)).1 then
    pairTest p (repsFor p g E₁ E₂ E₃) a b
  else if (split p (E₁ - E₂)).1 ≤ (split p (E₁ - E₃)).1 ∧
      (split p (E₂ - E₃)).1 ≤ (split p (E₁ - E₃)).1 then
    pairTest p (repsFor p g E₁ E₃ E₂) a (a * b)
  else pairTest p (repsFor p g E₂ E₃ E₁) b (a * b)

lemma split_neg {D : ℤ} (hD : D ≠ 0) : (split p (-D)).1 = (split p D).1 := by
  have h1 := val_split (p := p) hD
  have h2 := val_split (p := p) (neg_ne_zero.2 hD)
  rw [show (((-D : ℤ) : ℚ) : ℚ_[p]) = -(((D : ℤ) : ℚ) : ℚ_[p]) by push_cast; ring,
    Selmer.val_neg] at h2
  omega

lemma pairTest_of_inReps {R : List (ℤ × ℤ)} {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : InReps p R (sqClass (((a : ℤ) : ℚ) : ℚ_[p])) (sqClass (((b : ℤ) : ℚ) : ℚ_[p]))) :
    pairTest p R a b = true := by
  obtain ⟨r, hr, h1, h2, e1, e2⟩ := h
  unfold pairTest
  rw [List.any_eq_true]
  exact ⟨r, hr, by rw [Bool.and_eq_true, ← sqT_eq_iff ha h1, ← sqT_eq_iff hb h2]; exact ⟨e1, e2⟩⟩

variable {W : WeierstrassCurve ℚ} {E₁ E₂ E₃ : ℤ}

/-- **Soundness of `oddTest`** for the local condition of `Sel⁽²⁾` at an odd prime. -/
theorem oddTest_of_mem_localCond (hp2 : p ≠ 2) (h : IsRoots W (E₁ : ℚ) (E₂ : ℚ) (E₃ : ℚ))
    (h₁₂ : (E₁ : ℚ) ≠ E₂) (h₁₃ : (E₁ : ℚ) ≠ E₃) (h₂₃ : (E₂ : ℚ) ≠ E₃)
    {g : ℤ} (hg : sqT p g = false) (hgp : ¬ (p : ℤ) ∣ g)
    {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : (Additive.ofMul (sqClass (a : ℚ)), Additive.ofMul (sqClass (b : ℚ))) ∈
      Selmer.localCond h h₁₂ h₁₃ h₂₃ (Rat.castHom ℚ_[p])) :
    oddTest p g E₁ E₂ E₃ a b = true := by
  obtain ⟨P, hP⟩ := hd
  have hloc : Selmer.locMap (Rat.castHom ℚ_[p])
      (Additive.ofMul (sqClass (a : ℚ)), Additive.ofMul (sqClass (b : ℚ))) =
      (Additive.ofMul (sqClass (((a : ℤ) : ℚ) : ℚ_[p])),
        Additive.ofMul (sqClass (((b : ℤ) : ℚ) : ℚ_[p]))) := by
    refine Prod.ext ?_ ?_
    · show Additive.ofMul (Selmer.sqMap (Rat.castHom ℚ_[p]) (sqClass (a : ℚ))) = _
      rw [Selmer.sqMap_sqClass]; rfl
    · show Additive.ofMul (Selmer.sqMap (Rat.castHom ℚ_[p]) (sqClass (b : ℚ))) = _
      rw [Selmer.sqMap_sqClass]; rfl
  rw [hloc] at hP
  have d1 : deltaPt (W.map (Rat.castHom ℚ_[p])) (((E₁ : ℤ) : ℚ) : ℚ_[p]) (((E₂ : ℤ) : ℚ) : ℚ_[p]) (((E₃ : ℤ) : ℚ) : ℚ_[p]) P =
      sqClass (((a : ℤ) : ℚ) : ℚ_[p]) := by
    exact congrArg (fun z => Additive.toMul z.1) hP
  have d2 : deltaPt (W.map (Rat.castHom ℚ_[p])) (((E₂ : ℤ) : ℚ) : ℚ_[p]) (((E₁ : ℤ) : ℚ) : ℚ_[p]) (((E₃ : ℤ) : ℚ) : ℚ_[p]) P =
      sqClass (((b : ℤ) : ℚ) : ℚ_[p]) := by
    exact congrArg (fun z => Additive.toMul z.2) hP
  have hR : IsRoots (W.map (Rat.castHom ℚ_[p])) (((E₁ : ℤ) : ℚ) : ℚ_[p]) (((E₂ : ℤ) : ℚ) : ℚ_[p]) (((E₃ : ℤ) : ℚ) : ℚ_[p]) := by
    simpa using h.map (Rat.castHom ℚ_[p])
  have p12 : (((E₁ : ℤ) : ℚ) : ℚ_[p]) ≠ (((E₂ : ℤ) : ℚ) : ℚ_[p]) := fun h' => h₁₂ (by exact_mod_cast h')
  have p13 : (((E₁ : ℤ) : ℚ) : ℚ_[p]) ≠ (((E₃ : ℤ) : ℚ) : ℚ_[p]) := fun h' => h₁₃ (by exact_mod_cast h')
  have p23 : (((E₂ : ℤ) : ℚ) : ℚ_[p]) ≠ (((E₃ : ℤ) : ℚ) : ℚ_[p]) := fun h' => h₂₃ (by exact_mod_cast h')
  have n12 : E₁ - E₂ ≠ 0 := fun h0 => h₁₂ (by exact_mod_cast sub_eq_zero.1 h0)
  have n13 : E₁ - E₃ ≠ 0 := fun h0 => h₁₃ (by exact_mod_cast sub_eq_zero.1 h0)
  have n23 : E₂ - E₃ ≠ 0 := fun h0 => h₂₃ (by exact_mod_cast sub_eq_zero.1 h0)
  have n21 : E₂ - E₁ ≠ 0 := fun h0 => n12 (by linear_combination -h0)
  have n31 : E₃ - E₁ ≠ 0 := fun h0 => n13 (by linear_combination -h0)
  have n32 : E₃ - E₂ ≠ 0 := fun h0 => n23 (by linear_combination -h0)
  have s21 : (split p (E₂ - E₁)).1 = (split p (E₁ - E₂)).1 := by
    rw [show E₂ - E₁ = -(E₁ - E₂) by ring, split_neg n12]
  have s31 : (split p (E₃ - E₁)).1 = (split p (E₁ - E₃)).1 := by
    rw [show E₃ - E₁ = -(E₁ - E₃) by ring, split_neg n13]
  have s32 : (split p (E₃ - E₂)).1 = (split p (E₂ - E₃)).1 := by
    rw [show E₃ - E₂ = -(E₂ - E₃) by ring, split_neg n23]
  have hab : sqClass (((a * b : ℤ) : ℚ) : ℚ_[p]) =
      sqClass (((a : ℤ) : ℚ) : ℚ_[p]) * sqClass (((b : ℤ) : ℚ) : ℚ_[p]) := by
    rw [← mul_cast, sqClass_mul (by exact_mod_cast ha) (by exact_mod_cast hb)]
  have d3 : deltaPt (W.map (Rat.castHom ℚ_[p])) (((E₃ : ℤ) : ℚ) : ℚ_[p]) (((E₁ : ℤ) : ℚ) : ℚ_[p]) (((E₂ : ℤ) : ℚ) : ℚ_[p]) P =
      sqClass (((a * b : ℤ) : ℚ) : ℚ_[p]) := by
    rw [deltaPt_three hR two_ne_zero p12 p13 p23, d1, d2, hab]
  unfold oddTest
  split_ifs with c1 c2
  · have := reps_sound hp2 hR p12 p13 p23 n12 n13 n23 c1.1 c1.2 hg hgp P
    rw [d1, d2] at this
    exact pairTest_of_inReps ha hb this
  · have := reps_sound hp2 hR.swap₂₃ p13 p12 (Ne.symm p23) n13 n12 n32 c2.1 (by rw [s32]; exact c2.2)
      hg hgp P
    rw [deltaPt_swap, d1, d3] at this
    exact pairTest_of_inReps ha (mul_ne_zero ha hb) this
  · have hR' : IsRoots (W.map (Rat.castHom ℚ_[p])) (((E₂ : ℤ) : ℚ) : ℚ_[p]) (((E₃ : ℤ) : ℚ) : ℚ_[p]) (((E₁ : ℤ) : ℚ) : ℚ_[p]) :=
      hR.swap₁₂.swap₂₃
    have t1 : (split p (E₂ - E₁)).1 ≤ (split p (E₂ - E₃)).1 := by rw [s21]; omega
    have t2 : (split p (E₃ - E₁)).1 ≤ (split p (E₂ - E₃)).1 := by rw [s31]; omega
    have := reps_sound hp2 hR' p23 (Ne.symm p12) (Ne.symm p13) n23 n21 n31 t1 t2 hg hgp P
    rw [deltaPt_swap, d2, deltaPt_swap, d3] at this
    exact pairTest_of_inReps hb (mul_ne_zero ha hb) this

end BsdB.OddTest
