import BSDTrackA.RankDescent
import BSDTrackA.RatDescent
import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# The 2-Selmer group of an elliptic curve over `ℚ` with full rational 2-torsion

For `W : y² + a₁xy + a₃y = x³ + ...` whose 2-division polynomial has the three distinct rational
roots `e₁, e₂, e₃`, the complete 2-descent map
`δ : W(F) → (Fˣ/(Fˣ)²)²`, `P ↦ (x(P) - e₁, x(P) - e₂)` (Track A, `descentHom`) exists over every
field `F` of characteristic `≠ 2`.

The **2-Selmer group** is the subgroup of `(ℚˣ/(ℚˣ)²)²` of classes whose image in
`(ℚ_vˣ/(ℚ_vˣ)²)²` lies in the image of the local descent map `δ_v : W(ℚ_v) → (ℚ_vˣ/(ℚ_vˣ)²)²`
for every place `v` of `ℚ` (every prime `p`, and `∞` with `ℚ_∞ = ℝ`).
This is the standard definition `Sel⁽²⁾(E/ℚ) = ker(H¹(ℚ, E[2]) → ∏_v H¹(ℚ_v, E)[2])`, written with
the Kummer isomorphism `H¹(F, E[2]) ≅ (Fˣ/(Fˣ)²)²` for full 2-torsion; no simplification of the
local conditions is made.

Main results:
* `range_le_selmer2`: the global descent image lies in the Selmer group.
* `two_pow_rank_add_two_le`: `2 ^ (rank W(ℚ) + 2) ≤ #Sel⁽²⁾`, valid for every rank.
* `mem_localCond_real_iff`: the condition at `∞` is `a > 0` when `e₁` is the smallest root.
-/

open WeierstrassCurve WeierstrassCurve.Affine BSDTrackA

namespace BsdB.Selmer

noncomputable instance instDecidableEqPadic (p : ℕ) [Fact p.Prime] : DecidableEq ℚ_[p] :=
  Classical.decEq _

/-! ### Functoriality of square classes -/

section SqClassMap

variable {F L : Type*} [Field F] [Field L]

/-- The map `Fˣ/(Fˣ)² → Lˣ/(Lˣ)²` induced by a field homomorphism. -/
noncomputable def sqMap (f : F →+* L) : SqClass F →* SqClass L :=
  QuotientGroup.map _ _ (Units.map f.toMonoidHom) (by
    rintro _ ⟨u, rfl⟩
    exact ⟨Units.map f.toMonoidHom u, by simp⟩)

lemma sqMap_mk (f : F →+* L) (u : Fˣ) :
    sqMap f (SqClass.mk u) = SqClass.mk (Units.map f.toMonoidHom u) :=
  QuotientGroup.map_mk' _ _ _ _ u

lemma sqMap_sqClass (f : F →+* L) (a : F) : sqMap f (sqClass a) = sqClass (f a) := by
  by_cases ha : a = 0
  · simp [ha]
  have hfa : f a ≠ 0 := (map_ne_zero f).2 ha
  rw [sqClass_of_ne ha, sqClass_of_ne hfa, sqMap_mk]
  congr 1
  ext; simp

lemma delta_map (f : F →+* L) (e e' e'' x : F) :
    delta (f e) (f e') (f e'') (f x) = sqMap f (delta e e' e'' x) := by
  by_cases hx : x = e
  · rw [hx, delta_self, delta_self, sqMap_sqClass]; simp
  · have hfx : f x ≠ f e := fun h => hx (f.injective h)
    rw [delta_of_ne hx, delta_of_ne hfx, sqMap_sqClass, map_sub]

end SqClassMap

/-! ### Base change of the curve and of the descent map -/

section BaseChange

variable {L : Type*} [Field L] [CharZero L] [DecidableEq L]
variable {W : WeierstrassCurve ℚ} {e₁ e₂ e₃ : ℚ}

omit [DecidableEq L] in
lemma _root_.BSDTrackA.IsRoots.map (h : IsRoots W e₁ e₂ e₃) (f : ℚ →+* L) :
    IsRoots (W.map f) (f e₁) (f e₂) (f e₃) where
  hb₂ := by rw [map_b₂, h.hb₂]; simp
  hb₄ := by rw [map_b₄, h.hb₄]; simp
  hb₆ := by rw [map_b₆, h.hb₆]; simp

/-- The image of a rational point in `W(L)`. -/
noncomputable def ptMap (f : ℚ →+* L) : W.toAffine.Point → (W.map f).toAffine.Point
  | .zero => .zero
  | .some x y hxy => .some (f x) (f y) ((W.toAffine.map_nonsingular f.injective x y).2 hxy)

/-- The localisation map `(ℚˣ/(ℚˣ)²)² → (Lˣ/(Lˣ)²)²`. -/
noncomputable def locMap (f : ℚ →+* L) :
    Additive (SqClass ℚ) × Additive (SqClass ℚ) →+ Additive (SqClass L) × Additive (SqClass L) :=
  (MonoidHom.toAdditive (sqMap f)).prodMap (MonoidHom.toAdditive (sqMap f))

variable (h : IsRoots W e₁ e₂ e₃) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)

/-- The local descent map over `L`. -/
noncomputable def descentL (f : ℚ →+* L) :
    (W.map f).toAffine.Point →+ Additive (SqClass L) × Additive (SqClass L) :=
  descentHom (W.map f) (f e₁) (f e₂) (f e₃) (h.map f) two_ne_zero
    (fun h' => h₁₂ (f.injective h')) (fun h' => h₁₃ (f.injective h'))
    (fun h' => h₂₃ (f.injective h'))

lemma descentL_ptMap (f : ℚ →+* L) (P : W.toAffine.Point) :
    descentL h h₁₂ h₁₃ h₂₃ f (ptMap f P) =
      locMap f (descentHom W e₁ e₂ e₃ h two_ne_zero h₁₂ h₁₃ h₂₃ P) := by
  apply Prod.ext
  · show Additive.ofMul (deltaPt (W.map f) (f e₁) (f e₂) (f e₃) (ptMap f P)) =
      Additive.ofMul (sqMap f (deltaPt W e₁ e₂ e₃ P))
    congr 1
    rcases P with _ | ⟨x, y, hxy⟩
    · exact (map_one (sqMap f)).symm
    · exact delta_map f _ _ _ _
  · show Additive.ofMul (deltaPt (W.map f) (f e₂) (f e₁) (f e₃) (ptMap f P)) =
      Additive.ofMul (sqMap f (deltaPt W e₂ e₁ e₃ P))
    congr 1
    rcases P with _ | ⟨x, y, hxy⟩
    · exact (map_one (sqMap f)).symm
    · exact delta_map f _ _ _ _

/-- The local condition at the place corresponding to `f : ℚ →+* L`. -/
noncomputable def localCond (f : ℚ →+* L) :
    AddSubgroup (Additive (SqClass ℚ) × Additive (SqClass ℚ)) :=
  (AddMonoidHom.range (G := (W.map f).toAffine.Point) (descentL h h₁₂ h₁₃ h₂₃ f)).comap (locMap f)

lemma range_le_localCond (f : ℚ →+* L) :
    (descentHom W e₁ e₂ e₃ h two_ne_zero h₁₂ h₁₃ h₂₃).range ≤ localCond h h₁₂ h₁₃ h₂₃ f := by
  rintro _ ⟨P, rfl⟩
  exact ⟨ptMap f P, descentL_ptMap h h₁₂ h₁₃ h₂₃ f P⟩

end BaseChange

/-! ### The Selmer group -/

variable {W : WeierstrassCurve ℚ} {e₁ e₂ e₃ : ℚ}
  (h : IsRoots W e₁ e₂ e₃) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)

/-- **The 2-Selmer group** `Sel⁽²⁾(W/ℚ) ⊆ (ℚˣ/(ℚˣ)²)²`: classes that are locally in the image
of the descent map at every prime `p` (over `ℚ_[p]`) and at the real place (over `ℝ`). -/
noncomputable def selmer2 : AddSubgroup (Additive (SqClass ℚ) × Additive (SqClass ℚ)) :=
  (⨅ p : {p : ℕ // p.Prime},
      haveI := Fact.mk p.2; localCond h h₁₂ h₁₃ h₂₃ (Rat.castHom ℚ_[p])) ⊓
    localCond h h₁₂ h₁₃ h₂₃ (Rat.castHom ℝ)

lemma mem_selmer2 {d : Additive (SqClass ℚ) × Additive (SqClass ℚ)} :
    d ∈ selmer2 h h₁₂ h₁₃ h₂₃ ↔
      (∀ (p : ℕ) (hp : p.Prime), haveI := Fact.mk hp;
        d ∈ localCond h h₁₂ h₁₃ h₂₃ (Rat.castHom ℚ_[p])) ∧
      d ∈ localCond h h₁₂ h₁₃ h₂₃ (Rat.castHom ℝ) := by
  simp only [selmer2, AddSubgroup.mem_inf, AddSubgroup.mem_iInf, Subtype.forall]

/-- Rational points give Selmer elements. -/
theorem range_le_selmer2 :
    (descentHom W e₁ e₂ e₃ h two_ne_zero h₁₂ h₁₃ h₂₃).range ≤ selmer2 h h₁₂ h₁₃ h₂₃ := by
  intro d hd
  rw [mem_selmer2]
  exact ⟨fun p hp => range_le_localCond h h₁₂ h₁₃ h₂₃ _ hd,
    range_le_localCond h h₁₂ h₁₃ h₂₃ _ hd⟩


/-! ### `p`-adic valuations of `x - e` on `W(ℚ_p)` -/

section Padic

variable {p : ℕ} [hp : Fact p.Prime]

lemma val_neg (x : ℚ_[p]) : (-x).valuation = x.valuation := by
  by_cases hx : x = 0
  · simp [hx]
  have h1 := Padic.norm_eq_zpow_neg_valuation (neg_ne_zero.2 hx)
  rw [norm_neg, Padic.norm_eq_zpow_neg_valuation hx] at h1
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have := zpow_right_injective₀ (by positivity : (0 : ℝ) < p) hp1.ne' h1
  omega

lemma val_add_eq_of_lt {x y : ℚ_[p]} (hxy : x + y ≠ 0) (hx : x ≠ 0) (_hy : y ≠ 0)
    (hlt : x.valuation < y.valuation) : (x + y).valuation = x.valuation := by
  have h1 := Padic.le_valuation_add hxy
  have h2 : x = (x + y) + (-y) := by ring
  have h3 := Padic.le_valuation_add (x := x + y) (y := -y) (by rw [← h2]; exact hx)
  rw [← h2, val_neg] at h3
  omega

/-- The key valuation computation over `ℚ_p`: if `y² = (x-e)(x-e')(x-e'')` with `e, e', e''`
integral and `e - e'`, `e - e''` units, then `v(x - e)` is even. -/
lemma even_val_sub {e e' e'' x y : ℚ_[p]}
    (hy : y ^ 2 = (x - e) * (x - e') * (x - e'')) (hx : x ≠ e)
    (he : 0 ≤ e.valuation) (he' : 0 ≤ e'.valuation) (he'' : 0 ≤ e''.valuation)
    (h₁ : (e - e').valuation = 0) (h₂ : (e - e'').valuation = 0)
    (hne' : e ≠ e') (hne'' : e ≠ e'') :
    Even (x - e).valuation := by
  have ha : x - e ≠ 0 := sub_ne_zero.2 hx
  by_cases hb : x - e' = 0
  · have : x - e = -(e - e') := by linear_combination hb
    rw [this, val_neg, h₁]; exact ⟨0, rfl⟩
  by_cases hc : x - e'' = 0
  · have : x - e = -(e - e'') := by linear_combination hc
    rw [this, val_neg, h₂]; exact ⟨0, rfl⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    have : (x - e) * (x - e') * (x - e'') = 0 := by rw [← hy]; ring
    simp_all
  have hv := congrArg Padic.valuation hy
  rw [Padic.valuation_pow, Padic.valuation_mul (mul_ne_zero ha hb) hc,
    Padic.valuation_mul ha hb] at hv
  push_cast at hv
  rcases lt_trichotomy (x - e).valuation 0 with hneg | hzero | hpos
  · have hx0 : x ≠ 0 := by
      rintro rfl
      rw [zero_sub, val_neg] at hneg
      omega
    have hvx : x.valuation = (x - e).valuation := by
      by_cases he0 : e = 0
      · rw [he0, sub_zero]
      have : x = (x - e) + e := by ring
      conv_lhs => rw [this]
      exact val_add_eq_of_lt (by rwa [← this]) ha he0 (by omega)
    have key : ∀ f : ℚ_[p], 0 ≤ f.valuation → x - f ≠ 0 → (x - f).valuation = x.valuation := by
      intro f hf hxf
      by_cases hf0 : f = 0
      · rw [hf0, sub_zero]
      rw [sub_eq_add_neg]
      refine val_add_eq_of_lt (by rwa [← sub_eq_add_neg]) hx0 (neg_ne_zero.2 hf0) ?_
      rw [val_neg]; omega
    rw [key e' he' hb, key e'' he'' hc, hvx] at hv
    exact ⟨y.valuation - (x - e).valuation, by omega⟩
  · rw [hzero]; exact ⟨0, rfl⟩
  · have key : ∀ f : ℚ_[p], (e - f).valuation = 0 → e ≠ f → x - f ≠ 0 →
        (x - f).valuation = 0 := by
      intro f hf hef hxf
      have : x - f = (e - f) + (x - e) := by ring
      rw [this, val_add_eq_of_lt (by rwa [← this]) (sub_ne_zero.2 hef) ha (by omega), hf]
    rw [key e' h₁ hne' hb, key e'' h₂ hne'' hc] at hv
    exact ⟨y.valuation, by omega⟩

/-- A rational number whose class becomes, in `ℚ_p`, the class of an element of even valuation,
has even `p`-adic valuation. -/
lemma even_padicValRat_of_sqMap {q : ℚ} (hq : q ≠ 0) {u : ℚ_[p]} (hu : u ≠ 0)
    (hev : Even u.valuation) (h : sqMap (Rat.castHom ℚ_[p]) (sqClass q) = sqClass u) :
    Even (padicValRat p q) := by
  rw [sqMap_sqClass] at h
  have hq' : ((q : ℚ_[p])) ≠ 0 := by exact_mod_cast hq
  simp only [Rat.coe_castHom] at h
  have h2 : sqClass ((q : ℚ_[p]) * u) = 1 := by
    rw [sqClass_mul hq' hu, h, SqClass.mul_self]
  obtain ⟨r, hr⟩ := (sqClass_eq_one_iff (mul_ne_zero hq' hu)).1 h2
  have hr0 : r ≠ 0 := by
    rintro rfl; exact mul_ne_zero hq' hu (by rw [← hr]; ring)
  have hv := congrArg Padic.valuation hr
  rw [Padic.valuation_pow, Padic.valuation_mul hq' hu, Padic.valuation_ratCast] at hv
  obtain ⟨k, hk⟩ := hev
  exact ⟨r.valuation - k, by push_cast at hv; omega⟩

end Padic

/-! ### Finiteness of the Selmer group -/

section Finite

variable {W : WeierstrassCurve ℚ}

lemma val_ratCast_nonneg {p : ℕ} [Fact p.Prime] {q : ℚ} (h : ¬ p ∣ q.den) :
    0 ≤ ((q : ℚ_[p])).valuation := by
  rw [Padic.valuation_ratCast]; exact padicValRat_nonneg_of_not_dvd_den h

lemma val_ratCast_eq_zero {p : ℕ} [Fact p.Prime] {q : ℚ} (h₁ : ¬ p ∣ q.num.natAbs)
    (h₂ : ¬ p ∣ q.den) : ((q : ℚ_[p])).valuation = 0 := by
  rw [Padic.valuation_ratCast]; exact padicValRat_eq_zero_of_not_dvd h₁ h₂

/-- At a prime `p ∤ badNat e e' e''`, every local descent value `δ_e(P)`, `P ∈ W(ℚ_p)`, that comes
from a rational class `[q]` forces `v_p(q)` to be even. -/
lemma even_of_deltaPt_eq {p : ℕ} [Fact p.Prime] {e e' e'' : ℚ} (h : IsRoots W e e' e'')
    (hne' : e ≠ e') (hne'' : e ≠ e'') (hpS : ¬ p ∣ badNat e e' e'') {q : ℚ} (hq : q ≠ 0)
    (P : (W.map (Rat.castHom ℚ_[p])).toAffine.Point)
    (hP : deltaPt (W.map (Rat.castHom ℚ_[p])) (e : ℚ_[p]) (e' : ℚ_[p]) (e'' : ℚ_[p]) P =
      sqMap (Rat.castHom ℚ_[p]) (sqClass q)) :
    Even (padicValRat p q) := by
  have hd := fun (a : ℕ) (ha : a ∣ badNat e e' e'') => fun (hpa : p ∣ a) => hpS (hpa.trans ha)
  unfold badNat at hd
  have hden : ¬ p ∣ e.den := hd _ (by apply_rules [Dvd.dvd.mul_right, dvd_refl])
  have hden' : ¬ p ∣ e'.den := hd _ (by
    apply Dvd.dvd.mul_right; apply Dvd.dvd.mul_right; apply Dvd.dvd.mul_right
    apply Dvd.dvd.mul_right; apply Dvd.dvd.mul_right; exact dvd_mul_left _ _)
  have hden'' : ¬ p ∣ e''.den := hd _ (by
    apply Dvd.dvd.mul_right; apply Dvd.dvd.mul_right; apply Dvd.dvd.mul_right
    apply Dvd.dvd.mul_right; exact dvd_mul_left _ _)
  have hn1 : ¬ p ∣ (e - e').num.natAbs := hd _ (by
    apply Dvd.dvd.mul_right; apply Dvd.dvd.mul_right; apply Dvd.dvd.mul_right
    exact dvd_mul_left _ _)
  have hd1 : ¬ p ∣ (e - e').den := hd _ (by
    apply Dvd.dvd.mul_right; apply Dvd.dvd.mul_right; exact dvd_mul_left _ _)
  have hn2 : ¬ p ∣ (e - e'').num.natAbs := hd _ (by apply Dvd.dvd.mul_right; exact dvd_mul_left _ _)
  have hd2 : ¬ p ∣ (e - e'').den := hd _ (dvd_mul_left _ _)
  have v1 : ((e : ℚ_[p]) - e').valuation = 0 := by
    rw [← Rat.cast_sub]; exact val_ratCast_eq_zero hn1 hd1
  have v2 : ((e : ℚ_[p]) - e'').valuation = 0 := by
    rw [← Rat.cast_sub]; exact val_ratCast_eq_zero hn2 hd2
  have hne'p : (e : ℚ_[p]) ≠ e' := by exact_mod_cast hne'
  have hne''p : (e : ℚ_[p]) ≠ e'' := by exact_mod_cast hne''
  rcases P with _ | ⟨x, y, hxy⟩
  · refine even_padicValRat_of_sqMap hq one_ne_zero (by rw [Padic.valuation_one]; exact ⟨0, rfl⟩) ?_
    rw [← hP]
    have h1 : sqClass (1 : ℚ_[p]) = 1 := by simpa using sqClass_sq (1 : ℚ_[p])
    rw [h1]; rfl
  rw [deltaPt_some] at hP
  by_cases hx : x = (e : ℚ_[p])
  · rw [hx, delta_self] at hP
    have hu : ((e : ℚ_[p]) - e') * (e - e'') ≠ 0 :=
      mul_ne_zero (sub_ne_zero.2 hne'p) (sub_ne_zero.2 hne''p)
    refine even_padicValRat_of_sqMap hq hu ?_ hP.symm
    rw [Padic.valuation_mul (sub_ne_zero.2 hne'p) (sub_ne_zero.2 hne''p), v1, v2]
    exact ⟨0, rfl⟩
  rw [delta_of_ne hx] at hP
  have hR := (h.map (Rat.castHom ℚ_[p]))
  have heq₀ := (hR.equation_iff two_ne_zero x y).1 hxy.1
  have heq : ((2 * y + (W.map (Rat.castHom ℚ_[p])).a₁ * x + (W.map (Rat.castHom ℚ_[p])).a₃) / 2) ^ 2 =
      (x - (Rat.castHom ℚ_[p]) e) * (x - (Rat.castHom ℚ_[p]) e') * (x - (Rat.castHom ℚ_[p]) e'') := by
    rw [div_pow, heq₀]; field_simp; ring
  simp only [Rat.coe_castHom] at heq
  refine even_padicValRat_of_sqMap hq (sub_ne_zero.2 hx) ?_ hP.symm
  exact even_val_sub heq hx (val_ratCast_nonneg hden) (val_ratCast_nonneg hden')
    (val_ratCast_nonneg hden'') v1 v2 hne'p hne''p

/-- The finite set of square classes `[d]`, `|d| ≤ M`, `M = ∏_{p ∣ badNat} p`. -/
noncomputable def boundedClasses (e e' e'' : ℚ) : Set (SqClass ℚ) :=
  (fun d : ℤ => sqClass (d : ℚ)) ''
    (Finset.Icc (-(∏ p ∈ (badNat e e' e'').primeFactors.filter Nat.Prime, p : ℕ) : ℤ)
      (∏ p ∈ (badNat e e' e'').primeFactors.filter Nat.Prime, p : ℕ) : Set ℤ)

lemma boundedClasses_finite (e e' e'' : ℚ) : (boundedClasses e e' e'').Finite :=
  (Finset.finite_toSet _).image _

lemma mem_boundedClasses {e e' e'' : ℚ} (hne' : e ≠ e') (hne'' : e ≠ e'') (a : SqClass ℚ)
    (ha : ∀ q : ℚ, q ≠ 0 → sqClass q = a → ∀ p : ℕ, (hp : p.Prime) → ¬ p ∣ badNat e e' e'' →
      have := Fact.mk hp; Even (padicValRat p q)) :
    a ∈ boundedClasses e e' e'' := by
  obtain ⟨u, rfl⟩ := SqClass.mk_surjective a
  have hu : (u : ℚ) ≠ 0 := u.ne_zero
  have hsq : sqClass (u : ℚ) = SqClass.mk u := by rw [sqClass_of_ne hu]; congr 1; ext; simp
  obtain ⟨d, hd, hdq⟩ := sqClass_mem_of_even (badNat e e' e'').primeFactors hu (fun p hp hpS => by
    refine ha _ hu hsq p hp ?_
    intro hdvd
    exact hpS (Nat.mem_primeFactors.2 ⟨hp, hdvd, badNat_ne_zero hne' hne''⟩))
  exact ⟨d, hd, by rw [← hsq, hdq]⟩

variable {e₁ e₂ e₃ : ℚ} (h : IsRoots W e₁ e₂ e₃) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)

lemma selmer2_subset :
    (selmer2 h h₁₂ h₁₃ h₂₃ : Set (Additive (SqClass ℚ) × Additive (SqClass ℚ))) ⊆
      (Additive.ofMul '' boundedClasses e₁ e₂ e₃) ×ˢ (Additive.ofMul '' boundedClasses e₂ e₁ e₃) := by
  rintro ⟨a, b⟩ hd
  have hloc := ((mem_selmer2 h h₁₂ h₁₃ h₂₃).1 hd).1
  refine ⟨⟨a.toMul, ?_, rfl⟩, ⟨b.toMul, ?_, rfl⟩⟩
  · refine mem_boundedClasses h₁₂ h₁₃ _ (fun q hq hqa p hp hpS => ?_)
    have := Fact.mk hp
    obtain ⟨P, hP⟩ := hloc p hp
    have h1 : deltaPt (W.map (Rat.castHom ℚ_[p])) ((Rat.castHom ℚ_[p]) e₁) ((Rat.castHom ℚ_[p]) e₂) ((Rat.castHom ℚ_[p]) e₃) P = sqMap (Rat.castHom ℚ_[p]) (Additive.toMul a) := congrArg (fun z => Additive.toMul z.1) hP
    rw [← hqa] at h1
    exact even_of_deltaPt_eq h h₁₂ h₁₃ hpS hq P h1
  · refine mem_boundedClasses (Ne.symm h₁₂) h₂₃ _ (fun q hq hqa p hp hpS => ?_)
    have := Fact.mk hp
    obtain ⟨P, hP⟩ := hloc p hp
    have h1 : deltaPt (W.map (Rat.castHom ℚ_[p])) ((Rat.castHom ℚ_[p]) e₂) ((Rat.castHom ℚ_[p]) e₁) ((Rat.castHom ℚ_[p]) e₃) P = sqMap (Rat.castHom ℚ_[p]) (Additive.toMul b) := congrArg (fun z => Additive.toMul z.2) hP
    rw [← hqa] at h1
    exact even_of_deltaPt_eq h.swap₁₂ (Ne.symm h₁₂) h₂₃ hpS hq P h1

/-- The 2-Selmer group is finite. -/
theorem selmer2_finite :
    ((selmer2 h h₁₂ h₁₃ h₂₃ : Set (Additive (SqClass ℚ) × Additive (SqClass ℚ)))).Finite :=
  (((boundedClasses_finite _ _ _).image _).prod ((boundedClasses_finite _ _ _).image _)).subset
    (selmer2_subset h h₁₂ h₁₃ h₂₃)

/-- **Rank bound by the 2-Selmer group, for every rank**:
`2 ^ (rank W(ℚ) + 2) ≤ #Sel⁽²⁾(W/ℚ)`, i.e. `rank W(ℚ) ≤ dim_{𝔽₂} Sel⁽²⁾(W/ℚ) - 2`. -/
theorem two_pow_rank_add_two_le :
    2 ^ (Module.finrank ℤ W.toAffine.Point + 2) ≤ Nat.card (selmer2 h h₁₂ h₁₃ h₂₃) := by
  rw [two_pow_rank_add_two h h₁₂ h₁₃ h₂₃]
  have hfin := selmer2_finite h h₁₂ h₁₃ h₂₃
  have := hfin.to_subtype
  exact Nat.card_mono hfin (range_le_selmer2 h h₁₂ h₁₃ h₂₃)

/-- **Exact 2-descent formula, for every rank**: with `Ш[2]` measured as the index of the
global descent image in the Selmer group,
`2 ^ (rank W(ℚ) + 2) · [Sel⁽²⁾ : δ(W(ℚ))] = #Sel⁽²⁾`.
(The index is `#Ш(W/ℚ)[2]`; nothing about `Ш` is assumed.) -/
theorem two_pow_rank_add_two_mul_index :
    2 ^ (Module.finrank ℤ W.toAffine.Point + 2) *
        ((descentHom W e₁ e₂ e₃ h two_ne_zero h₁₂ h₁₃ h₂₃).range.addSubgroupOf
          (selmer2 h h₁₂ h₁₃ h₂₃)).index =
      Nat.card (selmer2 h h₁₂ h₁₃ h₂₃) := by
  rw [two_pow_rank_add_two h h₁₂ h₁₃ h₂₃, ← AddSubgroup.card_mul_index
    ((descentHom W e₁ e₂ e₃ h two_ne_zero h₁₂ h₁₃ h₂₃).range.addSubgroupOf
      (selmer2 h h₁₂ h₁₃ h₂₃))]
  congr 1
  exact (Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe
    (range_le_selmer2 h h₁₂ h₁₃ h₂₃)).toEquiv).symm

/-- If `Ш(W/ℚ)[2] = 0` (the descent image is all of `Sel⁽²⁾`), the rank is read off the Selmer
group exactly. -/
theorem rank_eq_of_selmer2_eq (hS : (descentHom W e₁ e₂ e₃ h two_ne_zero h₁₂ h₁₃ h₂₃).range =
      selmer2 h h₁₂ h₁₃ h₂₃) :
    2 ^ (Module.finrank ℤ W.toAffine.Point + 2) = Nat.card (selmer2 h h₁₂ h₁₃ h₂₃) := by
  rw [two_pow_rank_add_two h h₁₂ h₁₃ h₂₃, hS]

end Finite


/-! ### The real place -/

section Real

lemma sqClass_real_of_pos {a : ℝ} (ha : 0 < a) : sqClass a = 1 :=
  (sqClass_eq_one_iff ha.ne').2 ⟨Real.sqrt a, Real.sq_sqrt ha.le⟩

lemma sqClass_real_of_neg {a : ℝ} (ha : a < 0) : sqClass a = sqClass (-1 : ℝ) :=
  sqClass_eq_of_mul_eq_sq ha.ne (by norm_num) (c := Real.sqrt (-a))
    (by rw [Real.sq_sqrt (by linarith)]; ring)

lemma sqClass_real_cases (c : SqClass ℝ) : c = 1 ∨ c = sqClass (-1 : ℝ) := by
  obtain ⟨u, rfl⟩ := SqClass.mk_surjective c
  have hu : (u : ℝ) ≠ 0 := u.ne_zero
  have hsq : sqClass (u : ℝ) = SqClass.mk u := by rw [sqClass_of_ne hu]; congr 1; ext; simp
  rw [← hsq]
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · exact Or.inr (sqClass_real_of_neg hneg)
  · exact Or.inl (sqClass_real_of_pos hpos)

/-- On real points, when `e₁` is the smallest root, `δ_{e₁}` is trivial. -/
lemma deltaPt_real_eq_one {W : WeierstrassCurve ℚ} {e₁ e₂ e₃ : ℚ} (h : IsRoots W e₁ e₂ e₃)
    (h1 : e₁ < e₂) (h2 : e₁ < e₃)
    (P : (W.map (Rat.castHom ℝ)).toAffine.Point) :
    deltaPt (W.map (Rat.castHom ℝ)) ((Rat.castHom ℝ) e₁) ((Rat.castHom ℝ) e₂)
      ((Rat.castHom ℝ) e₃) P = 1 := by
  have h1' : (Rat.castHom ℝ) e₁ < (Rat.castHom ℝ) e₂ := by simp only [Rat.coe_castHom]; exact_mod_cast h1
  have h2' : (Rat.castHom ℝ) e₁ < (Rat.castHom ℝ) e₃ := by simp only [Rat.coe_castHom]; exact_mod_cast h2
  rcases P with _ | ⟨x, y, hxy⟩
  · exact deltaPt_zero
  rw [deltaPt_some]
  by_cases hx : x = (Rat.castHom ℝ) e₁
  · rw [hx, delta_self]
    exact sqClass_real_of_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith))
  rw [delta_of_ne hx]
  have hR := (h.map (Rat.castHom ℝ))
  have h2R : (2 : ℝ) ≠ 0 := by norm_num
  have heq₀ := (IsRoots.equation_iff hR h2R x y).1 hxy.1
  refine sqClass_real_of_pos ?_
  by_contra hle
  replace hle := not_lt.1 hle
  have hlt : x < (Rat.castHom ℝ) e₁ := lt_of_le_of_ne (by linarith) hx
  have hneg : (x - (Rat.castHom ℝ) e₁) * (x - (Rat.castHom ℝ) e₂) * (x - (Rat.castHom ℝ) e₃) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)
  have hz := sq_nonneg (2 * y + (W.map (Rat.castHom ℝ)).a₁ * x + (W.map (Rat.castHom ℝ)).a₃)
  rw [heq₀] at hz
  linarith

variable {W : WeierstrassCurve ℚ} {e₁ e₂ e₃ : ℚ}
  (h : IsRoots W e₁ e₂ e₃) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)

/-- **The local condition at `∞`**: if `e₁` is the smallest root, a class `(a, b)` is locally
in the image at `ℝ` iff `a > 0` (i.e. its image in `ℝˣ/(ℝˣ)²` is trivial); `b` is unrestricted. -/
theorem mem_localCond_real_iff (h1 : e₁ < e₂) (h2 : e₁ < e₃)
    (d : Additive (SqClass ℚ) × Additive (SqClass ℚ)) :
    d ∈ localCond h h₁₂ h₁₃ h₂₃ (Rat.castHom ℝ) ↔
      sqMap (Rat.castHom ℝ) (Additive.toMul d.1) = 1 := by
  constructor
  · rintro ⟨P, hP⟩
    have h1P : deltaPt (W.map (Rat.castHom ℝ)) ((Rat.castHom ℝ) e₁) ((Rat.castHom ℝ) e₂)
        ((Rat.castHom ℝ) e₃) P = sqMap (Rat.castHom ℝ) (Additive.toMul d.1) :=
      congrArg (fun z => Additive.toMul z.1) hP
    rw [← h1P, deltaPt_real_eq_one h h1 h2]
  · intro hd
    rcases sqClass_real_cases (sqMap (Rat.castHom ℝ) (Additive.toMul d.2)) with hb | hb
    · refine ⟨0, ?_⟩
      apply Prod.ext
      · show Additive.ofMul (1 : SqClass ℝ) = Additive.ofMul (sqMap (Rat.castHom ℝ) (Additive.toMul d.1))
        rw [hd]
      · show Additive.ofMul (1 : SqClass ℝ) = Additive.ofMul (sqMap (Rat.castHom ℝ) (Additive.toMul d.2))
        rw [hb]
    · have hR := h.map (Rat.castHom ℝ)
      have n12 : (Rat.castHom ℝ) e₁ ≠ (Rat.castHom ℝ) e₂ := fun h' => h₁₂ ((Rat.castHom ℝ).injective h')
      have n13 : (Rat.castHom ℝ) e₁ ≠ (Rat.castHom ℝ) e₃ := fun h' => h₁₃ ((Rat.castHom ℝ).injective h')
      have n23 : (Rat.castHom ℝ) e₂ ≠ (Rat.castHom ℝ) e₃ := fun h' => h₂₃ ((Rat.castHom ℝ).injective h')
      refine ⟨twoTorsionPt hR two_ne_zero n12 n13 n23 _ (Or.inl rfl), ?_⟩
      apply Prod.ext
      · show Additive.ofMul (deltaPt (W.map (Rat.castHom ℝ)) ((Rat.castHom ℝ) e₁) ((Rat.castHom ℝ) e₂)
          ((Rat.castHom ℝ) e₃) (twoTorsionPt hR two_ne_zero n12 n13 n23 _ (Or.inl rfl))) =
          Additive.ofMul (sqMap (Rat.castHom ℝ) (Additive.toMul d.1))
        rw [deltaPt_real_eq_one h h1 h2, hd]
      · show Additive.ofMul (deltaPt (W.map (Rat.castHom ℝ)) ((Rat.castHom ℝ) e₂) ((Rat.castHom ℝ) e₁)
          ((Rat.castHom ℝ) e₃) (twoTorsionPt hR two_ne_zero n12 n13 n23 _ (Or.inl rfl))) =
          Additive.ofMul (sqMap (Rat.castHom ℝ) (Additive.toMul d.2))
        rw [hb, twoTorsionPt, deltaPt_some, delta_of_ne n12]
        congr 1
        refine sqClass_real_of_neg ?_
        simp only [Rat.coe_castHom]
        have : ((e₁ : ℝ)) < e₂ := by exact_mod_cast h1
        linarith

end Real

end BsdB.Selmer
