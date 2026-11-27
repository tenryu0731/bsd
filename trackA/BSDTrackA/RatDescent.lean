import BSDTrackA.TwoDescent
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Height.EllipticCurve
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Northcott
import Mathlib.GroupTheory.Descent

/-!
# Mordell–Weil over `ℚ` for curves with full rational 2-torsion

For `W : y² = (x - e₁)(x - e₂)(x - e₃)` over `ℚ` with distinct `eᵢ ∈ ℚ`:
* the image of each local descent map `δₑ` is finite (`finite_range_deltaPt`), by a `p`-adic
  valuation argument;
* hence `W(ℚ) / 2W(ℚ)` is finite (weak Mordell–Weil, `finiteIndex_two`);
* combined with the naive height (already in Mathlib), `W(ℚ)` is finitely generated
  (`mordellWeil`).
-/

open WeierstrassCurve WeierstrassCurve.Affine

namespace BSDTrackA

/-! ### `p`-adic valuations -/

lemma padicValRat_nonneg_of_not_dvd_den {p : ℕ} [hp : Fact p.Prime] {q : ℚ}
    (h : ¬ p ∣ q.den) : 0 ≤ padicValRat p q := by
  rw [padicValRat, multiplicity_eq_zero_of_not_dvd h]
  simp

lemma padicValRat_eq_zero_of_not_dvd {p : ℕ} [hp : Fact p.Prime] {q : ℚ}
    (h₁ : ¬ p ∣ q.num.natAbs) (h₂ : ¬ p ∣ q.den) : padicValRat p q = 0 := by
  rw [padicValRat, multiplicity_eq_zero_of_not_dvd h₂, padicValInt,
    multiplicity_eq_zero_of_not_dvd h₁]
  simp

/-- The key valuation computation: if `y² = (x-e)(x-e')(x-e'')` and `p` is a prime of good
behaviour for the roots, then `v_p(x - e)` is even. -/
lemma even_padicValRat_sub {p : ℕ} [hp : Fact p.Prime] {e e' e'' x y : ℚ}
    (hy : y ^ 2 = (x - e) * (x - e') * (x - e'')) (hx : x ≠ e)
    (he : 0 ≤ padicValRat p e) (he' : 0 ≤ padicValRat p e') (he'' : 0 ≤ padicValRat p e'')
    (h₁ : padicValRat p (e - e') = 0) (h₂ : padicValRat p (e - e'') = 0)
    (hne' : e ≠ e') (hne'' : e ≠ e'') :
    Even (padicValRat p (x - e)) := by
  have ha : x - e ≠ 0 := sub_ne_zero.2 hx
  by_cases hb : x - e' = 0
  · have : x - e = -(e - e') := by linear_combination hb
    rw [this, padicValRat.neg, h₁]; exact ⟨0, rfl⟩
  by_cases hc : x - e'' = 0
  · have : x - e = -(e - e'') := by linear_combination hc
    rw [this, padicValRat.neg, h₂]; exact ⟨0, rfl⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    have : (x - e) * (x - e') * (x - e'') = 0 := by rw [← hy]; ring
    simp_all
  have hv := congrArg (padicValRat p) hy
  rw [padicValRat.pow, padicValRat.mul (mul_ne_zero ha hb) hc, padicValRat.mul ha hb] at hv
  push_cast at hv
  rcases lt_trichotomy (padicValRat p (x - e)) 0 with hneg | hzero | hpos
  · -- `x` has a pole at `p`; then all three valuations agree.
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [zero_sub, padicValRat.neg] at hneg
      omega
    have hvx : padicValRat p x = padicValRat p (x - e) := by
      by_cases he0 : e = 0
      · rw [he0, sub_zero]
      have : x = (x - e) + e := by ring
      conv_lhs => rw [this]
      exact padicValRat.add_eq_of_lt (by rwa [← this]) ha he0 (by omega)
    have key : ∀ f : ℚ, 0 ≤ padicValRat p f → x - f ≠ 0 →
        padicValRat p (x - f) = padicValRat p x := by
      intro f hf hxf
      by_cases hf0 : f = 0
      · rw [hf0, sub_zero]
      rw [sub_eq_add_neg]
      refine padicValRat.add_eq_of_lt (by rwa [← sub_eq_add_neg]) hx0 (neg_ne_zero.2 hf0) ?_
      rw [padicValRat.neg]; omega
    rw [key e' he' hb, key e'' he'' hc, hvx] at hv
    exact ⟨padicValRat p y - padicValRat p (x - e), by omega⟩
  · rw [hzero]; exact ⟨0, rfl⟩
  · -- `x ≡ e` modulo `p`; then `x - e'` and `x - e''` are `p`-adic units.
    have key : ∀ f : ℚ, padicValRat p (e - f) = 0 → e ≠ f → x - f ≠ 0 →
        padicValRat p (x - f) = 0 := by
      intro f hf hef hxf
      have : x - f = (e - f) + (x - e) := by ring
      rw [this, padicValRat.add_eq_of_lt (by rwa [← this]) (sub_ne_zero.2 hef) ha (by omega), hf]
    rw [key e' h₁ hne' hb, key e'' h₂ hne'' hc] at hv
    exact ⟨padicValRat p y, by omega⟩

/-! ### Square classes with bounded support -/

/-- A nonzero rational whose valuations are even outside a finite set `S` of primes is,
up to squares, an integer in `[-M, M]` where `M = ∏_{p ∈ S, p prime} p`. -/
lemma sqClass_mem_of_even (S : Finset ℕ) {q : ℚ} (hq : q ≠ 0)
    (hS : ∀ p : ℕ, (hp : p.Prime) → p ∉ S →
      have := Fact.mk hp; Even (padicValRat p q)) :
    ∃ d ∈ Finset.Icc (-(∏ p ∈ S.filter Nat.Prime, p : ℕ) : ℤ) (∏ p ∈ S.filter Nat.Prime, p : ℕ),
      sqClass q = sqClass (d : ℚ) := by
  obtain ⟨r, d, hrd, hd⟩ := IsFractionRing.exists_sq_mul_squarefree ℤ q
  simp only [algebraMap_int_eq, eq_intCast] at hrd
  have hr : r ≠ 0 := by rintro rfl; simp at hrd; exact hq hrd.symm
  have hd0 : (d : ℚ) ≠ 0 := by rintro h0; rw [h0, mul_zero] at hrd; exact hq hrd.symm
  refine ⟨d, ?_, ?_⟩
  · -- bound on `|d|`
    have hsq : Squarefree d.natAbs := Int.squarefree_natAbs.2 hd
    have hsub : d.natAbs.primeFactors ⊆ S.filter Nat.Prime := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      rw [Finset.mem_filter]
      refine ⟨?_, hpp⟩
      by_contra hpS
      have := Fact.mk hpp
      have hev := hS p hpp hpS
      rw [← hrd, padicValRat.mul (pow_ne_zero 2 hr) hd0, padicValRat.pow,
        padicValRat.of_int, padicValInt] at hev
      have h1 : multiplicity p d.natAbs = 1 := by
        rw [← Nat.factorization_def _ hpp]
        exact Nat.factorization_eq_one_of_squarefree hsq hpp hpd
      rw [h1] at hev
      obtain ⟨k, hk⟩ := hev
      push_cast at hk
      omega
    have hdvd : d.natAbs ∣ ∏ p ∈ S.filter Nat.Prime, p := by
      rw [← Nat.prod_primeFactors_of_squarefree hsq]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
    have hpos : 0 < ∏ p ∈ S.filter Nat.Prime, p :=
      Finset.prod_pos fun p hp => (Finset.mem_filter.1 hp).2.pos
    have hle := Nat.le_of_dvd hpos hdvd
    rw [Finset.mem_Icc]
    constructor <;> omega
  · rw [← hrd, mul_comm, sqClass_mul_sq hd0 hr]

/-! ### Finiteness of the image of `δₑ` -/

/-- The integer controlling the bad primes for the root `e`. -/
def badNat (e e' e'' : ℚ) : ℕ :=
  e.den * e'.den * e''.den * (e - e').num.natAbs * (e - e').den * (e - e'').num.natAbs *
    (e - e'').den

lemma badNat_ne_zero {e e' e'' : ℚ} (hne' : e ≠ e') (hne'' : e ≠ e'') : badNat e e' e'' ≠ 0 := by
  have h1 : (e - e').num.natAbs ≠ 0 := by
    simp [Rat.num_eq_zero, sub_eq_zero, hne']
  have h2 : (e - e'').num.natAbs ≠ 0 := by
    simp [Rat.num_eq_zero, sub_eq_zero, hne'']
  unfold badNat
  positivity

variable {W : WeierstrassCurve ℚ} {e e' e'' : ℚ}

lemma finite_range_deltaPt (h : IsRoots W e e' e'') (hne' : e ≠ e') (hne'' : e ≠ e'') :
    (Set.range (deltaPt W e e' e'')).Finite := by
  set S := (badNat e e' e'').primeFactors
  set M : ℕ := ∏ p ∈ S.filter Nat.Prime, p
  let A : Set (SqClass ℚ) := insert 1 (insert (sqClass ((e - e') * (e - e'')))
    ((fun d : ℤ => sqClass (d : ℚ)) '' (Finset.Icc (-(M : ℤ)) M : Set ℤ)))
  have hA : A.Finite :=
    ((((Finset.Icc (-(M : ℤ)) M).finite_toSet).image _).insert _).insert _
  refine hA.subset ?_
  rintro _ ⟨P, rfl⟩
  rcases P with _ | ⟨x, y, hxy⟩
  · exact Set.mem_insert _ _
  rw [deltaPt_some]
  by_cases hx : x = e
  · rw [hx, delta_self]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  rw [delta_of_ne hx]
  refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ?_)
  have heq₀ := (h.equation_iff two_ne_zero x y).1 hxy.1
  have heq : ((2 * y + W.a₁ * x + W.a₃) / 2) ^ 2 = (x - e) * (x - e') * (x - e'') := by
    rw [div_pow, heq₀]; field_simp; ring
  obtain ⟨d, hd, hdq⟩ := sqClass_mem_of_even S (sub_ne_zero.2 hx) (fun p hp hpS => by
    have := Fact.mk hp
    have hN := badNat_ne_zero hne' hne''
    have hndvd : ¬ p ∣ badNat e e' e'' := fun hdvd =>
      hpS (Nat.mem_primeFactors.2 ⟨hp, hdvd, hN⟩)
    have hd := fun (a : ℕ) (ha : a ∣ badNat e e' e'') => fun (hpa : p ∣ a) => hndvd (hpa.trans ha)
    unfold badNat at hd
    refine even_padicValRat_sub heq hx
      (padicValRat_nonneg_of_not_dvd_den (hd _ (by apply_rules [Dvd.dvd.mul_right, dvd_refl])))
      (padicValRat_nonneg_of_not_dvd_den (hd _ (by
        apply Dvd.dvd.mul_right; apply Dvd.dvd.mul_right; apply Dvd.dvd.mul_right
        apply Dvd.dvd.mul_right; apply Dvd.dvd.mul_right; exact dvd_mul_left _ _)))
      (padicValRat_nonneg_of_not_dvd_den (hd _ (by
        apply Dvd.dvd.mul_right; apply Dvd.dvd.mul_right; apply Dvd.dvd.mul_right
        apply Dvd.dvd.mul_right; exact dvd_mul_left _ _)))
      (padicValRat_eq_zero_of_not_dvd (hd _ (by
        apply Dvd.dvd.mul_right; apply Dvd.dvd.mul_right; apply Dvd.dvd.mul_right
        exact dvd_mul_left _ _)) (hd _ (by
        apply Dvd.dvd.mul_right; apply Dvd.dvd.mul_right; exact dvd_mul_left _ _)))
      (padicValRat_eq_zero_of_not_dvd (hd _ (by
        apply Dvd.dvd.mul_right; exact dvd_mul_left _ _)) (hd _ (dvd_mul_left _ _)))
      hne' hne'')
  exact ⟨d, hd, hdq.symm⟩

/-! ### Weak Mordell–Weil and Mordell–Weil -/

variable {e₁ e₂ e₃ : ℚ}

/-- **Weak Mordell–Weil** for `y² = (x-e₁)(x-e₂)(x-e₃)` over `ℚ`: `2W(ℚ)` has finite index. -/
theorem finiteIndex_two (h : IsRoots W e₁ e₂ e₃) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃)
    (h₂₃ : e₂ ≠ e₃) :
    (nsmulAddMonoidHom 2 : W.toAffine.Point →+ W.toAffine.Point).range.FiniteIndex := by
  refine finiteIndex_two_of_finite_range (descentHom W e₁ e₂ e₃ h two_ne_zero h₁₂ h₁₃ h₂₃)
    (ker_descentHom_le h two_ne_zero h₁₂ h₁₃ h₂₃) ?_
  have f₁ := (finite_range_deltaPt h h₁₂ h₁₃).image Additive.ofMul
  have f₂ := (finite_range_deltaPt h.swap₁₂ (Ne.symm h₁₂) h₂₃).image Additive.ofMul
  refine (f₁.prod f₂).subset ?_
  rintro _ ⟨P, rfl⟩
  exact ⟨⟨_, ⟨P, rfl⟩, rfl⟩, ⟨_, ⟨P, rfl⟩, rfl⟩⟩

lemma IsRoots.isElliptic (h : IsRoots W e₁ e₂ e₃) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃)
    (h₂₃ : e₂ ≠ e₃) : W.IsElliptic :=
  ⟨isUnit_iff_ne_zero.2 (h.Δ_ne_zero two_ne_zero h₁₂ h₁₃ h₂₃)⟩

/-- **Mordell–Weil theorem** over `ℚ` for elliptic curves `y² = (x-e₁)(x-e₂)(x-e₃)` with
distinct rational `eᵢ`: the group `W(ℚ)` is finitely generated. -/
theorem mordellWeil (h : IsRoots W e₁ e₂ e₃) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃)
    (h₂₃ : e₂ ≠ e₃) : AddGroup.FG W.toAffine.Point := by
  have := h.isElliptic h₁₂ h₁₃ h₂₃
  obtain ⟨C, hC⟩ := approx_parallelogram_law W.toAffine
  exact AddCommGroup.fg_of_descent' (h := Point.naiveHeight) (finiteIndex_two h h₁₂ h₁₃ h₂₃)
    (fun P => Height.logHeight_nonneg _) hC

/-- **Mordell–Weil theorem** for `y² = (x-e₁)(x-e₂)(x-e₃)`, `eᵢ ∈ ℚ` distinct. -/
theorem mordellWeil_ofRoots (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) :
    AddGroup.FG (ofRoots e₁ e₂ e₃).toAffine.Point :=
  mordellWeil (isRoots_ofRoots e₁ e₂ e₃) h₁₂ h₁₃ h₂₃

end BSDTrackA
