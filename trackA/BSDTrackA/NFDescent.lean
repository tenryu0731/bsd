import BSDTrackA.TwoDescent
import BSDTrackA.NFArith
import Mathlib.NumberTheory.Height.EllipticCurve
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Northcott
import Mathlib.GroupTheory.Descent

/-!
# Mordell–Weil over number fields for curves with full rational 2-torsion

Let `K` be a number field and `W/K` a Weierstrass curve whose 2-division polynomial splits over
`K` with distinct roots `e₁, e₂, e₃` (`IsRoots W e₁ e₂ e₃`). Then
* `finiteIndex_two`: `W(K) / 2W(K)` is finite (weak Mordell–Weil);
* `mordellWeil`: `W(K)` is finitely generated.
-/

open NumberField IsDedekindDomain WeierstrassCurve WeierstrassCurve.Affine

namespace BSDTrackA.NF

variable {K : Type*} [Field K] [NumberField K]

/-- The key valuation computation (number field version). -/
lemma even_ord_sub (v : HeightOneSpectrum (𝓞 K)) {e e' e'' x y : K}
    (hy : y ^ 2 = (x - e) * (x - e') * (x - e'')) (hx : x ≠ e)
    (he : 0 ≤ ord v e) (he' : 0 ≤ ord v e') (he'' : 0 ≤ ord v e'')
    (h₁ : ord v (e - e') = 0) (h₂ : ord v (e - e'') = 0)
    (hne' : e ≠ e') (hne'' : e ≠ e'') :
    Even (ord v (x - e)) := by
  have ha : x - e ≠ 0 := sub_ne_zero.2 hx
  by_cases hb : x - e' = 0
  · have : x - e = -(e - e') := by linear_combination hb
    rw [this, ord_neg, h₁]; exact ⟨0, rfl⟩
  by_cases hc : x - e'' = 0
  · have : x - e = -(e - e'') := by linear_combination hc
    rw [this, ord_neg, h₂]; exact ⟨0, rfl⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    have : (x - e) * (x - e') * (x - e'') = 0 := by rw [← hy]; ring
    simp_all
  have hv := congrArg (ord v) hy
  rw [ord_pow, ord_mul v (mul_ne_zero ha hb) hc, ord_mul v ha hb] at hv
  push_cast at hv
  rcases lt_trichotomy (ord v (x - e)) 0 with hneg | hzero | hpos
  · have hx0 : x ≠ 0 := by
      rintro rfl
      rw [zero_sub, ord_neg] at hneg
      omega
    have hvx : ord v x = ord v (x - e) := by
      by_cases he0 : e = 0
      · rw [he0, sub_zero]
      have : x = (x - e) + e := by ring
      conv_lhs => rw [this]
      exact ord_add_eq_of_lt v (by rwa [← this]) ha he0 (by omega)
    have key : ∀ f : K, 0 ≤ ord v f → x - f ≠ 0 → ord v (x - f) = ord v x := by
      intro f hf hxf
      by_cases hf0 : f = 0
      · rw [hf0, sub_zero]
      rw [sub_eq_add_neg]
      refine ord_add_eq_of_lt v (by rwa [← sub_eq_add_neg]) hx0 (neg_ne_zero.2 hf0) ?_
      rw [ord_neg]; omega
    rw [key e' he' hb, key e'' he'' hc, hvx] at hv
    exact ⟨ord v y - ord v (x - e), by omega⟩
  · rw [hzero]; exact ⟨0, rfl⟩
  · have key : ∀ f : K, ord v (e - f) = 0 → e ≠ f → x - f ≠ 0 → ord v (x - f) = 0 := by
      intro f hf hef hxf
      have : x - f = (e - f) + (x - e) := by ring
      rw [this, ord_add_eq_of_lt v (by rwa [← this]) (sub_ne_zero.2 hef) ha (by omega), hf]
    rw [key e' h₁ hne' hb, key e'' h₂ hne'' hc] at hv
    exact ⟨ord v y, by omega⟩

variable {W : WeierstrassCurve K} {e e' e'' : K}

/-- The bad primes for the root `e`. -/
def badSet (e e' e'' : K) : Set (HeightOneSpectrum (𝓞 K)) :=
  {v | ord v e ≠ 0} ∪ {v | ord v e' ≠ 0} ∪ {v | ord v e'' ≠ 0} ∪ {v | ord v (e - e') ≠ 0} ∪
    {v | ord v (e - e'') ≠ 0}

lemma badSet_finite (e e' e'' : K) : (badSet e e' e'').Finite :=
  ((((finite_ord_ne_zero e).union (finite_ord_ne_zero e')).union (finite_ord_ne_zero e'')).union
    (finite_ord_ne_zero _)).union (finite_ord_ne_zero _)

lemma finite_range_deltaPt (h : IsRoots W e e' e'') (hne' : e ≠ e') (hne'' : e ≠ e'') :
    (Set.range (deltaPt W e e' e'')).Finite := by
  set S := badSet e e' e''
  let A : Set (SqClass K) := insert 1 (insert (sqClass ((e - e') * (e - e'')))
    {c : SqClass K | ∃ a ∈ Gs S, sqClass a = c})
  have hA : A.Finite := ((finite_sqClass (badSet_finite e e' e'')).insert _).insert _
  refine hA.subset ?_
  rintro _ ⟨P, rfl⟩
  rcases P with _ | ⟨x, y, hxy⟩
  · exact Set.mem_insert _ _
  rw [deltaPt_some]
  by_cases hx : x = e
  · rw [hx, delta_self]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  rw [delta_of_ne hx]
  refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨x - e, ⟨sub_ne_zero.2 hx, ?_⟩, rfl⟩)
  have heq₀ := (h.equation_iff two_ne_zero x y).1 hxy.1
  have heq : ((2 * y + W.a₁ * x + W.a₃) / 2) ^ 2 = (x - e) * (x - e') * (x - e'') := by
    rw [div_pow, heq₀]; field_simp; ring
  intro v hv
  simp only [S, badSet, Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hv
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hv
  exact even_ord_sub v heq hx h1.ge h2.ge h3.ge h4 h5 hne' hne''

variable {e₁ e₂ e₃ : K}

/-- **Weak Mordell–Weil** over a number field, for curves with full rational 2-torsion. -/
theorem finiteIndex_two [DecidableEq K] (h : IsRoots W e₁ e₂ e₃) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃)
    (h₂₃ : e₂ ≠ e₃) :
    (nsmulAddMonoidHom 2 : W.toAffine.Point →+ W.toAffine.Point).range.FiniteIndex := by
  refine finiteIndex_two_of_finite_range (descentHom W e₁ e₂ e₃ h two_ne_zero h₁₂ h₁₃ h₂₃)
    (ker_descentHom_le h two_ne_zero h₁₂ h₁₃ h₂₃) ?_
  have f₁ := (finite_range_deltaPt h h₁₂ h₁₃).image Additive.ofMul
  have f₂ := (finite_range_deltaPt h.swap₁₂ (Ne.symm h₁₂) h₂₃).image Additive.ofMul
  refine (f₁.prod f₂).subset ?_
  rintro _ ⟨P, rfl⟩
  exact ⟨⟨_, ⟨P, rfl⟩, rfl⟩, ⟨_, ⟨P, rfl⟩, rfl⟩⟩

/-- **Mordell–Weil theorem** over a number field `K` for elliptic curves whose 2-division
polynomial splits over `K` (with distinct roots). -/
theorem mordellWeil [DecidableEq K] (h : IsRoots W e₁ e₂ e₃) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃)
    (h₂₃ : e₂ ≠ e₃) : AddGroup.FG W.toAffine.Point := by
  have : W.IsElliptic := ⟨isUnit_iff_ne_zero.2 (h.Δ_ne_zero two_ne_zero h₁₂ h₁₃ h₂₃)⟩
  obtain ⟨C, hC⟩ := approx_parallelogram_law W.toAffine
  exact AddCommGroup.fg_of_descent' (h := Point.naiveHeight) (finiteIndex_two h h₁₂ h₁₃ h₂₃)
    (fun P => Height.logHeight_nonneg _) hC

end BSDTrackA.NF
