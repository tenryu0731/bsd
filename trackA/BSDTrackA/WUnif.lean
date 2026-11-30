import BSDTrackA.WAddition
import BSDTrackA.ZhaoMulI

/-!
# The complex uniformization `ℂ / ℤ[i] → E(ℂ)` of `y² = x³ - x` is a surjective group hom

Track E (E-01).  With `c² = g₂/4`, `v² = c`, the map
`Φ z = (℘ z / c, ℘' z / (2 c v))` (and `Φ z = 0` for `z ∈ ℤ[i]`) lands in Mathlib's points of
`E1 : y² = x³ - x` over `ℂ`, and

* `Φhom : ℂ →+ E1(ℂ)` is additive (addition theorem `WAdd.wp_add` + a genericity trick for the
  degenerate cases, so no limit argument is needed for doubling);
* `Φ_surjective`: every point of `E1(ℂ)` is some `Φ z` (Liouville: `1/(℘ - c₀)` would be an
  entire elliptic function);
* `Φ_eq_zero_iff`: `Φ z = 0 ↔ z ∈ ℤ[i]`;
* `xF_I_mul`, `yF_I_mul`: complex multiplication `[i](x, y) = (-x, i y)`.
-/

open Complex Filter Topology PeriodPair WeierstrassCurve

noncomputable section

namespace BSDTrackA.WUnif

open BSDTrackA.WZeta BSDTrackA.WAdd BSDTrackA.ZhaoW

open scoped Classical

/-- `y² = x³ - x` over `ℚ`. -/
def E1 : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

section Field

variable {F : Type*} [Field F] [Algebra ℚ F]

lemma E1_equation {x y : F} : (E1.baseChange F).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - x := by
  rw [Affine.equation_iff]
  simp only [E1, baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_zero, map_neg, map_one]
  constructor <;> intro h <;> linear_combination h

lemma E1_nonsingular [CharZero F] {x y : F} (h : (E1.baseChange F).toAffine.Equation x y) :
    (E1.baseChange F).toAffine.Nonsingular x y := by
  rw [Affine.nonsingular_iff']
  refine ⟨h, ?_⟩
  have he := E1_equation.1 h
  simp only [E1, baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_zero, map_neg, map_one]
  by_contra hn
  push Not at hn
  obtain ⟨h1, h2⟩ := hn
  have hy : y = 0 := by
    have : (2 : F) * y = 0 := by linear_combination h2
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  have hx : (2 : F) * x = 0 := by
    rw [hy] at he
    linear_combination 3 * he - x * h1
  have hx0 : x = 0 := (mul_eq_zero.1 hx).resolve_left two_ne_zero
  rw [hx0] at h1
  norm_num at h1

lemma E1_negY (x y : F) : (E1.baseChange F).toAffine.negY x y = -y := by
  simp [E1, Affine.negY]

end Field

/-! ### Normalisation -/

/-- `c` with `c² = g₂ / 4`. -/
def cS : ℂ := (Lg.g₂ / 4) ^ ((2 : ℕ)⁻¹ : ℂ)
/-- `v` with `v² = c`. -/
def vS : ℂ := cS ^ ((2 : ℕ)⁻¹ : ℂ)

lemma cS_sq : cS ^ 2 = Lg.g₂ / 4 := Complex.cpow_nat_inv_pow _ (by norm_num)
lemma vS_sq : vS ^ 2 = cS := Complex.cpow_nat_inv_pow _ (by norm_num)

lemma cS_ne_zero : cS ≠ 0 := by
  intro h
  have := cS_sq
  rw [h] at this
  exact g₂_ne_zero (by linear_combination -4 * this)

lemma vS_ne_zero : vS ≠ 0 := by
  intro h
  have := vS_sq
  rw [h] at this
  exact cS_ne_zero (by linear_combination -this)

/-- Normalised coordinates. -/
def xF (z : ℂ) : ℂ := ℘[Lg] z / cS
def yF (z : ℂ) : ℂ := ℘'[Lg] z / (2 * cS * vS)

lemma coords_eq {z : ℂ} (hz : z ∉ Lg.lattice) : yF z ^ 2 = xF z ^ 3 - xF z := by
  have h := derivWeierstrassP_sq_Lg z hz
  have hc0 := cS_ne_zero
  have hv0 := vS_ne_zero
  have hg : Lg.g₂ = 4 * cS ^ 2 := by rw [cS_sq]; ring
  rw [hg] at h
  have e1 : yF z ^ 2 = ℘'[Lg] z ^ 2 / (4 * cS ^ 3) := by
    rw [yF, div_pow, mul_pow, mul_pow, vS_sq]; ring
  rw [e1, h, xF]
  field_simp

/-- The uniformization. -/
def Φ (z : ℂ) : (E1.baseChange ℂ).toAffine.Point :=
  if hz : z ∈ Lg.lattice then 0 else
    .some (xF z) (yF z) (E1_nonsingular (E1_equation.2 (coords_eq hz)))

lemma Φ_of_mem {z : ℂ} (hz : z ∈ Lg.lattice) : Φ z = 0 := by simp [Φ, hz]

lemma Φ_of_notMem {z : ℂ} (hz : z ∉ Lg.lattice) :
    Φ z = .some (xF z) (yF z) (E1_nonsingular (E1_equation.2 (coords_eq hz))) := by
  simp [Φ, hz]

lemma Φ_eq_zero_iff (z : ℂ) : Φ z = 0 ↔ z ∈ Lg.lattice := by
  by_cases hz : z ∈ Lg.lattice
  · simp [Φ_of_mem hz, hz]
  · rw [Φ_of_notMem hz]; simp only [hz, iff_false]; exact Affine.Point.some_ne_zero _

lemma notMem_add_coe {z l : ℂ} (hl : l ∈ Lg.lattice) : z + l ∈ Lg.lattice ↔ z ∈ Lg.lattice :=
  ⟨fun h ↦ by simpa using sub_mem h hl, fun h ↦ add_mem h hl⟩

lemma Φ_add_coe (z : ℂ) {l : ℂ} (hl : l ∈ Lg.lattice) : Φ (z + l) = Φ z := by
  by_cases hz : z ∈ Lg.lattice
  · rw [Φ_of_mem hz, Φ_of_mem (add_mem hz hl)]
  · have hz' : z + l ∉ Lg.lattice := fun h ↦ hz ((notMem_add_coe hl).1 h)
    rw [Φ_of_notMem hz, Φ_of_notMem hz']
    simp only [Affine.Point.some.injEq, xF, yF]
    exact ⟨by rw [Lg.weierstrassP_add_coe z ⟨l, hl⟩],
      by rw [Lg.derivWeierstrassP_add_coe z ⟨l, hl⟩]⟩

lemma neg_notMem {z : ℂ} (hz : z ∉ Lg.lattice) : -z ∉ Lg.lattice :=
  fun h ↦ hz (by simpa using neg_mem h)

lemma Φ_neg (z : ℂ) : Φ (-z) = -Φ z := by
  by_cases hz : z ∈ Lg.lattice
  · rw [Φ_of_mem hz, Φ_of_mem (neg_mem hz), neg_zero]
  · rw [Φ_of_notMem hz, Φ_of_notMem (neg_notMem hz), Affine.Point.neg_some]
    simp only [E1_negY, xF, yF, Lg.weierstrassP_neg,
      Lg.derivWeierstrassP_neg, neg_div]

/-! ### Additivity -/

lemma slope_eq {z w : ℂ} (hne : ℘[Lg] z ≠ ℘[Lg] w) :
    (yF z - yF w) / (xF z - xF w) = slopeW Lg z w / vS := by
  have hc0 := cS_ne_zero
  have hv0 := vS_ne_zero
  have hpq : ℘[Lg] z - ℘[Lg] w ≠ 0 := sub_ne_zero.2 hne
  rw [xF, xF, yF, yF, slopeW]
  field_simp

/-- Additivity for strongly generic pairs. -/
lemma Φ_add_sg {z w : ℂ} (hz : z ∉ Lg.lattice) (hw : w ∉ Lg.lattice) (hzw : z + w ∉ Lg.lattice)
    (hsub : z - w ∉ Lg.lattice) (h1 : z + w + w ∉ Lg.lattice) (h2 : z + z + w ∉ Lg.lattice) :
    Φ (z + w) = Φ z + Φ w := by
  obtain ⟨hne, hX, hY, -⟩ := wp_add Lg hz hw hzw hsub h1 h2
  have hc0 := cS_ne_zero
  have hv0 := vS_ne_zero
  have hxne : xF z ≠ xF w := by
    intro h; apply hne; rw [xF, xF] at h; exact (div_left_inj₀ hc0).1 h
  rw [Φ_of_notMem hz, Φ_of_notMem hw, Φ_of_notMem hzw, Affine.Point.add_of_X_ne hxne]
  simp only [Affine.Point.some.injEq]
  rw [Affine.slope_of_X_ne hxne, slope_eq hne]
  have hv2 := vS_sq
  have hpq : ℘[Lg] z - ℘[Lg] w ≠ 0 := sub_ne_zero.2 hne
  constructor
  · simp only [Affine.addX, E1, baseChange, map_a₁, map_a₂, map_zero, zero_mul, add_zero, sub_zero]
    rw [xF, hX, xF, xF, div_pow, hv2]
    field_simp
  · rw [Affine.addY, E1_negY]
    simp only [Affine.negAddY, Affine.addX, E1, baseChange, map_a₁, map_a₂,
      map_zero, zero_mul, add_zero, sub_zero]
    have hR : 2 * slopeW Lg z w * (℘[Lg] z - ℘[Lg] w) = ℘'[Lg] z - ℘'[Lg] w := by
      rw [slopeW]; field_simp
    rw [yF, hY, yF, xF, xF, hX, div_pow, hv2]
    field_simp
    linear_combination -hR

/-! ### Countable avoidance -/

lemma countable_bad (m : ℤ) (hm : m ≠ 0) (t : ℂ) :
    {c : ℂ | (m : ℂ) * c + t ∈ Lg.lattice}.Countable := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have : {c : ℂ | (m : ℂ) * c + t ∈ Lg.lattice} ⊆
      (fun l ↦ (l - t) / m) '' (Lg.lattice : Set ℂ) := by
    intro c hc
    refine ⟨_, hc, ?_⟩
    field_simp
    ring
  exact ((countable_lattice Lg).image _).mono this

lemma exists_good (S : List (ℤ × ℂ)) (hS : ∀ p ∈ S, p.1 ≠ 0) :
    ∃ c : ℂ, ∀ p ∈ S, (p.1 : ℂ) * c + p.2 ∉ Lg.lattice := by
  have hB : (⋃ p ∈ S, {c : ℂ | (p.1 : ℂ) * c + p.2 ∈ Lg.lattice}).Countable :=
    (S.finite_toSet.countable).biUnion fun p hp ↦ countable_bad p.1 (hS p hp) p.2
  obtain ⟨c, hc⟩ := (hB.isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)).nonempty
  refine ⟨c, fun p hp h ↦ hc ?_⟩
  exact Set.mem_iUnion₂.2 ⟨p, hp, h⟩

/-- Doubling. -/
lemma Φ_two (a : ℂ) : Φ (a + a) = Φ a + Φ a := by
  by_cases ha : a ∈ Lg.lattice
  · rw [Φ_of_mem ha, Φ_of_mem (add_mem ha ha), add_zero]
  by_cases h2a : a + a ∈ Lg.lattice
  · have : Φ a = -Φ a := by
      rw [← Φ_neg]
      have := Φ_add_coe (-a) h2a
      rw [show -a + (a + a) = a by ring] at this
      exact this
    rw [Φ_of_mem h2a]
    nth_rewrite 2 [this]
    rw [add_neg_cancel]
  obtain ⟨c, hc⟩ := exists_good [(1, 0), (1, a), (-1, a), (2, a), (1, 2 * a), (-2, a), (-1, 2 * a),
    (2, 0), (-1, 3 * a), (1, 3 * a)] (by simp)
  have g : ∀ m t, (m, t) ∈ [((1 : ℤ), (0 : ℂ)), (1, a), (-1, a), (2, a), (1, 2 * a), (-2, a),
      (-1, 2 * a), (2, 0), (-1, 3 * a), (1, 3 * a)] → (m : ℂ) * c + t ∉ Lg.lattice :=
    fun m t h ↦ hc (m, t) h
  have c1 : c ∉ Lg.lattice := by simpa using g 1 0 (by simp)
  have c2 : a + c ∉ Lg.lattice := by convert g 1 a (by simp) using 1; push_cast; ring
  have c3 : a - c ∉ Lg.lattice := by convert g (-1) a (by simp) using 1; push_cast; ring
  have c4 : a + c + c ∉ Lg.lattice := by convert g 2 a (by simp) using 1; push_cast; ring
  have c5 : a + a + c ∉ Lg.lattice := by convert g 1 (2 * a) (by simp) using 1; push_cast; ring
  have c6 : a + -c + -c ∉ Lg.lattice := by convert g (-2) a (by simp) using 1; push_cast; ring
  have c7 : a + a + -c ∉ Lg.lattice := by convert g (-1) (2 * a) (by simp) using 1; push_cast; ring
  have c8 : c + c ∉ Lg.lattice := by convert g 2 0 (by simp) using 1; push_cast; ring
  have c9 : a + c + (a + -c) + (a + -c) ∉ Lg.lattice := by
    convert g (-1) (3 * a) (by simp) using 1; push_cast; ring
  have c10 : a + c + (a + c) + (a + -c) ∉ Lg.lattice := by
    convert g 1 (3 * a) (by simp) using 1; push_cast; ring
  have e1 : Φ (a + c) = Φ a + Φ c := Φ_add_sg ha c1 c2 c3 c4 c5
  have e2 : Φ (a + -c) = Φ a + Φ (-c) := Φ_add_sg ha (neg_notMem c1)
    (by simpa [sub_eq_add_neg] using c3) (by simpa [sub_eq_add_neg] using c2) c6 c7
  have e3 : Φ (a + c + (a + -c)) = Φ (a + c) + Φ (a + -c) := Φ_add_sg c2
    (by simpa [sub_eq_add_neg] using c3) (by convert h2a using 1; ring)
    (by convert c8 using 1; ring) c9 c10
  rw [show a + a = a + c + (a + -c) by ring, e3, e1, e2, Φ_neg]
  abel

/-- **`Φ` is additive.** -/
theorem Φ_add (z w : ℂ) : Φ (z + w) = Φ z + Φ w := by
  by_cases hz : z ∈ Lg.lattice
  · rw [Φ_of_mem hz, zero_add, add_comm, Φ_add_coe w hz]
  by_cases hw : w ∈ Lg.lattice
  · rw [Φ_of_mem hw, add_zero, Φ_add_coe z hw]
  by_cases hzw : z + w ∈ Lg.lattice
  · rw [Φ_of_mem hzw]
    have : Φ w = Φ (-z) := by rw [← Φ_add_coe (-z) hzw]; congr 1; ring
    rw [this, Φ_neg, add_neg_cancel]
  by_cases hsub : z - w ∈ Lg.lattice
  · have e : w = z + -(z - w) := by ring
    have hw' : Φ w = Φ z := by rw [e, Φ_add_coe z (neg_mem hsub)]
    have : Φ (z + w) = Φ (z + z) := by
      rw [show z + w = z + z + -(z - w) by ring, Φ_add_coe _ (neg_mem hsub)]
    rw [this, Φ_two, hw']
  by_cases h1 : z + w + w ∈ Lg.lattice
  · -- `z ≡ -2w`
    have hz' : Φ z = -(Φ w + Φ w) := by
      rw [← Φ_two, ← Φ_neg, ← Φ_add_coe (-(w + w)) h1]; congr 1; ring
    have : Φ (z + w) = -Φ w := by
      rw [← Φ_neg, ← Φ_add_coe (-w) h1]; congr 1; ring
    rw [this, hz']; abel
  by_cases h2 : z + z + w ∈ Lg.lattice
  · have hw' : Φ w = -(Φ z + Φ z) := by
      rw [← Φ_two, ← Φ_neg, ← Φ_add_coe (-(z + z)) h2]; congr 1; ring
    have : Φ (z + w) = -Φ z := by
      rw [← Φ_neg, ← Φ_add_coe (-z) h2]; congr 1; ring
    rw [this, hw']; abel
  exact Φ_add_sg hz hw hzw hsub h1 h2

/-- `Φ` as an additive group homomorphism. -/
def Φhom : ℂ →+ (E1.baseChange ℂ).toAffine.Point where
  toFun := Φ
  map_zero' := Φ_of_mem (zero_mem _)
  map_add' := Φ_add

@[simp] lemma Φhom_apply (z : ℂ) : Φhom z = Φ z := rfl

/-! ### Complex multiplication -/

lemma derivWeierstrassP_I_mul (z : ℂ) : ℘'[Lg] (I * z) = I * ℘'[Lg] z := by
  rw [derivWeierstrassP, derivWeierstrassP, ← rot.tsum_eq, mul_neg, ← tsum_mul_left]
  congr 2; funext l
  simp only [rot, Equiv.coe_fn_mk]
  rw [show I * z - I * (l : ℂ) = I * (z - l) by ring, mul_pow]
  have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  rw [hI3]
  rcases eq_or_ne (z - l) 0 with h | h
  · rw [h]; simp
  have hI : I ≠ 0 := I_ne_zero
  field_simp
  ring_nf
  rw [I_sq]

lemma I_mul_mem_iff (z : ℂ) : I * z ∈ Lg.lattice ↔ z ∈ Lg.lattice := by
  refine ⟨fun h ↦ ?_, I_mul_mem⟩
  have := I_mul_mem (I_mul_mem (I_mul_mem h))
  have e : I * (I * (I * (I * z))) = z := by
    ring_nf; rw [show I ^ 4 = (I ^ 2) ^ 2 by ring, I_sq]; ring
  rwa [e] at this

lemma xF_I_mul (z : ℂ) : xF (I * z) = -xF z := by
  rw [xF, xF, weierstrassP_I_mul, neg_div]

lemma yF_I_mul (z : ℂ) : yF (I * z) = I * yF z := by
  rw [yF, yF, derivWeierstrassP_I_mul, mul_div_assoc]

lemma xF_neg (z : ℂ) : xF (-z) = xF z := by rw [xF, xF, Lg.weierstrassP_neg]
lemma yF_neg (z : ℂ) : yF (-z) = -yF z := by rw [yF, yF, Lg.derivWeierstrassP_neg, neg_div]

/-! ### Surjectivity -/

lemma wp_surj (c₀ : ℂ) : ∃ z, z ∉ Lg.lattice ∧ ℘[Lg] z = c₀ := by
  by_contra hcon
  push Not at hcon
  let f : ℂ → ℂ := fun t ↦ if t ∈ Lg.lattice then 0 else 1 / (℘[Lg] t - c₀)
  have hper : ∀ z w, w ∈ Lg.lattice → f (z + w) = f z := by
    intro z w hw
    simp only [f, notMem_add_coe hw]
    split_ifs <;> simp [Lg.weierstrassP_add_coe z ⟨w, hw⟩]
  have hshift : ∀ (a : ℂ), a ∈ Lg.lattice → ∀ z, f (z + a) = f z := fun a ha z ↦ hper z a ha
  have h0 : AnalyticAt ℂ f 0 := by
    have hp : AnalyticAt ℂ (fun t ↦ ℘[Lg - (0 : ℂ)] t) 0 := Lg.analyticAt_weierstrassPExcept 0
    have h2 : AnalyticAt ℂ (fun t : ℂ ↦ t ^ 2) 0 := analyticAt_id.pow 2
    have hd : AnalyticAt ℂ (fun t ↦ 1 + t ^ 2 * (℘[Lg - (0 : ℂ)] t - c₀)) 0 :=
      analyticAt_const.add (h2.mul (hp.sub analyticAt_const))
    have hg : AnalyticAt ℂ (fun t : ℂ ↦ t ^ 2 / (1 + t ^ 2 * (℘[Lg - (0 : ℂ)] t - c₀))) 0 :=
      h2.div hd (by simp)
    refine hg.congr ?_
    have hpunct : ∀ᶠ t in 𝓝 (0 : ℂ), t ≠ 0 → t ∉ Lg.lattice :=
      eventually_nhdsWithin_iff.1 (eventually_notMem_punctured Lg (zero_mem Lg.lattice))
    filter_upwards [hpunct] with t ht
    by_cases ht0 : t = 0
    · subst ht0; simp [f]
    · have htL := ht ht0
      have hne : ℘[Lg] t - c₀ ≠ 0 := sub_ne_zero.2 (hcon t htL)
      have e : 1 + t ^ 2 * (℘[Lg - (0 : ℂ)] t - c₀) = t ^ 2 * (℘[Lg] t - c₀) := by
        rw [WZeta.wp_eq0 Lg t]; field_simp; ring
      have hne2 : 1 + t ^ 2 * (℘[Lg - (0 : ℂ)] t - c₀) ≠ 0 := by
        rw [e]; exact mul_ne_zero (pow_ne_zero 2 ht0) hne
      simp only [f, htL, ite_false]
      rw [div_eq_div_iff hne2 hne, e]
      ring
  have hdiff : Differentiable ℂ f := by
    intro x
    by_cases hx : x ∈ Lg.lattice
    · have : AnalyticAt ℂ f x := by
        apply analyticAt_of_shift (a := -x) (hshift _ (neg_mem hx))
        simpa using h0
      exact this.differentiableAt
    · have hne : ℘[Lg] x - c₀ ≠ 0 := sub_ne_zero.2 (hcon x hx)
      have hp : DifferentiableAt ℂ (fun t ↦ ℘[Lg] t) x :=
        (Lg.analyticOnNhd_weierstrassP x hx).differentiableAt
      have ha : DifferentiableAt ℂ (fun t ↦ (℘[Lg] t - c₀)⁻¹) x := (hp.sub_const c₀).inv hne
      refine ha.congr_of_eventuallyEq ?_
      filter_upwards [eventually_notMem Lg hx] with t ht
      simp [f, ht]
  have hc := elliptic_const hdiff hper (1 / 2)
  have hhalf : (1 / 2 : ℂ) ∉ Lg.lattice := by
    have := Lg.ω₁_div_two_notMem_lattice
    simpa [Lg] using this
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at hc
  have hh2 : (2⁻¹ : ℂ) ∉ Lg.lattice := by simpa using hhalf
  simp only [f, hh2, ite_false, one_div, inv_eq_zero] at hc
  exact hcon _ hhalf (by simpa using sub_eq_zero.1 hc)

theorem Φ_surjective : Function.Surjective Φ := by
  intro P
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨0, Φ_of_mem (zero_mem _)⟩
  obtain ⟨z, hz, hzx⟩ := wp_surj (cS * x)
  have hx : xF z = x := by rw [xF, hzx]; field_simp [cS_ne_zero]
  have he := E1_equation.1 h.1
  have hy : (yF z - y) * (yF z + y) = 0 := by
    have := coords_eq hz
    rw [hx] at this
    linear_combination this - he
  rcases mul_eq_zero.1 hy with h1 | h1
  · refine ⟨z, ?_⟩
    rw [Φ_of_notMem hz]
    simp only [Affine.Point.some.injEq]
    exact ⟨hx, sub_eq_zero.1 h1⟩
  · refine ⟨-z, ?_⟩
    rw [Φ_of_notMem (neg_notMem hz)]
    simp only [Affine.Point.some.injEq, xF_neg, yF_neg]
    exact ⟨hx, by linear_combination -h1⟩

end BSDTrackA.WUnif
