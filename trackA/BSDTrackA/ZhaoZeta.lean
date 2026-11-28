import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The Weierstrass `ζ` function of a period pair

`ζ(z) = Σ_{l ∈ L} (1/(z - l) + 1/l + z/l²)` (the `l = 0` term is `1/z` with Lean's `1/0 = 0`).
`ζ' = -℘`, `ζ` is odd, quasi-periodic, and satisfies the addition theorem
`(ζ(a+b) - ζ(a) - ζ(b)) (℘(a) - ℘(b)) = (℘'(a) - ℘'(b)) / 2`.
-/

open Complex Filter Topology PeriodPair

noncomputable section

namespace BSDTrackA.WZeta

variable (L : PeriodPair)

lemma zeta_bound (r : ℝ) (hr : 0 < r) (s : ℂ) (hs : ‖s‖ < r) (l : ℂ) (h : 2 * r ≤ ‖l‖) :
    ‖1 / (s - l) + 1 / l + s / l ^ 2‖ ≤ 2 * r ^ 2 * ‖l‖ ^ (-3 : ℝ) := by
  have hl : 0 < ‖l‖ := by linarith
  have hl0 : l ≠ 0 := by rintro rfl; simp at hl
  have hsl : s - l ≠ 0 := by intro h'; rw [sub_eq_zero] at h'; subst h'; linarith
  have hsl' : ‖l‖ / 2 ≤ ‖s - l‖ := by
    rw [norm_sub_rev]; exact .trans (by linarith) (norm_sub_norm_le l s)
  have e : 1 / (s - l) + 1 / l + s / l ^ 2 = s ^ 2 / (l ^ 2 * (s - l)) := by
    field_simp; ring
  rw [e, norm_div, norm_mul, norm_pow, norm_pow, Real.rpow_neg hl.le]
  norm_cast
  rw [div_le_iff₀ (by positivity)]
  have hs2 : ‖s‖ ^ 2 ≤ r ^ 2 := by gcongr
  calc ‖s‖ ^ 2 ≤ r ^ 2 := hs2
    _ = 2 * r ^ 2 * (‖l‖ ^ 3)⁻¹ * (‖l‖ ^ 2 * (‖l‖ / 2)) := by field_simp
    _ ≤ 2 * r ^ 2 * (‖l‖ ^ 3)⁻¹ * (‖l‖ ^ 2 * ‖s - l‖) := by gcongr

/-- `ζ` with the `l₀`-term omitted. -/
def zetaExcept (l₀ : ℂ) (z : ℂ) : ℂ :=
  ∑' l : L.lattice, if l.val = l₀ then 0 else (1 / (z - l) + 1 / l + z / l ^ 2)

/-- The Weierstrass `ζ` function. -/
def zeta (z : ℂ) : ℂ := ∑' l : L.lattice, (1 / (z - l) + 1 / l + z / l ^ 2)

lemma hasSumLocallyUniformly_zetaExcept (l₀ : ℂ) :
    HasSumLocallyUniformly
      (fun (l : L.lattice) (z : ℂ) ↦ if l.val = l₀ then 0 else (1 / (z - l) + 1 / l + z / l ^ 2))
      (zetaExcept L l₀) := by
  refine L.hasSumLocallyUniformly_aux (u := fun r l ↦ 2 * r ^ 2 * ‖(l : ℂ)‖ ^ (-3 : ℝ)) _
    (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
    Filter.eventually_atTop.mpr ⟨2 * r, ?_⟩
  rintro _ h s hs l rfl
  split_ifs
  · simpa using! show 0 ≤ 2 * r ^ 2 * ‖(l : ℂ)‖ ^ (-3 : ℝ) by positivity
  · exact zeta_bound r hr s hs l h

lemma hasSumLocallyUniformly_zeta :
    HasSumLocallyUniformly (fun (l : L.lattice) (z : ℂ) ↦ 1 / (z - l) + 1 / l + z / l ^ 2)
      (zeta L) := by
  refine L.hasSumLocallyUniformly_aux (u := fun r l ↦ 2 * r ^ 2 * ‖(l : ℂ)‖ ^ (-3 : ℝ)) _
    (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
    Filter.eventually_atTop.mpr ⟨2 * r, ?_⟩
  rintro _ h s hs l rfl
  exact zeta_bound r hr s hs l h

lemma hasSumLocallyUniformly_negWPExcept (l₀ : ℂ) :
    HasSumLocallyUniformly
      (fun (l : L.lattice) (z : ℂ) ↦ -(if l.val = l₀ then 0 else (1 / (z - l) ^ 2 - 1 / l ^ 2)))
      (fun z ↦ -℘[L - l₀] z) := by
  have h := L.hasSumLocallyUniformly_aux
    (fun (l : L.lattice) (z : ℂ) ↦ -(if l.val = l₀ then 0 else (1 / (z - l) ^ 2 - 1 / l ^ 2)))
    (u := (10 * · * ‖·‖ ^ (-3 : ℝ)))
    (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
    Filter.eventually_atTop.mpr ⟨2 * r, by
      rintro _ h s hs l rfl
      rw [norm_neg]
      split_ifs
      · simpa using! show 0 ≤ 10 * r * (‖(l : ℂ)‖ ^ 3)⁻¹ by positivity
      · exact weierstrassP_bound r hr s hs l h⟩
  convert h using 1
  funext z
  rw [tsum_neg]; rfl

lemma differentiableOn_zetaExcept (l₀ : ℂ) :
    DifferentiableOn ℂ (zetaExcept L l₀) (L.lattice \ {l₀})ᶜ := by
  refine (hasSumLocallyUniformly_zetaExcept L l₀).hasSumLocallyUniformlyOn.differentiableOn
    (.of_forall fun s ↦ .fun_sum fun i hi ↦ ?_) L.isOpen_compl_lattice_sdiff
  split_ifs
  · simp
  · refine .add (.add (.div (by fun_prop) (by fun_prop) ?_) (by fun_prop)) (by fun_prop)
    intro x hx
    have : x ≠ i := by rintro rfl; simp_all
    simpa [sub_eq_zero]

lemma hasDerivAt_term (a c : ℂ) (h : c ≠ a) :
    HasDerivAt (fun z ↦ 1 / (z - a) + 1 / a + z / a ^ 2) (-(1 / (c - a) ^ 2 - 1 / a ^ 2)) c := by
  have h1 : HasDerivAt (fun z ↦ (z - a)⁻¹) (-(1 : ℂ) / (c - a) ^ 2) c := by
    have := (hasDerivAt_inv (sub_ne_zero.2 h)).comp c ((hasDerivAt_id c).sub_const a)
    convert this using 1
    · rfl
    · ring
  have h2 := (h1.add_const (1 / a)).add ((hasDerivAt_id c).div_const (a ^ 2))
  convert h2 using 1
  · funext z; simp [one_div]
  · simp [one_div]; ring

lemma deriv_zetaExcept (l₀ : ℂ) :
    Set.EqOn (deriv (zetaExcept L l₀)) (fun z ↦ -℘[L - l₀] z) (L.lattice \ {l₀})ᶜ := by
  refine ((hasSumLocallyUniformly_zetaExcept L l₀).tendstoLocallyUniformlyOn.deriv
    (.of_forall fun s ↦ ?_) L.isOpen_compl_lattice_sdiff).unique ?_
  · refine .fun_sum fun i hi ↦ ?_
    split_ifs
    · simp
    refine .add (.add (.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_) (by fun_prop)) (by fun_prop)
    have : x ≠ i := by rintro rfl; simp_all
    simpa [sub_eq_zero]
  · refine (hasSumLocallyUniformly_negWPExcept L l₀).tendstoLocallyUniformlyOn.congr ?_
    intro s c hc
    simp only [Function.comp_apply]
    have hne : ∀ i : L.lattice, ¬ (i : ℂ) = l₀ → c ≠ i := by
      intro i hi e; subst e; exact hc ⟨i.2, hi⟩
    rw [deriv_fun_sum]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · simp
      · exact (hasDerivAt_term (i : ℂ) c (hne i hi)).deriv.symm
    · intro i _
      split_ifs with hi
      · simp
      · exact (hasDerivAt_term (i : ℂ) c (hne i hi)).differentiableAt

lemma zetaExcept_add (l₀ : L.lattice) (z : ℂ) :
    zetaExcept L l₀ z + (1 / (z - l₀.val) + 1 / l₀.val + z / l₀.val ^ 2) = zeta L z := by
  trans zetaExcept L l₀ z +
    ∑' i : L.lattice, if i = l₀.val then (1 / (z - l₀.val) + 1 / l₀.val + z / l₀.val ^ 2) else 0
  · simp
  rw [zetaExcept, ← Summable.tsum_add]
  · congr with w; split_ifs <;> simp only [zero_add, add_zero, *]
  · exact ⟨_, (hasSumLocallyUniformly_zetaExcept L _).hasSum⟩
  · exact summable_of_hasFiniteSupport ((Set.finite_singleton l₀).subset (by simp))

lemma zetaExcept_of_notMem (l₀ : ℂ) (hl : l₀ ∉ L.lattice) : zetaExcept L l₀ = zeta L := by
  delta zetaExcept zeta
  congr! 3 with z l
  have : l.val ≠ l₀ := by rintro rfl; simp at hl
  simp [this]

/-- `ζ = ζ₀ + 1/z` with `ζ₀` analytic at `0`. -/
lemma zeta_eq_zeta0 (z : ℂ) : zeta L z = zetaExcept L 0 z + 1 / z := by
  rw [← zetaExcept_add L ⟨0, zero_mem _⟩ z]; simp

lemma zetaExcept_zero : zetaExcept L 0 0 = 0 := by
  simp [zetaExcept]

lemma analyticAt_zetaExcept (l₀ : ℂ) : AnalyticAt ℂ (zetaExcept L l₀) l₀ :=
  (differentiableOn_zetaExcept L l₀).analyticOnNhd L.isOpen_compl_lattice_sdiff _ (by simp)

lemma differentiableOn_zeta : DifferentiableOn ℂ (zeta L) (L.lattice : Set ℂ)ᶜ := by
  rw [← zetaExcept_of_notMem L _ L.ω₁_div_two_notMem_lattice]
  refine (differentiableOn_zetaExcept L _).mono fun x hx ↦ ?_
  simp only [Set.mem_compl_iff, Set.mem_diff, not_and, not_not] at hx ⊢
  exact fun h ↦ absurd h hx

lemma analyticAt_zeta {x : ℂ} (hx : x ∉ L.lattice) : AnalyticAt ℂ (zeta L) x :=
  (differentiableOn_zeta L).analyticOnNhd L.isClosed_lattice.isOpen_compl x hx

lemma deriv_zeta {x : ℂ} (hx : x ∉ L.lattice) : deriv (zeta L) x = -℘[L] x := by
  have h := deriv_zetaExcept L (L.ω₁ / 2) (x := x) (by simp [hx])
  rw [zetaExcept_of_notMem L _ L.ω₁_div_two_notMem_lattice,
    L.weierstrassPExcept_of_notMem _ L.ω₁_div_two_notMem_lattice] at h
  exact h

lemma deriv_zetaExcept_zero : deriv (zetaExcept L 0) 0 = 0 := by
  have := deriv_zetaExcept L 0 (x := 0) (by simp)
  simpa using this

lemma countable_lattice : (L.lattice : Set ℂ).Countable := by
  have : Countable L.lattice := L.latticeEquivProd.toEquiv.injective.countable
  exact Set.countable_coe_iff.1 this

lemma isPreconnected_compl : IsPreconnected (L.latticeᶜ : Set ℂ) :=
  ((countable_lattice L).isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected

/-- **Quasi-periodicity**: `ζ(z + l) - ζ(z)` is independent of `z ∉ L`. -/
theorem zeta_add_coe (l : L.lattice) : ∃ η : ℂ, ∀ z, z ∉ L.lattice → zeta L (z + l) = zeta L z + η := by
  have hopen : IsOpen (L.latticeᶜ : Set ℂ) := L.isClosed_lattice.isOpen_compl
  have hmem : ∀ z, z ∉ L.lattice → z + l ∉ L.lattice := fun z hz h ↦
    hz (by simpa using sub_mem h l.2)
  have hd : DifferentiableOn ℂ (fun z ↦ zeta L (z + l) - zeta L z) (L.latticeᶜ : Set ℂ) := by
    intro z hz
    have h1 : DifferentiableAt ℂ (fun z ↦ zeta L (z + l)) z := by
      have := (analyticAt_zeta L (hmem z hz)).differentiableAt
      exact this.comp z (differentiableAt_id.add_const _)
    exact (h1.sub (analyticAt_zeta L hz).differentiableAt).differentiableWithinAt
  obtain ⟨η, hη⟩ := hopen.exists_is_const_of_deriv_eq_zero (isPreconnected_compl L) hd
    (fun z hz ↦ by
      have h1 : HasDerivAt (fun z ↦ zeta L (z + l)) (-℘[L] (z + l)) z := by
        have := ((analyticAt_zeta L (hmem z hz)).differentiableAt).hasDerivAt
        rw [deriv_zeta L (hmem z hz)] at this
        have h' : HasDerivAt (zeta L) (-℘[L] (z + l)) (z + l) := this
        exact h'.comp_add_const z l
      have h2 : HasDerivAt (zeta L) (-℘[L] z) z := by
        have := ((analyticAt_zeta L hz).differentiableAt).hasDerivAt
        rwa [deriv_zeta L hz] at this
      have h3 : HasDerivAt (fun z ↦ zeta L (z + l) - zeta L z) (-℘[L] (z + l) - -℘[L] z) z :=
        h1.sub h2
      rw [h3.deriv, L.weierstrassP_add_coe]; simp)
  exact ⟨η, fun z hz ↦ by have := hη z hz; linear_combination this⟩

end BSDTrackA.WZeta
