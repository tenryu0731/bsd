import BSDTrackA.ZhaoWeierstrass
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.FieldTheory.Finite.Basic

/-!
# Complex multiplication on `℘` for `ℤ[i]`; the half period `h = (1+i)/2`
-/

open Complex PeriodPair

namespace BSDTrackA.ZhaoW

open scoped Classical

lemma weierstrassP_I_mul (z : ℂ) : ℘[Lg] (I * z) = -℘[Lg] z := by
  rw [weierstrassP, weierstrassP, ← rot.tsum_eq, ← tsum_neg]
  congr 1; funext l
  simp only [rot, Equiv.coe_fn_mk]
  rw [show I * z - I * (l : ℂ) = I * (z - l) by ring, mul_pow, mul_pow, I_sq]
  rcases eq_or_ne (z - l) 0 with h | h
  · rw [h]; simp
  rcases eq_or_ne (l : ℂ) 0 with h' | h'
  · simp [h']
  field_simp; ring

/-- The half period `h = (1 + i)/2`. -/
noncomputable def hh : ℂ := (1 + I) / 2

lemma two_hh_mem : 2 * hh ∈ Lg.lattice :=
  PeriodPair.mem_lattice.2 ⟨1, 1, by simp [Lg, hh]; ring⟩

lemma hh_notMem : hh ∉ Lg.lattice := by
  have := Lg.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := 1 / 2)
  intro h
  have h2 : ((1 / 2 : ℚ) : ℂ) * Lg.ω₁ + ((1 / 2 : ℚ) : ℂ) * Lg.ω₂ ∈ Lg.lattice := by
    convert h using 1; simp [Lg, hh]; ring
  have := (this.1 h2).1
  norm_num at this

lemma I_mul_hh : I * hh = hh - 1 := by
  simp only [hh]; ring_nf; rw [I_sq]; ring

lemma weierstrassP_hh : ℘[Lg] hh = 0 := by
  have h1 := weierstrassP_I_mul hh
  rw [I_mul_hh, sub_eq_add_neg] at h1
  have hm : (-1 : ℂ) ∈ Lg.lattice := neg_mem (by simpa [Lg] using Lg.ω₁_mem_lattice)
  have h2 : ℘[Lg] (hh + -1) = ℘[Lg] hh := Lg.weierstrassP_add_coe hh ⟨-1, hm⟩
  rw [h2] at h1
  linear_combination h1 / 2

lemma derivWeierstrassP_hh : ℘'[Lg] hh = 0 := by
  have h1 := Lg.derivWeierstrassP_neg hh
  have h2 : ℘'[Lg] (-hh) = ℘'[Lg] hh := by
    have := Lg.derivWeierstrassP_add_coe (-hh) ⟨2 * hh, two_hh_mem⟩
    rw [← this]; congr 1; ring
  rw [h2] at h1
  linear_combination h1 / 2

/-! ### Liouville for `Lg`-elliptic entire functions -/

lemma elliptic_const {E : ℂ → ℂ} (hE : Differentiable ℂ E)
    (hp : ∀ z w, w ∈ Lg.lattice → E (z + w) = E z) (z : ℂ) : E z = E 0 :=
  hE.apply_eq_apply_of_bounded
    (IsZLattice.isCompact_range_of_periodic Lg.lattice E hE.continuous hp).isBounded z 0

/-- Analyticity at a point is transported by a period. -/
lemma analyticAt_of_shift {E : ℂ → ℂ} {a x : ℂ} (hp : ∀ z, E (z + a) = E z)
    (h : AnalyticAt ℂ E (x + a)) : AnalyticAt ℂ E x := by
  have hf : AnalyticAt ℂ (fun z : ℂ ↦ z + a) x := by fun_prop
  have : AnalyticAt ℂ (fun z ↦ E (z + a)) x := AnalyticAt.comp (g := E) (f := fun z ↦ z + a) h hf
  simpa [hp] using this

lemma isOpen_compl_lattice : IsOpen (Lg.latticeᶜ : Set ℂ) := Lg.isClosed_lattice.isOpen_compl

lemma eventually_notMem_lattice {x : ℂ} (hx : x ∉ Lg.lattice) : ∀ᶠ z in nhds x, z ∉ Lg.lattice :=
  isOpen_compl_lattice.mem_nhds hx

lemma eventually_notMem_lattice_punctured :
    ∀ᶠ z in nhds (0 : ℂ), z ≠ 0 → z ∉ Lg.lattice := by
  filter_upwards [Lg.compl_lattice_sdiff_singleton_mem_nhds 0] with z hz hz0
  intro h; exact hz ⟨h, hz0⟩

lemma add_hh_eventually : ∀ᶠ z in nhds (0 : ℂ), z + hh ∉ Lg.lattice := by
  have : ContinuousAt (fun z : ℂ ↦ z + hh) 0 := by fun_prop
  have h := this.preimage_mem_nhds (isOpen_compl_lattice.mem_nhds (by simpa using hh_notMem))
  exact h

/-! ### The product `℘(z + h) ℘(z)` is constant -/

/-- `g z = ℘(z + h)`. -/
noncomputable def gh (z : ℂ) : ℂ := ℘[Lg] (z + hh)

lemma analyticAt_gh_of {x : ℂ} (hx : x + hh ∉ Lg.lattice) : AnalyticAt ℂ gh x := by
  have hf : AnalyticAt ℂ (fun z : ℂ ↦ z + hh) x := by fun_prop
  exact AnalyticAt.comp (g := ℘[Lg]) (f := fun z ↦ z + hh) (Lg.analyticOnNhd_weierstrassP _ hx) hf

lemma gh_zero : gh 0 = 0 := by simp [gh, weierstrassP_hh]

lemma deriv_gh_zero : deriv gh 0 = 0 := by
  have h1 : HasDerivAt (℘[Lg]) (deriv ℘[Lg] hh) hh :=
    ((Lg.analyticOnNhd_weierstrassP hh hh_notMem).differentiableAt).hasDerivAt
  have h2 : HasDerivAt (fun z ↦ ℘[Lg] (z + hh)) (deriv ℘[Lg] hh) 0 := by
    have h1' : HasDerivAt (℘[Lg]) (deriv ℘[Lg] hh) (0 + hh) := by rwa [zero_add]
    exact h1'.comp_add_const 0 hh
  have h3 : deriv gh 0 = deriv ℘[Lg] hh := h2.deriv
  rw [h3, Lg.deriv_weierstrassP, derivWeierstrassP_hh]

/-- `k` with `g z = z² k z`. -/
noncomputable def kh : ℂ → ℂ := dslope (dslope gh 0) 0

lemma gh_eq (z : ℂ) : gh z = z ^ 2 * kh z := by
  have h1 := sub_smul_dslope gh 0 z
  have h2 := sub_smul_dslope (dslope gh 0) 0 z
  rw [dslope_same, deriv_gh_zero, gh_zero] at *
  simp only [sub_zero, smul_eq_mul] at h1 h2
  rw [← h1, ← h2, kh]; ring

lemma analyticAt_kh : AnalyticAt ℂ kh 0 :=
  ((analyticAt_gh_of (by simpa using hh_notMem)).dslope 0).dslope 0

/-- `℘ = ℘[L - 0] + 1/z²`. -/
noncomputable def p0 : ℂ → ℂ := ℘[Lg - (0 : ℂ)]

lemma weierstrassP_eq_p0 (z : ℂ) : ℘[Lg] z = p0 z + 1 / z ^ 2 := by
  have := Lg.weierstrassPExcept_def ⟨0, zero_mem _⟩ z
  simp only [p0] at *
  rw [this]; simp

lemma analyticAt_p0 : AnalyticAt ℂ p0 0 := Lg.analyticAt_weierstrassPExcept 0

lemma p0_zero : p0 0 = 0 := by simp [p0]

/-- The local analytic expression of `℘(z+h)℘(z)` at `0`. -/
noncomputable def Ah (z : ℂ) : ℂ := kh z * (z ^ 2 * p0 z + 1)

lemma Q_eq_Ah {z : ℂ} (hz : z ≠ 0) : ℘[Lg] (z + hh) * ℘[Lg] z = Ah z := by
  rw [show ℘[Lg] (z + hh) = gh z from rfl, gh_eq, weierstrassP_eq_p0, Ah]
  field_simp

/-- The constant. -/
noncomputable def Ch : ℂ := Ah 0

lemma bad_shift_l {z w : ℂ} (hw : w ∈ Lg.lattice) :
    (z + w ∈ Lg.lattice ∨ z + w + hh ∈ Lg.lattice) ↔ (z ∈ Lg.lattice ∨ z + hh ∈ Lg.lattice) := by
  have e1 : z + w ∈ Lg.lattice ↔ z ∈ Lg.lattice := Lg.lattice.add_mem_iff_left hw
  have e2 : z + w + hh ∈ Lg.lattice ↔ z + hh ∈ Lg.lattice := by
    rw [show z + w + hh = z + hh + w by ring]; exact Lg.lattice.add_mem_iff_left hw
  rw [e1, e2]

lemma bad_shift_h {z : ℂ} :
    (z + hh ∈ Lg.lattice ∨ z + hh + hh ∈ Lg.lattice) ↔ (z ∈ Lg.lattice ∨ z + hh ∈ Lg.lattice) := by
  have : z + hh + hh ∈ Lg.lattice ↔ z ∈ Lg.lattice := by
    rw [show z + hh + hh = z + 2 * hh by ring]; exact Lg.lattice.add_mem_iff_left two_hh_mem
  rw [this, or_comm]

lemma wp_add_two_hh (z : ℂ) : ℘[Lg] (z + hh + hh) = ℘[Lg] z := by
  rw [show z + hh + hh = z + 2 * hh by ring]
  exact Lg.weierstrassP_add_coe z ⟨_, two_hh_mem⟩

/-- The extended function. -/
noncomputable def Eh (z : ℂ) : ℂ :=
  if z ∈ Lg.lattice ∨ z + hh ∈ Lg.lattice then Ch else ℘[Lg] (z + hh) * ℘[Lg] z

lemma Eh_add_l (z w : ℂ) (hw : w ∈ Lg.lattice) : Eh (z + w) = Eh z := by
  by_cases h : z ∈ Lg.lattice ∨ z + hh ∈ Lg.lattice
  · have h' := (bad_shift_l (z := z) hw).2 h
    rw [Eh, if_pos h', Eh, if_pos h]
  · have h' : ¬(z + w ∈ Lg.lattice ∨ z + w + hh ∈ Lg.lattice) := fun h'' ↦ h ((bad_shift_l hw).1 h'')
    rw [Eh, if_neg h', Eh, if_neg h,
      show z + w + hh = z + hh + w by ring, Lg.weierstrassP_add_coe _ ⟨w, hw⟩,
      Lg.weierstrassP_add_coe _ ⟨w, hw⟩]

lemma Eh_add_h (z : ℂ) : Eh (z + hh) = Eh z := by
  by_cases h : z ∈ Lg.lattice ∨ z + hh ∈ Lg.lattice
  · have h' := (bad_shift_h (z := z)).2 h
    rw [Eh, if_pos h', Eh, if_pos h]
  · have h' : ¬(z + hh ∈ Lg.lattice ∨ z + hh + hh ∈ Lg.lattice) := fun h'' ↦ h (bad_shift_h.1 h'')
    rw [Eh, if_neg h', Eh, if_neg h, wp_add_two_hh, mul_comm]

lemma Eh_eventually : Eh =ᶠ[nhds 0] Ah := by
  filter_upwards [eventually_notMem_lattice_punctured, add_hh_eventually] with z h1 h2
  by_cases hz : z = 0
  · subst hz; simp [Eh, Ch]
  · have h1 := h1 hz
    simp only [Eh, h1, h2, or_self, ite_false]
    exact Q_eq_Ah hz

lemma analyticAt_Ah : AnalyticAt ℂ Ah 0 := by
  unfold Ah
  have := analyticAt_kh; have := analyticAt_p0
  fun_prop

lemma analyticAt_Eh (x : ℂ) : AnalyticAt ℂ Eh x := by
  have h0 : AnalyticAt ℂ Eh 0 := analyticAt_Ah.congr Eh_eventually.symm
  have hL : ∀ l ∈ Lg.lattice, AnalyticAt ℂ Eh l := fun l hl ↦ by
    refine analyticAt_of_shift (a := -l) (fun z ↦ Eh_add_l z _ (neg_mem hl)) ?_
    simpa using h0
  by_cases hx : x ∈ Lg.lattice
  · exact hL x hx
  by_cases hx' : x + hh ∈ Lg.lattice
  · exact analyticAt_of_shift Eh_add_h (hL _ hx')
  · have hA : AnalyticAt ℂ (fun z ↦ ℘[Lg] (z + hh) * ℘[Lg] z) x :=
      (analyticAt_gh_of hx').mul (Lg.analyticOnNhd_weierstrassP x hx)
    refine hA.congr ?_
    have hc : ContinuousAt (fun z : ℂ ↦ z + hh) x := by fun_prop
    filter_upwards [eventually_notMem_lattice hx,
      hc.preimage_mem_nhds (isOpen_compl_lattice.mem_nhds hx')] with z h1 h2
    have h2 : z + hh ∉ Lg.lattice := h2
    simp [Eh, h1, h2]

/-- **`℘(z + h) ℘(z) = C`** for `z ∉ L`, `z + h ∉ L`. -/
theorem wp_mul_wp_hh {z : ℂ} (hz : z ∉ Lg.lattice) (hz' : z + hh ∉ Lg.lattice) :
    ℘[Lg] (z + hh) * ℘[Lg] z = Ch := by
  have hconst := elliptic_const (fun x ↦ (analyticAt_Eh x).differentiableAt) Eh_add_l z
  have h0 : Eh 0 = Ch := by simp [Eh, Ch]
  rw [h0] at hconst
  simpa [Eh, hz, hz'] using hconst

/-! ### `C ≠ 0` (identity theorem) -/

lemma countable_lattice : (Lg.lattice : Set ℂ).Countable := by
  have : Countable Lg.lattice := Lg.latticeEquivProd.toEquiv.injective.countable
  exact Set.countable_coe_iff.1 this

lemma isPreconnected_compl : IsPreconnected (Lg.latticeᶜ : Set ℂ) :=
  (countable_lattice.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected

lemma eventually_p0 : ∀ᶠ z in nhds (0 : ℂ), z ^ 2 * p0 z + 1 ≠ 0 := by
  have hc : ContinuousAt (fun z ↦ z ^ 2 * p0 z + 1) 0 := by
    have := analyticAt_p0.continuousAt; fun_prop
  have h1 : (fun z : ℂ ↦ z ^ 2 * p0 z + 1) 0 ≠ 0 := by simp
  exact hc.eventually_ne h1

lemma wp_ne_zero_of {z : ℂ} (hz : z ≠ 0) (h : z ^ 2 * p0 z + 1 ≠ 0) : ℘[Lg] z ≠ 0 := by
  rw [weierstrassP_eq_p0]; intro h0; apply h
  have : z ^ 2 * (p0 z + 1 / z ^ 2) = 0 := by rw [h0, mul_zero]
  rw [← this]; field_simp

theorem Ch_ne_zero : Ch ≠ 0 := by
  intro hC
  -- `gh` vanishes near `0`
  have hev : gh =ᶠ[nhds 0] 0 := by
    filter_upwards [eventually_notMem_lattice_punctured, add_hh_eventually, eventually_p0]
      with z h1 h2 h3
    by_cases hz : z = 0
    · subst hz; simp [gh_zero]
    have hq := wp_mul_wp_hh (h1 hz) h2
    rw [hC] at hq
    exact (mul_eq_zero.1 hq).resolve_right (wp_ne_zero_of hz h3)
  -- identity theorem on `{z | z + h ∉ L}`
  set U : Set ℂ := (fun w ↦ w - hh) '' (Lg.latticeᶜ : Set ℂ)
  have hU : IsPreconnected U := isPreconnected_compl.image _ (by fun_prop)
  have hmem : ∀ z, z ∈ U ↔ z + hh ∉ Lg.lattice := fun z ↦ by
    constructor
    · rintro ⟨w, hw, rfl⟩; simpa using hw
    · intro h; exact ⟨z + hh, h, by ring⟩
  have hA : AnalyticOnNhd ℂ gh U := fun z hz ↦ analyticAt_gh_of ((hmem z).1 hz)
  have h0U : (0 : ℂ) ∈ U := (hmem 0).2 (by simpa using hh_notMem)
  have hzero := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU h0U hev
  -- contradiction near `0`
  have hne : ∀ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ, z ≠ 0 ∧ (z ≠ 0 → z ∉ Lg.lattice) ∧
      z ^ 2 * p0 z + 1 ≠ 0 :=
    (eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
      (eventually_notMem_lattice_punctured.and eventually_p0))).mono fun z hz ↦ ⟨hz.1, hz.2⟩
  obtain ⟨w, hw0, hwL, hwp⟩ := hne.exists
  have hwU : w - hh ∈ U := (hmem _).2 (by simpa using hwL hw0)
  have := hzero hwU
  simp only [gh, sub_add_cancel, Pi.zero_apply] at this
  exact wp_ne_zero_of hw0 hwp this

/-! ### Multiplication by `1 + i` -/

lemma mul_one_add_I_mem {w : ℂ} (hw : w ∈ Lg.lattice) : (1 + I) * w ∈ Lg.lattice := by
  rw [add_mul, one_mul]; exact add_mem hw (I_mul_mem hw)

lemma I_mem : I ∈ Lg.lattice := by simpa [Lg] using Lg.ω₂_mem_lattice

lemma bad_of_mul {z : ℂ} (h : (1 + I) * z ∈ Lg.lattice) : z ∈ Lg.lattice ∨ z + hh ∈ Lg.lattice := by
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
  simp only [Lg] at hmn
  have hz : z = ((m + n : ℤ) + (n - m : ℤ) * I) / 2 := by
    have h2 : (1 + I) * (1 - I) = 2 := by ring_nf; rw [I_sq]; ring
    have : z * 2 = ((m : ℂ) * 1 + n * I) * (1 - I) := by rw [hmn, ← h2]; ring
    push_cast
    rw [eq_div_iff two_ne_zero, this]; ring_nf; rw [I_sq]; ring
  rcases Int.even_or_odd (m + n) with ⟨k, hk⟩ | ⟨k, hk⟩
  · left
    refine PeriodPair.mem_lattice.2 ⟨k, n - k, ?_⟩
    rw [hz]; simp only [Lg]
    have : (n - m : ℤ) = 2 * (n - k) := by omega
    rw [hk, this]; push_cast; ring
  · right
    refine PeriodPair.mem_lattice.2 ⟨k + 1, n - k, ?_⟩
    rw [hz, hh]; simp only [Lg]
    have : (n - m : ℤ) = 2 * (n - k) - 1 := by omega
    rw [hk, this]; push_cast; ring

/-- The difference `℘((1+i)z) - (℘(z) + ℘(z+h)) / (2i)`. -/
noncomputable def Rd (z : ℂ) : ℂ := ℘[Lg] ((1 + I) * z) - (℘[Lg] z + ℘[Lg] (z + hh)) / (2 * I)

/-- Its local analytic expression at `0`. -/
noncomputable def Bd (z : ℂ) : ℂ := p0 ((1 + I) * z) - (p0 z + gh z) / (2 * I)

lemma one_add_I_sq : (1 + I) ^ 2 = 2 * I := by ring_nf; rw [I_sq]; ring

lemma Rd_eq_Bd {z : ℂ} (hz : z ≠ 0) : Rd z = Bd z := by
  have h1 : (1 + I) * z ≠ 0 := mul_ne_zero (by
    intro h; have := congrArg Complex.re h; simp at this) hz
  rw [Rd, Bd, weierstrassP_eq_p0 ((1 + I) * z), weierstrassP_eq_p0 z,
    show ℘[Lg] (z + hh) = gh z from rfl, mul_pow, one_add_I_sq]
  field_simp
  ring

noncomputable def E2 (z : ℂ) : ℂ :=
  if z ∈ Lg.lattice ∨ z + hh ∈ Lg.lattice then 0 else Rd z

lemma Rd_add_l (z w : ℂ) (hw : w ∈ Lg.lattice) : Rd (z + w) = Rd z := by
  rw [Rd, Rd, mul_add, Lg.weierstrassP_add_coe _ ⟨_, mul_one_add_I_mem hw⟩,
    Lg.weierstrassP_add_coe _ ⟨w, hw⟩, show z + w + hh = z + hh + w by ring,
    Lg.weierstrassP_add_coe _ ⟨w, hw⟩]

lemma Rd_add_h (z : ℂ) : Rd (z + hh) = Rd z := by
  have : (1 + I) * hh = I := by simp only [hh]; ring_nf; rw [I_sq]; ring
  rw [Rd, Rd, mul_add, this, Lg.weierstrassP_add_coe _ ⟨I, I_mem⟩, wp_add_two_hh, add_comm (℘[Lg] (z + hh))]

lemma E2_add_l (z w : ℂ) (hw : w ∈ Lg.lattice) : E2 (z + w) = E2 z := by
  by_cases h : z ∈ Lg.lattice ∨ z + hh ∈ Lg.lattice
  · rw [E2, if_pos ((bad_shift_l (z := z) hw).2 h), E2, if_pos h]
  · have h' : ¬(z + w ∈ Lg.lattice ∨ z + w + hh ∈ Lg.lattice) := fun h'' ↦ h ((bad_shift_l hw).1 h'')
    rw [E2, if_neg h', E2, if_neg h, Rd_add_l z w hw]

lemma E2_add_h (z : ℂ) : E2 (z + hh) = E2 z := by
  by_cases h : z ∈ Lg.lattice ∨ z + hh ∈ Lg.lattice
  · rw [E2, if_pos ((bad_shift_h (z := z)).2 h), E2, if_pos h]
  · have h' : ¬(z + hh ∈ Lg.lattice ∨ z + hh + hh ∈ Lg.lattice) := fun h'' ↦ h (bad_shift_h.1 h'')
    rw [E2, if_neg h', E2, if_neg h, Rd_add_h]

lemma analyticAt_Bd : AnalyticAt ℂ Bd 0 := by
  have h1 : AnalyticAt ℂ (fun z ↦ p0 ((1 + I) * z)) 0 := by
    have hf : AnalyticAt ℂ (fun z : ℂ ↦ (1 + I) * z) 0 := by fun_prop
    have hp : AnalyticAt ℂ p0 ((1 + I) * 0) := by rw [mul_zero]; exact analyticAt_p0
    exact AnalyticAt.comp (g := p0) (f := fun z ↦ (1 + I) * z) hp hf
  have h2 := analyticAt_p0
  have h3 : AnalyticAt ℂ gh 0 := analyticAt_gh_of (by rw [zero_add]; exact hh_notMem)
  exact h1.sub ((h2.fun_add h3).div_const (c := 2 * I))

lemma Bd_zero : Bd 0 = 0 := by simp [Bd, p0_zero, gh_zero]

lemma analyticAt_E2 (x : ℂ) : AnalyticAt ℂ E2 x := by
  have h0 : AnalyticAt ℂ E2 0 := by
    refine analyticAt_Bd.congr ?_
    filter_upwards [eventually_notMem_lattice_punctured, add_hh_eventually] with z h1 h2
    by_cases hz : z = 0
    · subst hz; simp [E2, Bd_zero]
    · simp only [E2, h1 hz, h2, or_self, ite_false]; exact (Rd_eq_Bd hz).symm
  have hL : ∀ l ∈ Lg.lattice, AnalyticAt ℂ E2 l := fun l hl ↦ by
    refine analyticAt_of_shift (a := -l) (fun z ↦ E2_add_l z _ (neg_mem hl)) ?_
    simpa using h0
  by_cases hx : x ∈ Lg.lattice
  · exact hL x hx
  by_cases hx' : x + hh ∈ Lg.lattice
  · exact analyticAt_of_shift E2_add_h (hL _ hx')
  · have hm : (1 + I) * x ∉ Lg.lattice := fun h ↦ (bad_of_mul h).elim hx hx'
    have hA : AnalyticAt ℂ Rd x := by
      have hf : AnalyticAt ℂ (fun z : ℂ ↦ (1 + I) * z) x := by fun_prop
      have h1 : AnalyticAt ℂ (fun z ↦ ℘[Lg] ((1 + I) * z)) x :=
        AnalyticAt.comp (g := ℘[Lg]) (f := fun z ↦ (1 + I) * z)
          (Lg.analyticOnNhd_weierstrassP _ hm) hf
      have h2 := Lg.analyticOnNhd_weierstrassP x hx
      have h3 : AnalyticAt ℂ (fun z ↦ ℘[Lg] (z + hh)) x := analyticAt_gh_of hx'
      exact h1.sub ((h2.fun_add h3).div_const (c := 2 * I))
    refine hA.congr ?_
    have hc : ContinuousAt (fun z : ℂ ↦ z + hh) x := by fun_prop
    filter_upwards [eventually_notMem_lattice hx,
      hc.preimage_mem_nhds (isOpen_compl_lattice.mem_nhds hx')] with z h1 h2
    have h2 : z + hh ∉ Lg.lattice := h2
    simp [E2, h1, h2]

/-- **`℘((1+i) z) = (℘(z) + ℘(z+h)) / (2i)`** off the bad set. -/
theorem wp_one_add_I {z : ℂ} (hz : z ∉ Lg.lattice) (hz' : z + hh ∉ Lg.lattice) :
    ℘[Lg] ((1 + I) * z) = (℘[Lg] z + ℘[Lg] (z + hh)) / (2 * I) := by
  have hconst := elliptic_const (fun x ↦ (analyticAt_E2 x).differentiableAt) E2_add_l z
  have h0 : E2 0 = 0 := by simp [E2]
  rw [h0] at hconst
  have : Rd z = 0 := by simpa [E2, hz, hz'] using hconst
  rw [Rd, sub_eq_zero] at this
  exact this

/-- **The `[1+i]` formula**: `℘((1+i)z) = (℘(z) + C/℘(z)) / (2i)`. -/
theorem wp_one_add_I' {z : ℂ} (hz : z ∉ Lg.lattice) (hz' : z + hh ∉ Lg.lattice) :
    ℘[Lg] z ≠ 0 ∧ ℘[Lg] ((1 + I) * z) = (℘[Lg] z + Ch / ℘[Lg] z) / (2 * I) := by
  have hq := wp_mul_wp_hh hz hz'
  have hne : ℘[Lg] z ≠ 0 := by
    intro h; rw [h, mul_zero] at hq; exact Ch_ne_zero hq.symm
  refine ⟨hne, ?_⟩
  rw [wp_one_add_I hz hz', ← hq]
  field_simp

/-! ### Normalisation and periodic points of `φ(x) = -i (x² - 1)/(2x)` -/

/-- `cc² = -C`. -/
noncomputable def cc : ℂ := (-Ch) ^ ((2 : ℕ)⁻¹ : ℂ)

lemma cc_sq : cc ^ 2 = -Ch := Complex.cpow_nat_inv_pow _ (by norm_num)

lemma cc_ne_zero : cc ≠ 0 := by
  intro h; have := cc_sq; rw [h] at this; exact Ch_ne_zero (by linear_combination this)

/-- The normalised `x`-coordinate. -/
noncomputable def xw (z : ℂ) : ℂ := ℘[Lg] z / cc

/-- Track B's `phi I`. -/
noncomputable def phiI (x : ℂ) : ℂ := -I * (x ^ 2 - 1) / (2 * x)

theorem xw_one_add_I {z : ℂ} (hz : z ∉ Lg.lattice) (hz' : z + hh ∉ Lg.lattice) :
    xw z ≠ 0 ∧ xw ((1 + I) * z) = phiI (xw z) := by
  obtain ⟨hne, h⟩ := wp_one_add_I' hz hz'
  have hc := cc_ne_zero
  refine ⟨div_ne_zero hne hc, ?_⟩
  rw [xw, h, phiI, xw]
  have hC : Ch = -cc ^ 2 := by rw [cc_sq]; ring
  rw [hC]
  field_simp
  ring_nf
  rw [I_sq]; ring

lemma one_sub_I_mul_mem {w : ℂ} (hw : w ∈ Lg.lattice) : (1 - I) * w ∈ Lg.lattice := by
  have h3 : I * (I * (I * w)) = -(I * w) := by rw [← mul_assoc, I_mul_I]; ring
  rw [show (1 - I) * w = w + I * (I * (I * w)) by rw [h3]; ring]; exact add_mem hw (I_mul_mem (I_mul_mem (I_mul_mem hw)))

lemma pow_mul_mem (k : ℕ) {w : ℂ} (hw : w ∈ Lg.lattice) : (1 - I) ^ k * w ∈ Lg.lattice := by
  induction k generalizing w with
  | zero => simpa using hw
  | succ k ih => rw [pow_succ, mul_assoc]; exact ih (one_sub_I_mul_mem hw)

lemma natCast_mul_mem (n : ℤ) {w : ℂ} (hw : w ∈ Lg.lattice) : (n : ℂ) * w ∈ Lg.lattice := by
  have := Submodule.smul_mem Lg.lattice n hw
  simpa [zsmul_eq_mul] using this

/-- Orbit points of a `Δ`-division point (`Δ` odd) stay off the bad set. -/
lemma orbit_good {Δ : ℕ} (hΔ : Odd Δ) {z : ℂ} (hz : (Δ : ℂ) * z ∈ Lg.lattice)
    (hz0 : z ∉ Lg.lattice) (k : ℕ) :
    (1 + I) ^ k * z ∉ Lg.lattice ∧ (1 + I) ^ k * z + hh ∉ Lg.lattice := by
  have key : 2 * ((1 + I) ^ k * z) ∈ Lg.lattice → False := by
    intro h
    have h1 := pow_mul_mem k h
    have e : (1 - I) ^ k * (2 * ((1 + I) ^ k * z)) = ((2 ^ (k + 1) : ℤ) : ℂ) * z := by
      have : (1 - I) ^ k * (1 + I) ^ k = 2 ^ k := by
        rw [← mul_pow]; congr 1; ring_nf; rw [I_sq]; ring
      push_cast
      calc (1 - I) ^ k * (2 * ((1 + I) ^ k * z)) = 2 * ((1 - I) ^ k * (1 + I) ^ k) * z := by ring
        _ = _ := by rw [this]; ring
    rw [e] at h1
    have hcop : IsCoprime ((2 ^ (k + 1) : ℤ)) (Δ : ℤ) := by
      apply IsCoprime.pow_left
      rw [Int.isCoprime_iff_gcd_eq_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl,
        Int.gcd_natCast_natCast]
      exact Nat.coprime_two_left.2 hΔ
    obtain ⟨a, b, hab⟩ := hcop
    have : z = (a : ℂ) * (((2 ^ (k + 1) : ℤ) : ℂ) * z) + (b : ℂ) * ((Δ : ℂ) * z) := by
      have hab' : ((a * 2 ^ (k + 1) + b * Δ : ℤ) : ℂ) = 1 := by rw [hab]; simp
      push_cast at hab' ⊢
      linear_combination -z * hab'
    apply hz0; rw [this]
    have hΔz : ((Δ : ℤ) : ℂ) * z ∈ Lg.lattice := by simpa using hz
    exact add_mem (natCast_mul_mem a h1) (natCast_mul_mem b (by simpa using hz))
  refine ⟨fun h ↦ key ?_, fun h ↦ key ?_⟩
  · have := natCast_mul_mem 2 h; simpa using this
  · have h2 := natCast_mul_mem 2 h
    have : (2 : ℂ) * ((1 + I) ^ k * z) = ((2 : ℤ) : ℂ) * ((1 + I) ^ k * z + hh) - 2 * hh := by
      push_cast; ring
    rw [this]; exact sub_mem h2 two_hh_mem

lemma iterate_xw {Δ : ℕ} (hΔ : Odd Δ) {z : ℂ} (hz : (Δ : ℂ) * z ∈ Lg.lattice)
    (hz0 : z ∉ Lg.lattice) (n : ℕ) : phiI^[n] (xw z) = xw ((1 + I) ^ n * z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    obtain ⟨h1, h2⟩ := orbit_good hΔ hz hz0 n
    rw [(xw_one_add_I h1 h2).2.symm, pow_succ]; ring_nf

/-- **`x(z)` is a periodic point of `φ`** for every non-zero `Δ`-division point `z`, `Δ` odd. -/
theorem xw_periodic {Δ : ℕ} (hΔ : Odd Δ) {z : ℂ} (hz : (Δ : ℂ) * z ∈ Lg.lattice)
    (hz0 : z ∉ Lg.lattice) :
    xw z ≠ 0 ∧ 0 < 8 * Δ.totient ∧ phiI^[8 * Δ.totient] (xw z) = xw z := by
  have hΔ0 : 0 < Δ := hΔ.pos
  obtain ⟨g1, g2⟩ := orbit_good hΔ hz hz0 0
  simp only [pow_zero, one_mul] at g1 g2
  refine ⟨(xw_one_add_I g1 g2).1, by have := Nat.totient_pos.2 hΔ0; omega, ?_⟩
  rw [iterate_xw hΔ hz hz0, pow_mul]
  have h16 : (1 + I) ^ 8 = 16 := by
    rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, one_add_I_sq, mul_pow,
      show (I : ℂ) ^ 4 = (I ^ 2) ^ 2 by ring, I_sq]; norm_num
  rw [h16]
  have hcop16 : Nat.Coprime 16 Δ := by
    have := Nat.Coprime.pow_left 4 (Nat.coprime_two_left.2 hΔ); norm_num at this; exact this
  have hmod : 16 ^ Δ.totient ≡ 1 [MOD Δ] := Nat.ModEq.pow_totient hcop16
  have hle : 1 ≤ 16 ^ Δ.totient := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hle).1 hmod.symm
  have hq' : (16 : ℂ) ^ Δ.totient - 1 = (Δ : ℂ) * ((q : ℤ) : ℂ) := by
    have := congrArg (Nat.cast : ℕ → ℂ) hq
    push_cast [Nat.cast_sub hle] at this
    simpa using this
  have e : (16 : ℂ) ^ Δ.totient * z = z + ((q : ℤ) : ℂ) * ((Δ : ℂ) * z) := by
    linear_combination z * hq'
  rw [e, xw, xw, Lg.weierstrassP_add_coe z ⟨_, natCast_mul_mem (q : ℤ) hz⟩]

end BSDTrackA.ZhaoW
