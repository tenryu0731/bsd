import BSDTrackA.ZhaoZeta

/-!
# The addition theorem for `ζ`

For `a, b, a + b ∉ L`: `(ζ(a+b) - ζ(a) - ζ(b)) (℘(a) - ℘(b)) = (℘'(a) - ℘'(b)) / 2`.
Proof: the left minus right side, extended across `L` and `-b + L`, is an entire `L`-periodic
function (local expansions via `dslope`), hence constant; its value at `a = -b` is `0`.
-/

open Complex Filter Topology PeriodPair

noncomputable section

namespace BSDTrackA.WZeta

open scoped Classical

variable (L : PeriodPair) (b : ℂ)

lemma elliptic_const' {E : ℂ → ℂ} (hE : Differentiable ℂ E)
    (hp : ∀ z w, w ∈ L.lattice → E (z + w) = E z) (z w : ℂ) : E z = E w :=
  hE.apply_eq_apply_of_bounded
    (IsZLattice.isCompact_range_of_periodic L.lattice E hE.continuous hp).isBounded z w

lemma analyticAt_of_shift' {E : ℂ → ℂ} {a x : ℂ} (hp : ∀ z, E (z + a) = E z)
    (h : AnalyticAt ℂ E (x + a)) : AnalyticAt ℂ E x := by
  have hf : AnalyticAt ℂ (fun z : ℂ ↦ z + a) x := by fun_prop
  have : AnalyticAt ℂ (fun z ↦ E (z + a)) x := AnalyticAt.comp (g := E) (f := fun z ↦ z + a) h hf
  simpa [hp] using this

/-- The defect function. -/
def Gf (a : ℂ) : ℂ :=
  (zeta L (a + b) - zeta L a - zeta L b) * (℘[L] a - ℘[L] b) - (℘'[L] a - ℘'[L] b) / 2

/-! #### Local expression at `a = 0` -/

def fz (a : ℂ) : ℂ := zeta L (a + b) - zeta L b
def kz : ℂ → ℂ := dslope (fz L b) 0
def k1 : ℂ → ℂ := dslope (kz L b) 0
def mz : ℂ → ℂ := dslope (dslope (zetaExcept L 0) 0) 0
def p1 : ℂ → ℂ := dslope (℘[L - (0 : ℂ)]) 0

variable {b}

lemma fz_eq (a : ℂ) : fz L b a = a * kz L b a := by
  have := sub_smul_dslope (fz L b) 0 a
  simp only [sub_zero, smul_eq_mul, fz, zero_add, sub_self] at this
  rw [kz, this]; rfl

lemma kz_zero (hb : b ∉ L.lattice) : kz L b 0 = -℘[L] b := by
  rw [kz, dslope_same]
  have h : HasDerivAt (zeta L) (-℘[L] b) (0 + b) := by
    have := ((analyticAt_zeta L hb).differentiableAt).hasDerivAt
    rw [deriv_zeta L hb] at this; rwa [zero_add]
  have h2 : HasDerivAt (fz L b) (-℘[L] b) 0 := (h.comp_add_const 0 b).sub_const _
  exact h2.deriv

lemma kz_eq (hb : b ∉ L.lattice) (a : ℂ) : kz L b a = -℘[L] b + a * k1 L b a := by
  have := sub_smul_dslope (kz L b) 0 a
  simp only [sub_zero, smul_eq_mul] at this
  rw [k1, this, kz_zero L hb]; ring

lemma zeta0_eq (a : ℂ) : zetaExcept L 0 a = a ^ 2 * mz L a := by
  have h1 := sub_smul_dslope (zetaExcept L 0) 0 a
  have h2 := sub_smul_dslope (dslope (zetaExcept L 0) 0) 0 a
  rw [dslope_same, deriv_zetaExcept_zero, zetaExcept_zero] at *
  simp only [sub_zero, smul_eq_mul] at h1 h2
  rw [← h1, ← h2, mz]; ring

lemma p0_eq (a : ℂ) : ℘[L - (0 : ℂ)] a = a * p1 L a := by
  have := sub_smul_dslope (℘[L - (0 : ℂ)]) 0 a
  simp only [sub_zero, smul_eq_mul, weierstrassPExcept_zero] at this
  rw [p1, this]

lemma wp_eq0 (a : ℂ) : ℘[L] a = ℘[L - (0 : ℂ)] a + 1 / a ^ 2 := by
  have := L.weierstrassPExcept_def ⟨0, zero_mem _⟩ a
  simp only at this; rw [this]; simp

lemma dwp_eq0 (a : ℂ) : ℘'[L] a = ℘'[L - (0 : ℂ)] a - 2 / a ^ 3 := by
  have := L.derivWeierstrassPExcept_def ⟨0, zero_mem _⟩ a
  simp only at this; rw [this]; simp

variable (b) in
def A0 (a : ℂ) : ℂ :=
  a * kz L b a * ℘[L - (0 : ℂ)] a - a * kz L b a * ℘[L] b - zetaExcept L 0 a * ℘[L - (0 : ℂ)] a +
    zetaExcept L 0 a * ℘[L] b - ℘'[L - (0 : ℂ)] a / 2 + ℘'[L] b / 2 + k1 L b a - mz L a - p1 L a

lemma Gf_eq_A0 (hb : b ∉ L.lattice) {a : ℂ} (ha : a ≠ 0) : Gf L b a = A0 L b a := by
  have e1 : zeta L (a + b) - zeta L a - zeta L b = a * kz L b a - zetaExcept L 0 a - 1 / a := by
    rw [← fz_eq, fz, zeta_eq_zeta0 L a]; ring
  rw [Gf, e1, wp_eq0 L a, dwp_eq0 L a, A0]
  rw [kz_eq L hb a, zeta0_eq L a, p0_eq L a]
  field_simp
  ring

lemma analyticAt_A0 (hb : b ∉ L.lattice) : AnalyticAt ℂ (A0 L b) 0 := by
  have hf : AnalyticAt ℂ (fz L b) 0 := by
    have h1 : AnalyticAt ℂ (fun a ↦ zeta L (a + b)) 0 := by
      have hf : AnalyticAt ℂ (fun z : ℂ ↦ z + b) 0 := by fun_prop
      exact AnalyticAt.comp (g := zeta L) (f := fun z ↦ z + b)
        (by rw [zero_add]; exact analyticAt_zeta L hb) hf
    exact h1.sub analyticAt_const
  have hk : AnalyticAt ℂ (kz L b) 0 := hf.dslope 0
  have hk1 : AnalyticAt ℂ (k1 L b) 0 := hk.dslope 0
  have hz0 := analyticAt_zetaExcept L 0
  have hm : AnalyticAt ℂ (mz L) 0 := (hz0.dslope 0).dslope 0
  have hp0 : AnalyticAt ℂ (℘[L - (0 : ℂ)]) 0 := L.analyticAt_weierstrassPExcept 0
  have hp1 : AnalyticAt ℂ (p1 L) 0 := hp0.dslope 0
  have hq0 : AnalyticAt ℂ (℘'[L - (0 : ℂ)]) 0 := L.analyticAt_derivWeierstrassPExcept 0
  unfold A0
  fun_prop

/-! #### Local expression at `a = -b` -/

variable (b) in
def dd : ℂ → ℂ := dslope (℘[L]) (-b)

lemma wp_sub_eq (a : ℂ) : ℘[L] a - ℘[L] b = (a + b) * dd L b a := by
  have := sub_smul_dslope (℘[L]) (-b) a
  rw [L.weierstrassP_neg, smul_eq_mul, sub_neg_eq_add] at this
  rw [dd, this]

variable (b) in
def B0 (a : ℂ) : ℂ :=
  (zetaExcept L 0 (a + b) - zeta L a - zeta L b) * (a + b) * dd L b a + dd L b a -
    (℘'[L] a - ℘'[L] b) / 2

lemma Gf_eq_B0 {a : ℂ} (ha : a + b ≠ 0) : Gf L b a = B0 L b a := by
  rw [Gf, zeta_eq_zeta0 L (a + b), wp_sub_eq L a, B0]
  field_simp
  ring

lemma B0_neg (hb : b ∉ L.lattice) : B0 L b (-b) = 0 := by
  have hnb : -b ∉ L.lattice := fun h ↦ hb (by simpa using neg_mem h)
  have hd : dd L b (-b) = ℘'[L] (-b) := by
    rw [dd, dslope_same, L.deriv_weierstrassP]
  rw [B0, hd, L.derivWeierstrassP_neg]
  ring

lemma analyticAt_B0 (hb : b ∉ L.lattice) : AnalyticAt ℂ (B0 L b) (-b) := by
  have hnb : -b ∉ L.lattice := fun h ↦ hb (by simpa using neg_mem h)
  have h1 : AnalyticAt ℂ (fun a ↦ zetaExcept L 0 (a + b)) (-b) := by
    have hf : AnalyticAt ℂ (fun z : ℂ ↦ z + b) (-b) := by fun_prop
    exact AnalyticAt.comp (g := zetaExcept L 0) (f := fun z ↦ z + b)
      (by rw [neg_add_cancel]; exact analyticAt_zetaExcept L 0) hf
  have h2 := analyticAt_zeta L hnb
  have h3 : AnalyticAt ℂ (dd L b) (-b) := (L.analyticOnNhd_weierstrassP _ hnb).dslope _
  have h4 : AnalyticAt ℂ (℘'[L]) (-b) := L.analyticOnNhd_derivWeierstrassP _ hnb
  unfold B0
  fun_prop

/-! #### The global argument -/

variable (b) in
def Gx (a : ℂ) : ℂ :=
  if a ∈ L.lattice then A0 L b 0 else if a + b ∈ L.lattice then 0 else Gf L b a

lemma Gf_add_coe (hb : b ∉ L.lattice) {a : ℂ} (ha : a ∉ L.lattice) (hab : a + b ∉ L.lattice)
    (l : L.lattice) : Gf L b (a + l) = Gf L b a := by
  obtain ⟨η, hη⟩ := zeta_add_coe L l
  rw [Gf, Gf, show a + l + b = a + b + l by ring, hη _ hab, hη _ ha, L.weierstrassP_add_coe,
    L.derivWeierstrassP_add_coe]
  ring

lemma Gx_add (hb : b ∉ L.lattice) (a w : ℂ) (hw : w ∈ L.lattice) : Gx L b (a + w) = Gx L b a := by
  have e1 : a + w ∈ L.lattice ↔ a ∈ L.lattice := L.lattice.add_mem_iff_left hw
  have e2 : a + w + b ∈ L.lattice ↔ a + b ∈ L.lattice := by
    rw [show a + w + b = a + b + w by ring]; exact L.lattice.add_mem_iff_left hw
  by_cases h1 : a ∈ L.lattice
  · rw [Gx, if_pos (e1.2 h1), Gx, if_pos h1]
  by_cases h2 : a + b ∈ L.lattice
  · rw [Gx, if_neg (fun h ↦ h1 (e1.1 h)), if_pos (e2.2 h2), Gx, if_neg h1, if_pos h2]
  · rw [Gx, if_neg (fun h ↦ h1 (e1.1 h)), if_neg (fun h ↦ h2 (e2.1 h)), Gx, if_neg h1,
      if_neg h2]
    exact Gf_add_coe L hb h1 h2 ⟨w, hw⟩

lemma analyticAt_Gf {a : ℂ} (ha : a ∉ L.lattice) (hab : a + b ∉ L.lattice) :
    AnalyticAt ℂ (Gf L b) a := by
  have h1 : AnalyticAt ℂ (fun a ↦ zeta L (a + b)) a := by
    have hf : AnalyticAt ℂ (fun z : ℂ ↦ z + b) a := by fun_prop
    exact AnalyticAt.comp (g := zeta L) (f := fun z ↦ z + b) (analyticAt_zeta L hab) hf
  have h2 := analyticAt_zeta L ha
  have h3 := L.analyticOnNhd_weierstrassP _ ha
  have h4 := L.analyticOnNhd_derivWeierstrassP _ ha
  have h5 : AnalyticAt ℂ (fun a ↦ zeta L (a + b) - zeta L a - zeta L b) a :=
    (h1.fun_sub h2).fun_sub analyticAt_const
  have h6 : AnalyticAt ℂ (fun a ↦ ℘[L] a - ℘[L] b) a := h3.fun_sub analyticAt_const
  have h7 : AnalyticAt ℂ (fun a ↦ (℘'[L] a - ℘'[L] b) / 2) a :=
    (h4.fun_sub analyticAt_const).div_const (c := 2)
  exact (h5.fun_mul h6).fun_sub h7

lemma analyticAt_Gx (hb : b ∉ L.lattice) (x : ℂ) : AnalyticAt ℂ (Gx L b) x := by
  have hnb : -b ∉ L.lattice := fun h ↦ hb (by simpa using neg_mem h)
  have hopen : IsOpen (L.latticeᶜ : Set ℂ) := L.isClosed_lattice.isOpen_compl
  -- at `0`
  have h0 : AnalyticAt ℂ (Gx L b) 0 := by
    refine (analyticAt_A0 L hb).congr ?_
    have hc : ContinuousAt (fun z : ℂ ↦ z + b) 0 := by fun_prop
    filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0,
      hc.preimage_mem_nhds (hopen.mem_nhds (by simpa using hb))] with z hz1 hz2
    have hz2 : z + b ∉ L.lattice := hz2
    by_cases hz : z = 0
    · subst hz; simp [Gx]
    · have : z ∉ L.lattice := fun h ↦ hz1 ⟨h, hz⟩
      rw [Gx, if_neg this, if_neg hz2]
      exact (Gf_eq_A0 L hb hz).symm
  -- at `-b`
  have hm : AnalyticAt ℂ (Gx L b) (-b) := by
    refine (analyticAt_B0 L hb).congr ?_
    have hc : ContinuousAt (fun z : ℂ ↦ z + b) (-b) := by fun_prop
    have hpre : (fun z : ℂ ↦ z + b) ⁻¹' (L.lattice \ {0})ᶜ ∈ 𝓝 (-b) :=
      hc.preimage_mem_nhds (by simpa using L.compl_lattice_sdiff_singleton_mem_nhds 0)
    filter_upwards [hopen.mem_nhds hnb, hpre] with z hz1 hz2
    have hz1 : z ∉ L.lattice := hz1
    by_cases hz : z + b = 0
    · have : z = -b := by linear_combination hz
      subst this
      rw [Gx, if_neg hnb, if_pos (by simp), B0_neg L hb]
    · have : z + b ∉ L.lattice := fun h ↦ hz2 ⟨h, hz⟩
      rw [Gx, if_neg hz1, if_neg this]
      exact (Gf_eq_B0 L hz).symm
  by_cases hx : x ∈ L.lattice
  · refine analyticAt_of_shift' (a := -x) (fun z ↦ Gx_add L hb z _ (neg_mem hx)) ?_
    simpa using h0
  by_cases hx' : x + b ∈ L.lattice
  · refine analyticAt_of_shift' (a := -(x + b)) (fun z ↦ Gx_add L hb z _ (neg_mem hx')) ?_
    have : x + -(x + b) = -b := by ring
    rw [this]; exact hm
  · refine (analyticAt_Gf L hx hx').congr ?_
    have hc : ContinuousAt (fun z : ℂ ↦ z + b) x := by fun_prop
    filter_upwards [hopen.mem_nhds hx, hc.preimage_mem_nhds (hopen.mem_nhds hx')] with z h1 h2
    have h1 : z ∉ L.lattice := h1
    have h2 : z + b ∉ L.lattice := h2
    rw [Gx, if_neg h1, if_neg h2]

/-- **Addition theorem for `ζ`.** -/
theorem zeta_add_theorem {a : ℂ} (ha : a ∉ L.lattice) (hb : b ∉ L.lattice)
    (hab : a + b ∉ L.lattice) :
    (zeta L (a + b) - zeta L a - zeta L b) * (℘[L] a - ℘[L] b) = (℘'[L] a - ℘'[L] b) / 2 := by
  have hnb : -b ∉ L.lattice := fun h ↦ hb (by simpa using neg_mem h)
  have hc := elliptic_const' L (fun x ↦ (analyticAt_Gx L hb x).differentiableAt)
    (Gx_add L hb) a (-b)
  rw [Gx, if_neg ha, if_neg hab, Gx, if_neg hnb, if_pos (by simp)] at hc
  rw [Gf] at hc
  linear_combination hc

end BSDTrackA.WZeta
