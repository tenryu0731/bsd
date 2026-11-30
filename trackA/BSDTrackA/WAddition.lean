import BSDTrackA.ZhaoZetaAdd

/-!
# The addition theorem for `℘` and injectivity of `℘` modulo `±`

For any period pair `L` (Track E, E-01):

* `zeta_neg`: `ζ` is odd.
* `eventually_wp_ne`: `℘` is not locally constant (`℘ - c` has isolated zeros off `L`).
* `sub_mem_of_eq`: if `℘ z = ℘ w` and `℘' z = ℘' w` (`z, w ∉ L`) then `z - w ∈ L`.
  Proof: the addition theorem for `ζ` (Track A, `zeta_add_theorem`) forces
  `ζ(z + b) - ζ(w + b)` to be constant in `b`; the pole of `ζ(z + b)` at `b = -z` is then
  impossible unless `w ≡ z`.
* `eq_or_eq_neg_of_wp_eq`: `℘ z = ℘ w ⇒ z ≡ ± w`.
* `wp_add`: the addition theorem for `℘` and `℘'` for strongly generic `z, w`, derived from the
  `ζ` addition theorem, the differential equation and Vieta (no derivative of `℘'` needed).
-/

open Complex Filter Topology PeriodPair

noncomputable section

namespace BSDTrackA.WAdd

open BSDTrackA.WZeta

variable (L : PeriodPair)

/-- `ζ` is odd. -/
lemma zeta_neg (z : ℂ) : zeta L (-z) = -zeta L z := by
  rw [zeta, zeta, ← (Equiv.neg L.lattice).tsum_eq, ← tsum_neg]
  congr 1; funext l
  simp only [Equiv.neg_apply, NegMemClass.coe_neg]
  rw [show -z - -(l : ℂ) = -(z - l) by ring, neg_sq]
  simp only [one_div, inv_neg, neg_div]
  ring

lemma eventually_notMem_punctured {l : ℂ} (_hl : l ∈ L.lattice) :
    ∀ᶠ t in 𝓝[≠] l, t ∉ L.lattice := by
  filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds l),
    self_mem_nhdsWithin] with t h1 h2
  intro ht
  exact h1 ⟨ht, h2⟩

lemma eventually_notMem {x : ℂ} (hx : x ∉ L.lattice) : ∀ᶠ t in 𝓝 x, t ∉ L.lattice :=
  L.isClosed_lattice.isOpen_compl.mem_nhds hx

/-- `℘` is unbounded near `0`. -/
lemma eventually_norm_wp_gt (M : ℝ) : ∀ᶠ t in 𝓝[≠] (0 : ℂ), M < ‖℘[L] t‖ := by
  have hc : ContinuousAt ℘[L - (0 : ℂ)] 0 := (L.analyticAt_weierstrassPExcept 0).continuousAt
  set K := ‖℘[L - (0 : ℂ)] 0‖ + 1
  have h1 : ∀ᶠ t in 𝓝 (0 : ℂ), ‖℘[L - (0 : ℂ)] t‖ < K :=
    hc.norm.eventually (gt_mem_nhds (lt_add_one _))
  have hδ : 0 < 1 / (|M| + K + 1) := by positivity
  have h2 : ∀ᶠ t in 𝓝 (0 : ℂ), ‖t‖ ^ 2 < 1 / (|M| + K + 1) := by
    have : Tendsto (fun t : ℂ ↦ ‖t‖ ^ 2) (𝓝 0) (𝓝 0) := by
      have := ((continuous_norm (E := ℂ)).pow 2).tendsto (0 : ℂ)
      convert this using 2
      simp
    exact this.eventually (gt_mem_nhds hδ)
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, self_mem_nhdsWithin]
    with t ht1 ht2 ht0
  have ht0' : t ≠ 0 := ht0
  rw [WZeta.wp_eq0 L t]
  have hpos : 0 < ‖t‖ ^ 2 := by positivity
  have hK : 0 < K := by positivity
  have hbig : |M| + K + 1 < ‖1 / t ^ 2‖ := by
    rw [norm_div, norm_one, norm_pow, lt_div_iff₀ hpos]
    rw [lt_div_iff₀ (by positivity)] at ht2
    linarith
  have h3 := norm_sub_le (℘[L - (0 : ℂ)] t + 1 / t ^ 2) (℘[L - (0 : ℂ)] t)
  rw [add_sub_cancel_left] at h3
  have := le_abs_self M
  linarith

/-- `℘ - c` has isolated zeros off the lattice. -/
lemma eventually_wp_ne {x : ℂ} (hx : x ∉ L.lattice) (c : ℂ) :
    ∀ᶠ t in 𝓝[≠] x, ℘[L] t ≠ c := by
  have ha : AnalyticAt ℂ (fun t ↦ ℘[L] t - c) x :=
    (L.analyticOnNhd_weierstrassP x hx).sub analyticAt_const
  rcases ha.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    have hU : AnalyticOnNhd ℂ (fun t ↦ ℘[L] t - c) (L.lattice : Set ℂ)ᶜ :=
      fun y hy ↦ (L.analyticOnNhd_weierstrassP y hy).sub analyticAt_const
    have heq := hU.eqOn_zero_of_preconnected_of_eventuallyEq_zero (isPreconnected_compl L) hx h
    obtain ⟨t, ht1, ht2⟩ :=
      ((eventually_norm_wp_gt L ‖c‖).and (eventually_notMem_punctured L (zero_mem _))).exists
    have := heq ht2
    simp only [Pi.zero_apply, sub_eq_zero] at this
    rw [this] at ht1
    exact lt_irrefl _ ht1
  · filter_upwards [h] with t ht
    exact sub_ne_zero.1 ht

lemma tendsto_add_punctured (z : ℂ) :
    Tendsto (fun b ↦ z + b) (𝓝[≠] (-z)) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have : Tendsto (fun b ↦ z + b) (𝓝 (-z)) (𝓝 (z + -z)) :=
      (continuous_const.add continuous_id).tendsto _
    rw [add_neg_cancel] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with b hb
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hb ⊢
    intro h
    exact hb (by linear_combination h)

lemma tendsto_mul_zeta : Tendsto (fun t ↦ t * zeta L t) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
  have hg : ContinuousAt (fun t ↦ t * zetaExcept L 0 t + 1) 0 :=
    (continuousAt_id.mul (analyticAt_zetaExcept L 0).continuousAt).add continuousAt_const
  have h := hg.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
  simp only [zero_mul, zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  rw [zeta_eq_zeta0 L t, mul_add, mul_one_div_cancel ht']

/-- **Injectivity**: `℘ z = ℘ w`, `℘' z = ℘' w` (off `L`) force `z ≡ w`. -/
theorem sub_mem_of_eq {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hP : ℘[L] z = ℘[L] w) (hD : ℘'[L] z = ℘'[L] w) : z - w ∈ L.lattice := by
  by_contra hzw
  have hnz : -z ∉ L.lattice := fun h ↦ hz (by simpa using neg_mem h)
  have hwz : w + -z ∉ L.lattice := by
    intro h; apply hzw
    have := neg_mem h
    rw [neg_add, neg_neg] at this
    rwa [sub_eq_add_neg, add_comm]
  have E1 : ∀ᶠ b in 𝓝[≠] (-z), b ∉ L.lattice := nhdsWithin_le_nhds (eventually_notMem L hnz)
  have E2 : ∀ᶠ b in 𝓝[≠] (-z), z + b ∉ L.lattice :=
    (tendsto_add_punctured z).eventually (eventually_notMem_punctured L (zero_mem _))
  have E3 : ∀ᶠ b in 𝓝[≠] (-z), w + b ∉ L.lattice := by
    have hc : ContinuousAt (fun b ↦ w + b) (-z) := by fun_prop
    exact nhdsWithin_le_nhds (hc.preimage_mem_nhds (eventually_notMem L hwz))
  have E4 := eventually_wp_ne L hnz (℘[L] z)
  have key : ∀ᶠ b in 𝓝[≠] (-z), (z + b) * zeta L (z + b) =
      (z + b) * (zeta L (w + b) + zeta L z - zeta L w) := by
    filter_upwards [E1, E2, E3, E4] with b h1 h2 h3 h4
    have a1 := zeta_add_theorem L (b := b) hz h1 h2
    have a2 := zeta_add_theorem L (b := b) hw h1 h3
    rw [← hP, ← hD] at a2
    have hne : ℘[L] z - ℘[L] b ≠ 0 := sub_ne_zero.2 (Ne.symm h4)
    have h5 := mul_right_cancel₀ hne (a1.trans a2.symm)
    rw [show zeta L (z + b) = zeta L (w + b) + zeta L z - zeta L w by linear_combination h5]
  have lim1 : Tendsto (fun b ↦ (z + b) * zeta L (z + b)) (𝓝[≠] (-z)) (𝓝 1) :=
    (tendsto_mul_zeta L).comp (tendsto_add_punctured z)
  have lim2 : Tendsto (fun b ↦ (z + b) * (zeta L (w + b) + zeta L z - zeta L w))
      (𝓝[≠] (-z)) (𝓝 0) := by
    have hzc : ContinuousAt (fun b ↦ zeta L (w + b)) (-z) :=
      ContinuousAt.comp (g := zeta L) (f := fun b ↦ w + b) (analyticAt_zeta L hwz).continuousAt
        (by fun_prop)
    have hc : ContinuousAt (fun b ↦ (z + b) * (zeta L (w + b) + zeta L z - zeta L w)) (-z) :=
      (continuousAt_const.add continuousAt_id).mul
        ((hzc.add continuousAt_const).sub continuousAt_const)
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {-z}ᶜ))
    simpa using this
  have := tendsto_nhds_unique (lim1.congr' key) lim2
  norm_num at this

/-- **`℘ z = ℘ w ⇒ z ≡ ± w`.** -/
theorem eq_or_eq_neg_of_wp_eq {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hP : ℘[L] z = ℘[L] w) : z - w ∈ L.lattice ∨ z + w ∈ L.lattice := by
  have h1 := L.derivWeierstrassP_sq z hz
  have h2 := L.derivWeierstrassP_sq w hw
  have : (℘'[L] z - ℘'[L] w) * (℘'[L] z + ℘'[L] w) = 0 := by
    rw [hP] at h1; linear_combination h1 - h2
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (sub_mem_of_eq L hz hw hP (sub_eq_zero.1 h))
  · right
    have hw' : -w ∉ L.lattice := fun h ↦ hw (by simpa using neg_mem h)
    have := sub_mem_of_eq L hz hw' (by rw [L.weierstrassP_neg]; exact hP)
      (by rw [L.derivWeierstrassP_neg]; linear_combination h)
    simpa [sub_neg_eq_add] using this

lemma vieta_aux {p q d e R X Y g₂ g₃ : ℂ} (hR : 2 * R * (p - q) = d - e)
    (hY : Y = -e - 2 * R * (X - q)) (hX : Y ^ 2 = 4 * X ^ 3 - g₂ * X - g₃)
    (hp : d ^ 2 = 4 * p ^ 3 - g₂ * p - g₃) (hq : e ^ 2 = 4 * q ^ 3 - g₂ * q - g₃) :
    4 * (p - q) * (X - q) * (X - p) * (X - (R ^ 2 - p - q)) = 0 := by
  linear_combination (p - q) * (-hX + (Y - e - 2 * R * (X - q)) * hY) -
    (X - q) * (-hp - (d + e + 2 * R * (p - q)) * hR) + (X - p) * (-hq)

/-- The slope `R = (℘' z - ℘' w) / (2 (℘ z - ℘ w))`. -/
def slopeW (z w : ℂ) : ℂ := (℘'[L] z - ℘'[L] w) / (2 * (℘[L] z - ℘[L] w))

/-- **Addition theorem for `℘` and `℘'`** for strongly generic `z, w`. -/
theorem wp_add {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) (hzw : z + w ∉ L.lattice)
    (hsub : z - w ∉ L.lattice) (h1 : z + w + w ∉ L.lattice) (h2 : z + z + w ∉ L.lattice) :
    ℘[L] z ≠ ℘[L] w ∧
    ℘[L] (z + w) = slopeW L z w ^ 2 - ℘[L] z - ℘[L] w ∧
    ℘'[L] (z + w) = -℘'[L] w - 2 * slopeW L z w * (℘[L] (z + w) - ℘[L] w) ∧
    zeta L (z + w) - zeta L z - zeta L w = slopeW L z w := by
  have hne : ℘[L] z ≠ ℘[L] w := by
    intro h
    rcases eq_or_eq_neg_of_wp_eq L hz hw h with h' | h'
    · exact hsub h'
    · exact hzw h'
  have hpq : ℘[L] z - ℘[L] w ≠ 0 := sub_ne_zero.2 hne
  have hR : 2 * slopeW L z w * (℘[L] z - ℘[L] w) = ℘'[L] z - ℘'[L] w := by
    rw [slopeW]; field_simp
  have hZ := zeta_add_theorem L (b := w) hz hw hzw
  have hZR : zeta L (z + w) - zeta L z - zeta L w = slopeW L z w := by
    rw [slopeW, eq_div_iff (mul_ne_zero two_ne_zero hpq)]
    linear_combination 2 * hZ
  have hnw : -w ∉ L.lattice := fun h ↦ hw (by simpa using neg_mem h)
  have hZ2 := zeta_add_theorem L (b := -w) hzw hnw (by simpa using hz)
  simp only [add_neg_cancel_right, zeta_neg, L.weierstrassP_neg, L.derivWeierstrassP_neg] at hZ2
  have hY : ℘'[L] (z + w) = -℘'[L] w - 2 * slopeW L z w * (℘[L] (z + w) - ℘[L] w) := by
    linear_combination -2 * hZ2 - 2 * (℘[L] (z + w) - ℘[L] w) * hZR
  have key := vieta_aux hR hY (L.derivWeierstrassP_sq (z + w) hzw)
    (L.derivWeierstrassP_sq z hz) (L.derivWeierstrassP_sq w hw)
  have hXq : ℘[L] (z + w) - ℘[L] w ≠ 0 := by
    intro h
    rcases eq_or_eq_neg_of_wp_eq L hzw hw (sub_eq_zero.1 h) with h' | h'
    · exact hz (by simpa using h')
    · exact h1 h'
  have hXp : ℘[L] (z + w) - ℘[L] z ≠ 0 := by
    intro h
    rcases eq_or_eq_neg_of_wp_eq L hzw hz (sub_eq_zero.1 h) with h' | h'
    · exact hw (by simpa using h')
    · exact h2 (by convert h' using 1; ring)
  have h4 : (4 : ℂ) * (℘[L] z - ℘[L] w) * (℘[L] (z + w) - ℘[L] w) * (℘[L] (z + w) - ℘[L] z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpq) hXq) hXp
  have := (mul_eq_zero.1 key).resolve_left h4
  exact ⟨hne, by linear_combination this, hY, hZR⟩

end BSDTrackA.WAdd
