import BSDTrackA.WSum

/-!
# The Galois argument: `S = 0` as soon as `|S|` is small

Track E (E-01).  Let `x₀ + i y₀ ↦ Φ(1/164)` and `K = ℚ(i, x₀, y₀) ⊂ ℂ` (a number field).  All
`164`-division points are `m P₀ + n [i] P₀` with `P₀ = (x₀, y₀) ∈ E(K)`, so

`γ = C Σ_p Ψ(p) Σ_{k<164} λ(R_{(k+i)p}, R_p) ∈ K`

and `ι(γ) = C · (-164/v) · S` (`WSum.sum_twist` with `ε = 1`, `β = 1`).  For any embedding
`σ : K → ℂ`, `σ(P₀) = Φ(β/164)` for some `β ∈ ℤ[i]` and `σ(i) = ε i`; since `σ` is injective,
`p ↦ β p^ε` is injective mod `164`, and `WSum.sum_twist` gives `|σ(γ)| = |ι(γ)|`.  As `γ` is an
algebraic integer (`WIntegral`), `|ι γ| < 1` forces `N_{K/ℚ}(γ) = 0`, so `γ = 0` and `S = 0`.

No reciprocity law is used: only that `σ` commutes with the group law and with `[i]`.
-/

open Complex PeriodPair WeierstrassCurve

noncomputable section

namespace BSDTrackA.WGal

open BSDTrackA.WUnif BSDTrackA.WAdd BSDTrackA.ZhaoW BSDTrackA.WInt BSDTrackA.WEstar
open BSDTrackA.WSum BSDTrackA.Family BSDTrackA.TwistCRT
open scoped ComplexConjugate

/-! ### The norm argument -/

theorem eq_zero_of_conj_lt (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (γ : K)
    (hint : IsIntegral ℤ γ) (h : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ γ‖ < 1) : γ = 0 := by
  classical
  have hN := Algebra.norm_eq_prod_embeddings ℚ ℂ γ
  have hNi : IsIntegral ℤ (Algebra.norm ℚ γ) := Algebra.isIntegral_norm ℚ hint
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 hNi
  have hlt : ‖(algebraMap ℚ ℂ) (Algebra.norm ℚ γ)‖ < 1 := by
    rw [hN, norm_prod]
    let ι : K →ₐ[ℚ] ℂ := K.val
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ι)]
    have h1 : ∏ σ ∈ Finset.univ.erase ι, ‖σ γ‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun σ _ ↦ (h σ).le)
    calc ‖ι γ‖ * ∏ σ ∈ Finset.univ.erase ι, ‖σ γ‖ ≤ ‖ι γ‖ * 1 :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact h ι
  rw [← hm] at hlt
  have hm0 : m = 0 := by
    have : ‖((m : ℚ) : ℂ)‖ < 1 := by simpa using hlt
    rw [show ((m : ℚ) : ℂ) = (m : ℂ) by push_cast; rfl, Complex.norm_intCast] at this
    have : |m| < 1 := by exact_mod_cast this
    rw [abs_lt] at this; omega
  rw [hm0] at hm
  have : Algebra.norm ℚ γ = 0 := by rw [← hm]; simp
  exact Algebra.norm_eq_zero_iff.1 this

/-! ### The field `K` -/

def z0 : ℂ := zi 1 0

lemma z0_notMem : z0 ∉ Lg.lattice := by
  rw [z0, zi_mem_iff]; rintro ⟨h, -⟩; norm_num at h

lemma z0_164 : (164 : ℂ) * z0 ∈ Lg.lattice := zi_lattice_mul 1 0

def x0 : ℂ := xF z0
def y0 : ℂ := yF z0

lemma isIntegral_rat_of_int {x : ℂ} (h : IsIntegral ℤ x) : IsIntegral ℚ x := h.tower_top

lemma isIntegral_x0 : IsIntegral ℚ x0 := by
  have h := isIntegral_rat_of_int (isIntegral_C_mul_xF z0_notMem z0_164)
  have hc : IsIntegral ℚ (algebraMap ℚ ℂ ((2 ^ 20 - 1 : ℚ)⁻¹)) := isIntegral_algebraMap
  have h0 : (2 : ℂ) ^ 20 - 1 ≠ 0 := by norm_num
  have e : x0 = algebraMap ℚ ℂ ((2 ^ 20 - 1 : ℚ)⁻¹) * (Cc * xF z0) := by
    rw [x0, Cc, map_inv₀, map_sub, map_pow, map_ofNat, map_one]
    field_simp
  rw [e]; exact hc.mul h

lemma isIntegral_y0 : IsIntegral ℚ y0 := by
  refine IsIntegral.of_pow (n := 2) two_pos ?_
  rw [y0, coords_eq z0_notMem]
  exact (isIntegral_x0.pow 3).sub isIntegral_x0

def K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({I, x0, y0} : Set ℂ)

instance : FiniteDimensional ℚ K := by
  refine IntermediateField.finiteDimensional_adjoin fun x hx ↦ ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact isIntegral_rat_of_int isIntegral_I
  · exact isIntegral_x0
  · exact isIntegral_y0

def Ik : K := ⟨I, IntermediateField.subset_adjoin _ _ (by simp)⟩
def x0k : K := ⟨x0, IntermediateField.subset_adjoin _ _ (by simp)⟩
def y0k : K := ⟨y0, IntermediateField.subset_adjoin _ _ (by simp)⟩

/-- The inclusion. -/
def ι : K →ₐ[ℚ] ℂ := K.val

lemma ι_injective : Function.Injective ι := Subtype.val_injective

/-! ### Points -/

abbrev PtK := (E1.baseChange K).toAffine.Point
abbrev PtC := (E1.baseChange ℂ).toAffine.Point

def xc {F : Type*} [Field F] [Algebra ℚ F] : (E1.baseChange F).toAffine.Point → F
  | .zero => 0
  | .some x _ _ => x

def yc {F : Type*} [Field F] [Algebra ℚ F] : (E1.baseChange F).toAffine.Point → F
  | .zero => 0
  | .some _ y _ => y

lemma xc_map (σ : K →ₐ[ℚ] ℂ) (P : PtK) : xc (Affine.Point.map σ P) = σ (xc P) := by
  cases P with
  | zero => show (0 : ℂ) = σ 0; rw [map_zero]
  | some x y h => rfl

lemma yc_map (σ : K →ₐ[ℚ] ℂ) (P : PtK) : yc (Affine.Point.map σ P) = σ (yc P) := by
  cases P with
  | zero => show (0 : ℂ) = σ 0; rw [map_zero]
  | some x y h => rfl

lemma xc_Φ {z : ℂ} (hz : z ∉ Lg.lattice) : xc (Φ z) = xF z := by rw [Φ_of_notMem hz]; rfl
lemma yc_Φ {z : ℂ} (hz : z ∉ Lg.lattice) : yc (Φ z) = yF z := by rw [Φ_of_notMem hz]; rfl

lemma eqK : y0k ^ 2 = x0k ^ 3 - x0k := Subtype.ext (by simp [y0k, x0k]; exact coords_eq z0_notMem)

lemma Ik_sq : Ik ^ 2 = -1 := Subtype.ext (by simp [Ik])

def P0 : PtK := .some x0k y0k (E1_nonsingular (E1_equation.2 eqK))

lemma eqQ : (Ik * y0k) ^ 2 = (-x0k) ^ 3 - -x0k := by
  rw [mul_pow, Ik_sq, eqK]; ring

def Q0 : PtK := .some (-x0k) (Ik * y0k) (E1_nonsingular (E1_equation.2 eqQ))

/-- `R(m, n) = m P₀ + n Q₀`. -/
def Rmn (m n : ℤ) : PtK := m • P0 + n • Q0

lemma Φ_zsmul (m : ℤ) (z : ℂ) : Φ ((m : ℂ) * z) = m • Φ z := by
  rw [← Φhom_apply, ← Φhom_apply, ← map_zsmul, zsmul_eq_mul]

lemma xF_s_mul {s : ℂ} (hs : s = I ∨ s = -I) (w : ℂ) : xF (s * w) = -xF w := by
  rcases hs with rfl | rfl
  · exact xF_I_mul w
  · rw [neg_mul, xF_neg, xF_I_mul]

lemma yF_s_mul {s : ℂ} (hs : s = I ∨ s = -I) (w : ℂ) : yF (s * w) = s * yF w := by
  rcases hs with rfl | rfl
  · exact yF_I_mul w
  · rw [neg_mul, yF_neg, yF_I_mul]; ring

lemma s_mul_notMem {s : ℂ} (hs : s = I ∨ s = -I) {w : ℂ} (hw : w ∉ Lg.lattice) :
    s * w ∉ Lg.lattice := by
  rcases hs with rfl | rfl
  · exact fun h ↦ hw ((I_mul_mem_iff w).1 h)
  · intro h; apply hw; rw [neg_mul] at h; exact (I_mul_mem_iff w).1 (by simpa using neg_mem h)

/-- The image of `R(m, n)` under an embedding. -/
lemma map_Rmn (σ : K →ₐ[ℚ] ℂ) {w : ℂ} (hw : Affine.Point.map σ P0 = Φ w)
    {s : ℂ} (hs : s = I ∨ s = -I) (hσ : σ Ik = s) (m n : ℤ) :
    Affine.Point.map σ (Rmn m n) = Φ (((m : ℂ) + n * s) * w) := by
  have hw0 : w ∉ Lg.lattice := by
    intro h
    rw [Φ_of_mem h, P0, Affine.Point.map_some] at hw
    exact Affine.Point.some_ne_zero _ hw
  have hw' := hw
  rw [P0, Affine.Point.map_some, Φ_of_notMem hw0] at hw
  simp only [Affine.Point.some.injEq] at hw
  have hQ : Affine.Point.map σ Q0 = Φ (s * w) := by
    rw [Q0, Affine.Point.map_some, Φ_of_notMem (s_mul_notMem hs hw0)]
    simp only [Affine.Point.some.injEq, map_neg, map_mul, hσ, xF_s_mul hs, yF_s_mul hs]
    exact ⟨by rw [hw.1], by rw [hw.2]⟩
  rw [Rmn, map_add, map_zsmul, map_zsmul, hw', hQ, ← Φ_zsmul, ← Φ_zsmul, ← Φ_add]
  congr 1; ring

lemma map_ι_P0 : Affine.Point.map ι P0 = Φ z0 := by
  rw [P0, Affine.Point.map_some, Φ_of_notMem z0_notMem]; rfl

lemma ι_Ik : ι Ik = I := rfl

/-- `164 P₀ = 0`. -/
lemma P0_torsion : (164 : ℤ) • P0 = 0 := by
  apply Affine.Point.map_injective (f := ι)
  rw [map_zsmul, map_ι_P0, Affine.Point.map_zero, ← Φ_zsmul]
  exact Φ_of_mem (by exact_mod_cast z0_164)

/-! ### The element `γ` -/

/-- Chord slope on points. -/
def slK {F : Type*} [Field F] [Algebra ℚ F] (P Q : (E1.baseChange F).toAffine.Point) : F :=
  (yc P - yc Q) / (xc P - xc Q)

lemma slK_map (σ : K →ₐ[ℚ] ℂ) (P Q : PtK) :
    σ (slK P Q) = slK (Affine.Point.map σ P) (Affine.Point.map σ Q) := by
  simp only [slK, map_div₀, map_sub, xc_map, yc_map]

lemma slK_Φ {z w : ℂ} (hz : z ∉ Lg.lattice) (hw : w ∉ Lg.lattice) : slK (Φ z) (Φ w) = slp z w := by
  rw [slK, xc_Φ hz, xc_Φ hw, yc_Φ hz, yc_Φ hw, slp]

/-- `Ψ` as an integer. -/
def Ψi (p : ZZ) : ℤ := Φi (rA p).1 (rA p).2 * quadraticChar (ZMod 41) ((rB p).1 ^ 2 + (rB p).2 ^ 2)

lemma Ψi_cast (p : ZZ) : (Ψi p : ℂ) = Ψn 41 p := by
  rw [Ψ_eq, jw_eq, Ψi]; push_cast; ring

def pv (p : ZZ) : ℤ × ℤ := (((p.1.val : ℕ) : ℤ), ((p.2.val : ℕ) : ℤ))

/-- `γ ∈ K`. -/
def γ : K := (2 ^ 20 - 1 : K) * ∑ p : ZZ, (Ψi p : K) * ∑ k ∈ Finset.range 164,
  slK (Rmn ((k : ℤ) * (pv p).1 - (pv p).2) ((k : ℤ) * (pv p).2 + (pv p).1)) (Rmn (pv p).1 (pv p).2)

/-! ### `σ(γ)` -/

lemma pv1 (p : ZZ) : (((pv p).1 : ℤ) : ZMod N4) = p.1 := by
  rw [pv]; simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
lemma pv2 (p : ZZ) : (((pv p).2 : ℤ) : ZMod N4) = p.2 := by
  rw [pv]; simp only [Int.cast_natCast, ZMod.natCast_zmod_val]

lemma pv_z0 (p : ZZ) : (((pv p).1 : ℂ) + (pv p).2 * I) * z0 = zi (pv p).1 (pv p).2 := by
  rw [z0, gauss_mul_zi]; simp

/-- The general formula for `σ(γ)`. -/
theorem σγ_sum (σ : K →ₐ[ℚ] ℂ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hσ : σ Ik = ε * I) {b1 b2 : ℤ}
    (hw : Affine.Point.map σ P0 = Φ (zi b1 b2)) :
    (Function.Injective fun p ↦ gm (cje ε p) ((b1 : ZMod N4), (b2 : ZMod N4))) ∧
    σ γ = Cc * ∑ p : ZZ, Ψn 41 p * Ysum ε (zp N4 (gm (cje ε p) ((b1 : ZMod N4), (b2 : ZMod N4)))) := by
  have hs : (ε : ℂ) * I = I ∨ (ε : ℂ) * I = -I := by rcases hε with rfl | rfl <;> simp
  have hs2 : ((ε : ℂ) * I) ^ 2 = -1 := by rcases hε with rfl | rfl <;> simp
  set β : ZZ := ((b1 : ZMod N4), (b2 : ZMod N4)) with hβ
  have hR := map_Rmn σ hw hs hσ
  have hpos : ∀ p : ZZ, (((pv p).1 : ℂ) + (pv p).2 * (ε * I)) * zi b1 b2 -
      zp N4 (gm (cje ε p) β) ∈ Lg.lattice := by
    intro p
    have e : (((pv p).1 : ℂ) + (pv p).2 * (ε * I)) * zi b1 b2 =
        zi ((pv p).1 * b1 - (ε * (pv p).2) * b2) ((pv p).1 * b2 + (ε * (pv p).2) * b1) := by
      rw [← gauss_mul_zi]; push_cast; ring
    rw [e]
    refine zi_sub_zp ?_ ?_
    · simp only [gm, cje, hβ]; push_cast; rw [pv1, pv2]
    · simp only [gm, cje, hβ]; push_cast; rw [pv1, pv2]
  -- injectivity
  have hinj : Function.Injective fun p ↦ gm (cje ε p) β := by
    intro p q hpq
    have hpq' : gm (cje ε p) β = gm (cje ε q) β := hpq
    have h1 : Affine.Point.map σ (Rmn (pv p).1 (pv p).2) =
        Affine.Point.map σ (Rmn (pv q).1 (pv q).2) := by
      rw [hR, hR]
      have ep := hpos p
      have eq := hpos q
      rw [hpq'] at ep
      set Ap := (((pv p).1 : ℂ) + (pv p).2 * (ε * I)) * zi b1 b2
      set Aq := (((pv q).1 : ℂ) + (pv q).2 * (ε * I)) * zi b1 b2
      have e : Ap = Aq + ((Ap - zp N4 (gm (cje ε q) β)) - (Aq - zp N4 (gm (cje ε q) β))) := by ring
      rw [e, Φ_add_coe _ (sub_mem ep eq)]
    have h2 := Affine.Point.map_injective (f := σ) h1
    have h3 := congrArg (Affine.Point.map ι) h2
    rw [map_Rmn ι map_ι_P0 (Or.inl rfl) ι_Ik, map_Rmn ι map_ι_P0 (Or.inl rfl) ι_Ik,
      pv_z0, pv_z0] at h3
    have h4 : zi ((pv p).1 - (pv q).1) ((pv p).2 - (pv q).2) ∈ Lg.lattice := by
      have e : zi ((pv p).1 - (pv q).1) ((pv p).2 - (pv q).2) =
          zi (pv p).1 (pv p).2 + -zi (pv q).1 (pv q).2 := by simp only [zi]; push_cast; ring
      rw [e, ← Φ_eq_zero_iff, Φ_add, WUnif.Φ_neg, h3, add_neg_cancel]
    obtain ⟨d1, d2⟩ := (zi_mem_iff _ _).1 h4
    have c1 := (ZMod.intCast_eq_intCast_iff_dvd_sub ((pv p).1) ((pv q).1) N4).2 (by
      rw [← neg_sub, dvd_neg]; exact d1)
    have c2 := (ZMod.intCast_eq_intCast_iff_dvd_sub ((pv p).2) ((pv q).2) N4).2 (by
      rw [← neg_sub, dvd_neg]; exact d2)
    rw [pv1, pv1] at c1
    rw [pv2, pv2] at c2
    exact Prod.ext c1 c2
  have h41 := h41_of_inj hε hinj
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  -- termwise evaluation
  have hterm : ∀ p : ZZ, σ ((Ψi p : K) * ∑ k ∈ Finset.range 164,
      slK (Rmn ((k : ℤ) * (pv p).1 - (pv p).2) ((k : ℤ) * (pv p).2 + (pv p).1))
        (Rmn (pv p).1 (pv p).2)) = Ψn 41 p * Ysum ε (zp N4 (gm (cje ε p) β)) := by
    intro p
    rw [map_mul, map_intCast, Ψi_cast]
    by_cases hp : Ψn 41 p = 0
    · simp [hp]
    set q := gm (cje ε p) β
    have hjq : jw 41 (rB q) ≠ 0 := by
      have hp' : Ψn 41 (cje ε p) ≠ 0 := by rwa [Ψ_cje hε]
      rw [Ψ_eq] at hp'
      simp only [q, rB_gm, jw_gm]
      exact mul_ne_zero (right_ne_zero_of_mul hp') h41
    have hc : ∀ t : ℤ, ((t : ℂ) + ε * I) * zp N4 q ∉ Lg.lattice := fun t ↦ by
      rw [zp_eq]; exact cond_notMem hε2 (not_dvd_of_jw hjq)
    have hq0 : zp N4 q ∉ Lg.lattice := by
      intro h; apply hc 0
      have := I_mul_mem (natCast_mul_mem ε h)
      convert this using 1; push_cast; ring
    have hl := hpos p
    set A := (((pv p).1 : ℂ) + (pv p).2 * (ε * I)) * zi b1 b2
    rw [map_sum, Ysum]
    refine congrArg (fun t ↦ Ψn 41 p * t) (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [slK_map, hR, hR]
    have e2 : ((((k : ℤ) * (pv p).1 - (pv p).2 : ℤ) : ℂ) +
        (((k : ℤ) * (pv p).2 + (pv p).1 : ℤ) : ℂ) * (ε * I)) * zi b1 b2 =
        (((k : ℤ) : ℂ) + ε * I) * zp N4 q + (((k : ℤ) : ℂ) + ε * I) * (A - zp N4 q) := by
      simp only [A]; push_cast
      linear_combination (-((pv p).2 : ℂ) * zi b1 b2) * hs2
    have hl2 : (((k : ℤ) : ℂ) + ε * I) * (A - zp N4 q) ∈ Lg.lattice := gmul_mem k ε hl
    have e1 : (((pv p).1 : ℂ) + (pv p).2 * (ε * I)) * zi b1 b2 = zp N4 q + (A - zp N4 q) := by
      simp only [A]; ring
    rw [e2, Φ_add_coe _ hl2, e1, Φ_add_coe _ hl, slK_Φ (hc k) hq0]
  refine ⟨hinj, ?_⟩
  rw [γ, map_mul, map_sum, Finset.sum_congr rfl fun p _ ↦ hterm p]
  have hC : σ (2 ^ 20 - 1 : K) = Cc := by rw [map_sub, map_pow, map_ofNat, map_one, Cc]
  rw [hC]

theorem σγ_eq (σ : K →ₐ[ℚ] ℂ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hσ : σ Ik = ε * I) {b1 b2 : ℤ}
    (hw : Affine.Point.map σ P0 = Φ (zi b1 b2)) :
    σ γ = Cc * (-164 / vS * (jw 41 (rB ((b1 : ZMod N4), (b2 : ZMod N4))) *
      uC (tab (rA ((b1 : ZMod N4), (b2 : ZMod N4))).1 (rA ((b1 : ZMod N4), (b2 : ZMod N4))).2) * S)) := by
  obtain ⟨hinj, h⟩ := σγ_sum σ hε hσ hw
  rw [h, sum_twist hε hinj]

/-! ### Integrality of `γ` -/

lemma isIntegral_Ysum {q : ZZ} (hjq : jw 41 (rB q) ≠ 0) : IsIntegral ℤ (Cc * Ysum 1 (zp N4 q)) := by
  have hc : ∀ t : ℤ, ((t : ℂ) + (1 : ℤ) * I) * zp N4 q ∉ Lg.lattice := fun t ↦ by
    rw [zp_eq]; exact cond_notMem (by norm_num) (not_dvd_of_jw hjq)
  have h164 : (164 : ℂ) * zp N4 q ∈ Lg.lattice := by rw [zp_eq]; exact zi_lattice_mul _ _
  have hq0 : zp N4 q ∉ Lg.lattice := by
    intro h; apply hc 0
    have := I_mul_mem h
    convert this using 1; push_cast; ring
  rw [Ysum, Finset.mul_sum]
  refine IsIntegral.sum _ fun k _ ↦ ?_
  have hz := hc k
  have hzw : ((k : ℤ) + (1 : ℤ) * I) * zp N4 q + zp N4 q ∉ Lg.lattice := by
    have := hc (k + 1); convert this using 1; push_cast; ring
  have hne : xF (((k : ℤ) + (1 : ℤ) * I) * zp N4 q) ≠ xF (zp N4 q) := by
    intro h
    have h' : ℘[Lg] (((k : ℤ) + (1 : ℤ) * I) * zp N4 q) = ℘[Lg] (zp N4 q) := by
      rw [xF, xF] at h; exact (div_left_inj₀ cS_ne_zero).1 h
    rcases eq_or_eq_neg_of_wp_eq Lg hz hq0 h' with h'' | h''
    · apply hc ((k : ℤ) - 1); convert h'' using 1; push_cast; ring
    · exact hzw h''
  have h1 : (164 : ℂ) * (((k : ℤ) + (1 : ℤ) * I) * zp N4 q) ∈ Lg.lattice := by
    have := gmul_mem k 1 h164
    convert this using 1; push_cast; ring
  exact isIntegral_C_mul_slp hz hq0 hzw hne h1 h164

lemma map_ι_P0' : Affine.Point.map ι P0 = Φ (zi 1 0) := map_ι_P0

lemma ι_Ik' : ι Ik = ((1 : ℤ) : ℂ) * I := by rw [ι_Ik]; simp

lemma isIntegral_γ : IsIntegral ℤ γ := by
  rw [← isIntegral_algHom_iff (ι.toRingHom.toIntAlgHom) ι_injective]
  show IsIntegral ℤ (ι γ)
  obtain ⟨-, h⟩ := σγ_sum ι (Or.inl rfl) ι_Ik' map_ι_P0'
  rw [h, Finset.mul_sum]
  refine IsIntegral.sum _ fun p _ ↦ ?_
  by_cases hp : Ψn 41 p = 0
  · rw [hp]; simp only [zero_mul, mul_zero]; exact isIntegral_zero
  set q := gm (cje 1 p) (((1 : ℤ) : ZMod N4), ((0 : ℤ) : ZMod N4))
  have hjq : jw 41 (rB q) ≠ 0 := by
    have hq : q = p := by simp [q, gm, cje]
    rw [hq]; rw [Ψ_eq] at hp; exact right_ne_zero_of_mul hp
  rw [← Ψi_cast]
  have := (isIntegral_intCast (Ψi p)).mul (isIntegral_Ysum hjq)
  convert this using 1; ring

/-! ### Conclusion -/

lemma norm_factor {b : ZZ} (h : jw 41 (rB b) ≠ 0) (j : Fin 4) : ‖jw 41 (rB b) * uC j‖ = 1 := by
  have h2 := jw_sq h
  have hn : ‖jw 41 (rB b)‖ = 1 := by
    have : ‖jw 41 (rB b)‖ ^ 2 = 1 := by rw [← norm_pow, h2, norm_one]
    nlinarith [norm_nonneg (jw 41 (rB b))]
  rw [norm_mul, hn, one_mul]
  fin_cases j <;> simp [uC]

/-- Every embedding moves `γ` to an element of the same absolute value. -/
lemma norm_σγ (σ : K →ₐ[ℚ] ℂ) : ‖σ γ‖ = ‖Cc‖ * 164 * ‖S‖ / ‖vS‖ := by
  -- `σ(i) = ± i`
  have hI2 : (σ Ik) ^ 2 = -1 := by rw [← map_pow, Ik_sq, map_neg, map_one]
  have hε : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ σ Ik = ε * I := by
    have : (σ Ik - I) * (σ Ik + I) = 0 := by linear_combination hI2 - I_sq
    rcases mul_eq_zero.1 this with h | h
    · exact ⟨1, Or.inl rfl, by simp; linear_combination h⟩
    · exact ⟨-1, Or.inr rfl, by simp; linear_combination h⟩
  obtain ⟨ε, hε, hσ⟩ := hε
  -- `σ(P₀) = Φ(β/164)`
  obtain ⟨w, hw⟩ := Φ_surjective (Affine.Point.map σ P0)
  have h164 : (164 : ℂ) * w ∈ Lg.lattice := by
    rw [← Φ_eq_zero_iff]
    have := congrArg (Affine.Point.map σ) P0_torsion
    rw [map_zsmul, ← hw, Affine.Point.map_zero, ← Φ_zsmul] at this
    exact_mod_cast this
  obtain ⟨b1, b2, hb⟩ := mem_lattice_iff.1 h164
  have hwz : w = zi b1 b2 := by rw [zi, ← hb]; field_simp
  rw [hwz] at hw
  obtain ⟨hinj, -⟩ := σγ_sum σ hε hσ hw.symm
  rw [σγ_eq σ hε hσ hw.symm]
  have h41 := h41_of_inj hε hinj
  rw [norm_mul, norm_mul, norm_mul, norm_factor h41, norm_div, norm_neg]
  simp; ring

theorem S_eq_zero_of_lt (h : ‖Cc‖ * 164 * ‖S‖ < ‖vS‖) : S = 0 := by
  have hv : 0 < ‖vS‖ := norm_pos_iff.2 vS_ne_zero
  have hγ : γ = 0 := eq_zero_of_conj_lt K γ isIntegral_γ fun σ ↦ by
    rw [norm_σγ σ, div_lt_one hv]; exact h
  have h0 : ‖ι γ‖ = 0 := by rw [hγ, map_zero, norm_zero]
  rw [norm_σγ ι] at h0
  have hC : ‖Cc‖ ≠ 0 := by rw [Cc]; norm_num
  have : ‖Cc‖ * 164 * ‖S‖ = 0 := by
    rcases div_eq_zero_iff.1 h0 with h' | h'
    · exact h'
    · exact absurd h' hv.ne'
  have : ‖S‖ = 0 := by
    rcases mul_eq_zero.1 this with h' | h'
    · rcases mul_eq_zero.1 h' with h'' | h''
      · exact absurd h'' hC
      · norm_num at h''
    · exact h'
  exact norm_eq_zero.1 this

end BSDTrackA.WGal
