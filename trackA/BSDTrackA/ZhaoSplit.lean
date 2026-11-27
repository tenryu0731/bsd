import BSDTrackA.FamilyL
import BSDTrackA.CM64Coeff

/-!
# Zhao route, step 1: `Λn` as a finite sum over residue classes

For residues `a, b ∈ ℝ/ℤ`, the product kernel `oddKernel a · evenKernel b` and its dual
`sinKernel a · cosKernel b` form a strong FE-pair of weight 2 (`classPair a b`). Its completed
function `Zc a b := (classPair a b).Λ` is entire and is the completed partial Epstein zeta
function `Γ(s) π^{-s} Σ_{x ∈ (a,b) + ℤ²} x₁ |x|^{-2s}` (weight-one Eisenstein–Kronecker type).

Main result (`Λn_eq_sum_classes`): for odd squarefree `n`, with `N = 4n`, for **every** `s`,
`Λn n s = Σ_{p ∈ (ZMod N)²} Ψn n p · N · c^{-s} · Zc (p₁/N) (p₂/N) s`,
`c = N² · 2 / cN n`. In particular `Λn n 1` (hence `L(E_n, 1)`) is a finite `Ψn`-weighted
combination of the values `Zc (r/N) (t/N) 1`.
-/

open Real Set Filter Asymptotics MeasureTheory HurwitzZeta Complex

namespace BSDTrackA.Zhao

open ThetaZMod Family CM32

/-- The class kernel `oddKernel a · evenKernel b`. -/
noncomputable def fK (a b : UnitAddCircle) (x : ℝ) : ℂ := ((oddKernel a x * evenKernel b x : ℝ) : ℂ)

/-- The dual class kernel `sinKernel a · cosKernel b`. -/
noncomputable def gK (a b : UnitAddCircle) (x : ℝ) : ℂ := ((sinKernel a x * cosKernel b x : ℝ) : ℂ)

lemma exp_isBigO_one {p : ℝ} (hp : 0 < p) : (fun x ↦ rexp (-p * x)) =O[atTop] (fun _ ↦ (1 : ℝ)) := by
  refine Eventually.isBigO ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.2 (by nlinarith)

lemma evenKernel_isBigO_one (b : UnitAddCircle) : evenKernel b =O[atTop] (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨p, hp, h⟩ := isBigO_atTop_evenKernel_sub b
  have h2 := (h.trans (exp_isBigO_one hp)).add
    (isBigO_const_const (if b = 0 then (1 : ℝ) else 0) one_ne_zero atTop)
  simpa using h2

lemma cosKernel_isBigO_one (b : UnitAddCircle) : cosKernel b =O[atTop] (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨p, hp, h⟩ := isBigO_atTop_cosKernel_sub b
  have h2 := (h.trans (exp_isBigO_one hp)).add (isBigO_const_const (1 : ℝ) one_ne_zero atTop)
  simpa using h2

/-- The class FE-pair `(oddKernel a · evenKernel b, sinKernel a · cosKernel b)`, weight 2. -/
noncomputable def classPair (a b : UnitAddCircle) : WeakFEPair ℂ where
  f := fK a b
  g := gK a b
  k := 2
  ε := 1
  f₀ := 0
  g₀ := 0
  hf_int := (continuous_ofReal.comp_continuousOn
    ((continuousOn_oddKernel a).mul (continuousOn_evenKernel b))).locallyIntegrableOn
      measurableSet_Ioi
  hg_int := (continuous_ofReal.comp_continuousOn
    ((continuousOn_sinKernel a).mul (continuousOn_cosKernel b))).locallyIntegrableOn
      measurableSet_Ioi
  hk := by norm_num
  hε := one_ne_zero
  h_feq x hx := by
    have hx : 0 < x := hx
    have e1 := oddKernel_functional_equation a (1 / x)
    have e2 := evenKernel_functional_equation b (1 / x)
    simp only [Real.div_rpow zero_le_one hx.le, Real.one_rpow, one_div_one_div] at e1 e2
    simp only [fK, gK, smul_eq_mul, one_mul, e1, e2]
    have h32 : x ^ (3 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x ^ (2 : ℝ) := by
      rw [← Real.rpow_add hx]; norm_num
    rw [← h32]; push_cast; ring
  hf_top r := by
    obtain ⟨p, hp, h⟩ := isBigO_atTop_oddKernel a
    have h1 := (h.mul (evenKernel_isBigO_one b)).trans
      ((isLittleO_exp_neg_mul_rpow_atTop hp r).isBigO.mul (isBigO_refl _ _))
    rw [← isBigO_norm_left]
    simpa [fK, sub_zero, Complex.norm_real] using h1.norm_left
  hg_top r := by
    obtain ⟨p, hp, h⟩ := isBigO_atTop_sinKernel a
    have h1 := (h.mul (cosKernel_isBigO_one b)).trans
      ((isLittleO_exp_neg_mul_rpow_atTop hp r).isBigO.mul (isBigO_refl _ _))
    rw [← isBigO_norm_left]
    simpa [gK, sub_zero, Complex.norm_real] using h1.norm_left

lemma isStrong_classPair (a b : UnitAddCircle) : IsStrongFEPair (classPair a b) where
  hf₀ := rfl
  hg₀ := rfl

/-- The completed class function, entire. -/
noncomputable def Zc (a b : UnitAddCircle) : ℂ → ℂ := (classPair a b).Λ

theorem differentiable_Zc (a b : UnitAddCircle) : Differentiable ℂ (Zc a b) :=
  (isStrong_classPair a b).differentiable_Λ

/-- Its dual, entire. -/
noncomputable def Zd (a b : UnitAddCircle) : ℂ → ℂ := (classPair a b).symm.Λ

/-- Functional equation of a single class: `Zc a b (2 - s) = Zd a b s`. -/
theorem Zc_functional_equation (a b : UnitAddCircle) (s : ℂ) : Zc a b (2 - s) = Zd a b s := by
  have := (classPair a b).functional_equation s
  simpa [Zc, Zd, classPair] using this

/-- At the centre `s = 1` a class value equals its dual value. -/
theorem Zc_one_eq_Zd_one (a b : UnitAddCircle) : Zc a b 1 = Zd a b 1 := by
  have := Zc_functional_equation a b 1
  norm_num at this; exact this

lemma hasMellin_Zc (a b : UnitAddCircle) (s : ℂ) : HasMellin (fK a b) s (Zc a b s) :=
  (isStrong_classPair a b).hasMellin s

variable {n : ℕ}

/-- The scale `c = N² · 2 / cN n`, `N = 4n`. -/
noncomputable def scl (n : ℕ) : ℝ := ((4 * n : ℕ) : ℝ) ^ 2 * (2 / cN n)

lemma scl_pos (hn : n ≠ 0) : 0 < scl n := by
  have := cN_pos hn
  have : (0 : ℝ) < ((4 * n : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  unfold scl; positivity

/-- Class coordinates. -/
noncomputable def cl1 {N : ℕ} (p : ZMod N × ZMod N) : UnitAddCircle := (((p.1.val : ℝ) / N : ℝ))
noncomputable def cl2 {N : ℕ} (p : ZMod N × ZMod N) : UnitAddCircle := (((p.2.val : ℝ) / N : ℝ))

lemma Gn_eq_sum (n : ℕ) [NeZero n] {x : ℝ} (hx : 0 < x) :
    Gn n x = ∑ p : ZMod (4 * n) × ZMod (4 * n),
      Ψn n p * (((4 * n : ℕ) : ℂ) * fK (cl1 p) (cl2 p) (scl n * x)) := by
  have hc := cN_pos (NeZero.ne n)
  rw [Gn, Kn_eq_kval n (by positivity), kval]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have : ((4 * n : ℕ) : ℝ) ^ 2 * (2 * x / cN n) = scl n * x := by unfold scl; ring
  simp only [fK, cl1, cl2, this]
  push_cast; ring

/-- **Zhao route, step 1.** For every `s`, `Λn n s` is a finite combination of class values:
`Λn n s = Σ_p Ψn n p · N · c^{-s} · Zc (p₁/N) (p₂/N) s`. -/
theorem Λn_eq_sum_classes (hsq : Squarefree n) (hn : Odd n) (s : ℂ) :
    haveI : NeZero n := ⟨by rintro rfl; simp at hn⟩
    Λn n hsq hn s = ∑ p : ZMod (4 * n) × ZMod (4 * n),
      Ψn n p * ((4 * n : ℕ) : ℂ) * ((scl n : ℂ) ^ (-s) * Zc (cl1 p) (cl2 p) s) := by
  have : NeZero n := ⟨by rintro rfl; simp at hn⟩
  have hc := scl_pos (NeZero.ne n)
  have hconv : ∀ p : ZMod (4 * n) × ZMod (4 * n),
      MellinConvergent (fun x ↦ fK (cl1 p) (cl2 p) (scl n * x)) s := fun p ↦
    (MellinConvergent.comp_mul_left hc).2 (hasMellin_Zc _ _ s).1
  have hval : ∀ p : ZMod (4 * n) × ZMod (4 * n),
      mellin (fun x ↦ fK (cl1 p) (cl2 p) (scl n * x)) s = (scl n : ℂ) ^ (-s) * Zc (cl1 p) (cl2 p) s :=
    fun p ↦ by rw [mellin_comp_mul_left _ _ hc, (hasMellin_Zc _ _ s).2, smul_eq_mul]
  rw [Λn_eq_mellin, mellin]
  have hcongr : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) • Gn n t =
      ∫ t in Ioi (0 : ℝ), ∑ p : ZMod (4 * n) × ZMod (4 * n), Ψn n p * ((4 * n : ℕ) : ℂ) *
        ((t : ℂ) ^ (s - 1) • fK (cl1 p) (cl2 p) (scl n * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    simp only [Gn_eq_sum n ht, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  rw [hcongr, integral_finsetSum]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_const_mul, ← hval p, mellin]
  · intro p _
    exact (hconv p).const_mul _

/-- **`L(E_n, 1)` as a finite class sum**: `Ln n 1 = (π / 4n) Σ_p Ψn n p · Zc (p₁/4n) (p₂/4n) 1`. -/
theorem Ln_one_eq_sum_classes (hsq : Squarefree n) (hn : Odd n) :
    haveI : NeZero n := ⟨by rintro rfl; simp at hn⟩
    Ln n hsq hn 1 = ((π / ((4 * n : ℕ) : ℝ) : ℝ) : ℂ) *
      ∑ p : ZMod (4 * n) × ZMod (4 * n), Ψn n p * Zc (cl1 p) (cl2 p) 1 := by
  have : NeZero n := ⟨by rintro rfl; simp at hn⟩
  have hc := cN_pos (NeZero.ne n)
  have hN : (0 : ℝ) < ((4 * n : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by
    have := NeZero.ne n; omega)
  rw [Ln, Λn_eq_sum_classes hsq hn 1, Complex.cpow_one, Complex.Gamma_one, inv_one, mul_one,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hs : ((scl n : ℂ) ^ (-(1 : ℂ))) = ((1 / scl n : ℝ) : ℂ) := by
    rw [Complex.cpow_neg_one]; push_cast; ring
  rw [hs]
  have key : (2 * π / cN n) * (((4 * n : ℕ) : ℝ) * (1 / scl n)) = π / ((4 * n : ℕ) : ℝ) := by
    unfold scl; field_simp
  have key' := congrArg (fun r : ℝ ↦ (r : ℂ)) key
  push_cast at key' ⊢
  linear_combination (Ψn n p * Zc (cl1 p) (cl2 p) 1) * key'

/-! ### Dirichlet series of a class: the partial Epstein zeta function -/

section Dirichlet

variable {N : ℕ} [NeZero N]

/-- The class-restricted weight `y ↦ y₁ · [y ≡ p mod N]`. -/
def wcl (p : ZMod N × ZMod N) (y : ℤ × ℤ) : ℤ :=
  if ((y.1 : ZMod N), (y.2 : ZMod N)) = p then y.1 else 0

lemma kval_delta (p : ZMod N × ZMod N) (t : ℝ) :
    kval (fun q ↦ if q = p then (1 : ℂ) else 0) t = (N : ℂ) * fK (cl1 p) (cl2 p) ((N : ℝ) ^ 2 * t) := by
  simp only [kval, fK, cl1, cl2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  push_cast; ring

lemma hasSum_class_theta (p : ZMod N × ZMod N) {t : ℝ} (ht : 0 < t) :
    HasSum (fun y : ℤ × ℤ ↦ (wcl p y : ℂ) * rexp (-π * (nrm y : ℝ) * t))
      ((N : ℂ) * fK (cl1 p) (cl2 p) ((N : ℝ) ^ 2 * t)) := by
  rw [← kval_delta]
  refine (hasSum_lattice _ ht).congr_fun fun y ↦ ?_
  simp only [wcl, nrm]
  split_ifs <;> push_cast <;> ring_nf

/-- **Partial Epstein zeta**: for `Re s > 3/2`,
`Σ_{y ≡ p (N)} π^{-s} Γ(s) y₁ / |y|^{2s} = N · (N²)^{-s} · Zc (p₁/N) (p₂/N) s`. -/
theorem hasSum_Zc (p : ZMod N × ZMod N) {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun y : ℤ × ℤ ↦ (π : ℂ) ^ (-s) * Complex.Gamma s * (wcl p y : ℂ) / ((nrm y : ℝ) : ℂ) ^ s)
      ((N : ℂ) * (((N : ℝ) ^ 2 : ℝ) : ℂ) ^ (-s) * Zc (cl1 p) (cl2 p) s) := by
  have hN : (0 : ℝ) < (N : ℝ) ^ 2 := by
    have : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    positivity
  have hw : ∀ y, |(wcl p y : ℝ)| ≤ |(y.1 : ℝ)| := fun y ↦ by
    unfold wcl; split_ifs <;> simp
  have h0 : ∀ y, wcl p y = 0 ∨ 0 < nrm y := fun y ↦ by
    unfold wcl nrm
    split_ifs
    · rcases eq_or_ne y.1 0 with h | h
      · left; exact h
      · right; positivity
    · left; rfl
  have hM := hasSum_mellin_pi_mul (a := fun y ↦ (wcl p y : ℂ)) (q := fun y ↦ (nrm y : ℝ))
    (F := fun t ↦ (N : ℂ) * fK (cl1 p) (cl2 p) ((N : ℝ) ^ 2 * t)) (s := s)
    (fun y ↦ (h0 y).imp (fun h ↦ by simp [h]) (fun h ↦ by exact_mod_cast h)) (by linarith)
    (fun t ht ↦ hasSum_class_theta p ht) ?_
  · convert hM using 1
    have h1 : mellin (fun t ↦ fK (cl1 p) (cl2 p) ((N : ℝ) ^ 2 * t)) s =
        (((N : ℝ) ^ 2 : ℝ) : ℂ) ^ (-s) * Zc (cl1 p) (cl2 p) s := by
      rw [mellin_comp_mul_left _ _ hN, (hasMellin_Zc _ _ s).2, smul_eq_mul]
    have h2 := mellin_const_smul (fun t ↦ fK (cl1 p) (cl2 p) ((N : ℝ) ^ 2 * t)) s (N : ℂ)
    simp only [smul_eq_mul] at h2
    rw [h2, h1, mul_assoc]
  · have := CM64.summable_lattice_div (wcl p) hw h0 (c := 2 * π) (by positivity) hs
    refine this.congr fun y ↦ ?_
    congr 2
    field_simp

end Dirichlet

end BSDTrackA.Zhao
