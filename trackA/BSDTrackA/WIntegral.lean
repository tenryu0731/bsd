import BSDTrackA.WUnif
import BsdB.ZhaoAlgebraic

/-!
# Integrality of `164`-division values of `y² = x³ - x`

Track E (E-01).  With `C = 2²⁰ - 1`:

* `xF_one_add_I`: `x(Φ((1+i)z)) = φ(x(Φ z))` with `φ(x) = -i(x² - 1)/(2x)` (Track B's `phi`).
* `perPoly_natDegree`, `perPoly_leadingCoeff`: `N₂₀ - X D₂₀` has degree `2²⁰` and leading
  coefficient `a·(1 - 2²⁰)` with `a` a unit of `ℤ[i]`.
* `isIntegral_C_mul_of_periodic`: a nonzero `φ`-periodic point of period `20` times `C` is an
  algebraic integer.
* `isIntegral_C_mul_xF`: `C · x(Φ z)` is integral whenever `164 z ∈ ℤ[i]`, `z ∉ ℤ[i]`.
  (`41`-torsion: `(1+i)²⁰ = -1024 ≡ 1 mod 41`; then pull back along the monic
  `x² - 2i x' x - 1 = 0`.)
* `isIntegral_C_mul_slope`: `C · λ` is integral for the slope `λ` of the chord through two
  `164`-division points (`λ² = x₁ + x₂ + x₃`).
-/

open Complex Polynomial PeriodPair WeierstrassCurve

noncomputable section

namespace BSDTrackA.WInt

open BSDTrackA.WUnif BSDTrackA.WAdd BSDTrackA.ZhaoW BsdB.Zhao

/-! ### Lattice facts -/

lemma gmul_mem (m n : ℤ) {w : ℂ} (hw : w ∈ Lg.lattice) : ((m : ℂ) + n * I) * w ∈ Lg.lattice := by
  rw [add_mul, mul_assoc]
  exact add_mem (natCast_mul_mem m hw) (natCast_mul_mem n (I_mul_mem hw))

lemma one_add_I_pow_mul_mem (k : ℕ) {w : ℂ} (hw : w ∈ Lg.lattice) :
    (1 + I) ^ k * w ∈ Lg.lattice := by
  induction k generalizing w with
  | zero => simpa using hw
  | succ k ih => rw [pow_succ, mul_assoc]; exact ih (mul_one_add_I_mem hw)

/-- If `(1+i)z ∈ ℤ[i]` then `℘(z) = 0`. -/
lemma xF_eq_zero_of {z : ℂ} (h : (1 + I) * z ∈ Lg.lattice) : xF z = 0 := by
  have hIz : ℘[Lg] (I * z) = ℘[Lg] z := by
    have e : I * z = -z + (1 + I) * z := by ring
    rw [e, Lg.weierstrassP_add_coe (-z) ⟨_, h⟩, Lg.weierstrassP_neg]
  rw [weierstrassP_I_mul] at hIz
  have : ℘[Lg] z = 0 := by linear_combination -hIz / 2
  rw [xF, this, zero_div]

/-- If `(1+i)z ∉ ℤ[i]` then `℘(z) ≠ 0`. -/
lemma xF_ne_zero {z : ℂ} (h : (1 + I) * z ∉ Lg.lattice) : xF z ≠ 0 := by
  have hz : z ∉ Lg.lattice := fun hz ↦ h (mul_one_add_I_mem hz)
  have hIz : I * z ∉ Lg.lattice := fun h' ↦ hz ((I_mul_mem_iff z).1 h')
  intro h0
  have hw : ℘[Lg] (I * z) = ℘[Lg] z := by
    rw [weierstrassP_I_mul]
    have : ℘[Lg] z = 0 := by
      have := h0; rw [xF, div_eq_zero_iff] at this; exact this.resolve_right cS_ne_zero
    rw [this, neg_zero]
  rcases eq_or_eq_neg_of_wp_eq Lg hIz hz hw with h' | h'
  · -- `(i - 1) z ∈ L`, so `(1 + i) z = -i (i - 1) z ∈ L`
    apply h
    have := I_mul_mem h'
    have e : (1 + I) * z = -(I * (I * z - z)) := by ring_nf; rw [I_sq]; ring
    rw [e]; exact neg_mem this
  · apply h; rw [add_mul, one_mul, add_comm]; exact h'

/-- `[1+i]` on `x`-coordinates. -/
theorem xF_one_add_I {z : ℂ} (h : (1 + I) * z ∉ Lg.lattice) :
    xF ((1 + I) * z) = phi I (xF z) := by
  have hz : z ∉ Lg.lattice := fun hz ↦ h (mul_one_add_I_mem hz)
  have hIz : I * z ∉ Lg.lattice := fun h' ↦ hz ((I_mul_mem_iff z).1 h')
  have hx0 := xF_ne_zero h
  have hxne : xF z ≠ xF (I * z) := by
    rw [xF_I_mul]; intro h'; apply hx0; linear_combination h' / 2
  have hΦ := Φ_add z (I * z)
  rw [show z + I * z = (1 + I) * z by ring, Φ_of_notMem h, Φ_of_notMem hz, Φ_of_notMem hIz,
    Affine.Point.add_of_X_ne hxne] at hΦ
  simp only [Affine.Point.some.injEq] at hΦ
  rw [hΦ.1, Affine.slope_of_X_ne hxne]
  simp only [Affine.addX, E1, baseChange, map_a₁, map_a₂, map_zero, zero_mul, add_zero, sub_zero]
  rw [xF_I_mul, yF_I_mul]
  have he := coords_eq hz
  unfold phi
  have h2 : xF z - -xF z ≠ 0 := by intro h'; apply hx0; linear_combination h' / 2
  field_simp
  rw [he]
  linear_combination (2 * (xF z ^ 3 - xF z)) * I_sq

lemma not_mem_of_41 {z : ℂ} (hz : z ∉ Lg.lattice) (h41 : (41 : ℂ) * z ∈ Lg.lattice) (k : ℕ) :
    (1 + I) ^ k * z ∉ Lg.lattice := by
  intro h
  apply hz
  have h2 : (2 : ℂ) ^ k * z ∈ Lg.lattice := by
    have := pow_mul_mem k h
    rwa [← mul_assoc, ← mul_pow, show (1 - I) * (1 + I) = 2 by ring_nf; rw [I_sq]; ring] at this
  have hc : IsCoprime ((2 : ℤ) ^ k) 41 := by
    apply IsCoprime.pow_left
    rw [Int.isCoprime_iff_gcd_eq_one]; rfl
  obtain ⟨u, v, huv⟩ := hc
  have e : z = (u : ℂ) * ((2 : ℂ) ^ k * z) + (v : ℂ) * ((41 : ℂ) * z) := by
    have : ((u * 2 ^ k + v * 41 : ℤ) : ℂ) = 1 := by rw [huv]; simp
    push_cast at this
    linear_combination -z * this
  rw [e]
  exact add_mem (natCast_mul_mem u h2) (natCast_mul_mem v h41)

lemma xF_iterate {z : ℂ} (hz : z ∉ Lg.lattice) (h41 : (41 : ℂ) * z ∈ Lg.lattice) (k : ℕ) :
    xF ((1 + I) ^ k * z) = (phi I)^[k] (xF z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih, pow_succ, mul_comm _ (1 + I), mul_assoc,
      xF_one_add_I]
    rw [← mul_assoc, ← pow_succ']
    exact not_mem_of_41 hz h41 (k + 1)

lemma xF_add_coe (z : ℂ) {l : ℂ} (hl : l ∈ Lg.lattice) : xF (z + l) = xF z := by
  rw [xF, xF, Lg.weierstrassP_add_coe z ⟨l, hl⟩]

/-- `41`-division points are `φ`-periodic of period `20`. -/
theorem periodic_of_41 {z : ℂ} (hz : z ∉ Lg.lattice) (h41 : (41 : ℂ) * z ∈ Lg.lattice) :
    (phi I)^[20] (xF z) = xF z := by
  rw [← xF_iterate hz h41 20]
  have e : (1 + I) ^ 20 * z = z + (-25 : ℤ) * ((41 : ℂ) * z) := by
    have : (1 + I) ^ 20 = (-1024 : ℂ) := by
      rw [show (20 : ℕ) = 2 * 10 by rfl, pow_mul, show (1 + I) ^ 2 = 2 * I by
        ring_nf; rw [I_sq]; ring, mul_pow, show I ^ 10 = (I ^ 2) ^ 5 by ring, I_sq]
      norm_num
    rw [this]; push_cast; ring
  rw [e, xF_add_coe z (natCast_mul_mem _ h41)]

/-! ### The leading coefficient of `perPoly` -/

local notation "jj" => (Zsqrtd.sqrtd : GaussianInt)

lemma jj_mul : jj * jj = -1 := by
  rw [Zsqrtd.dmuld]; rfl

lemma isUnit_neg_jj : IsUnit (-jj) := IsUnit.of_mul_eq_one jj (by rw [neg_mul, jj_mul, neg_neg])

lemma two_jj_ne : (2 : GaussianInt) * jj ≠ 0 := by decide

lemma phiND_lead (k : ℕ) :
    (phiND jj k).1.natDegree = 2 ^ k ∧ IsUnit (phiND jj k).1.leadingCoeff ∧
      (phiND jj k).2.natDegree = 2 ^ k - 1 ∧
      (phiND jj k).2.leadingCoeff = (2 * jj) ^ k * (phiND jj k).1.leadingCoeff := by
  induction k with
  | zero => simp [phiND]
  | succ k ih =>
    obtain ⟨hN, hu, hD, hlD⟩ := ih
    set N := (phiND jj k).1
    set D := (phiND jj k).2
    have ha0 : N.leadingCoeff ≠ 0 := hu.ne_zero
    have hN0 : N ≠ 0 := leadingCoeff_ne_zero.1 ha0
    have hD0 : D ≠ 0 := by
      rw [← leadingCoeff_ne_zero, hlD]; exact mul_ne_zero (pow_ne_zero _ two_jj_ne) ha0
    have h1k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hdeg : (D ^ 2).natDegree < (N ^ 2).natDegree := by
      rw [natDegree_pow, natDegree_pow, hN, hD]; omega
    have hsub_deg : (N ^ 2 - D ^ 2).natDegree = 2 ^ (k + 1) := by
      rw [natDegree_sub_eq_left_of_natDegree_lt hdeg, natDegree_pow, hN, pow_succ]; ring
    have hsub_lc : (N ^ 2 - D ^ 2).leadingCoeff = N.leadingCoeff ^ 2 := by
      rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hdeg), leadingCoeff_pow]
    have hj0 : (-jj : GaussianInt) ≠ 0 := isUnit_neg_jj.ne_zero
    simp only [phiND]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [natDegree_C_mul hj0, hsub_deg]
    · rw [leadingCoeff_mul, leadingCoeff_C, hsub_lc]
      exact isUnit_neg_jj.mul (hu.pow 2)
    · rw [natDegree_mul (mul_ne_zero (by simp) hN0) hD0, natDegree_C_mul (by decide), hN, hD,
        pow_succ]
      omega
    · rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_mul, leadingCoeff_C,
        hsub_lc, hlD, pow_succ]
      linear_combination (2 * (2 * jj) ^ k * N.leadingCoeff ^ 2) * jj_mul

lemma two_jj_pow_20 : (2 * jj) ^ 20 = (2 : GaussianInt) ^ 20 := by
  rw [mul_pow, show jj ^ 20 = (jj * jj) ^ 10 by ring, jj_mul]; norm_num

lemma perPoly_20 :
    (perPoly 20).natDegree = 2 ^ 20 ∧ ∃ a : GaussianInt, IsUnit a ∧
      (perPoly 20).leadingCoeff = a * (1 - 2 ^ 20) := by
  obtain ⟨hN, hu, hD, hlD⟩ := phiND_lead 20
  set N := (phiND jj 20).1
  set D := (phiND jj 20).2
  have hD0 : D ≠ 0 := by
    rw [← leadingCoeff_ne_zero, hlD]; exact mul_ne_zero (pow_ne_zero _ two_jj_ne) hu.ne_zero
  have hP : perPoly 20 = N - X * D := rfl
  have hXD : (X * D).natDegree = 2 ^ 20 := by
    rw [natDegree_X_mul hD0, hD]; norm_num
  have hcoeff : (perPoly 20).coeff (2 ^ 20) = N.leadingCoeff * (1 - 2 ^ 20) := by
    rw [hP, coeff_sub, show (2 ^ 20 : ℕ) = (2 ^ 20 - 1) + 1 by norm_num, coeff_X_mul,
      show (2 ^ 20 - 1 + 1 : ℕ) = 2 ^ 20 by norm_num, ← hD, ← hN]
    rw [coeff_natDegree, coeff_natDegree, hlD, two_jj_pow_20]; ring
  have hne : (perPoly 20).coeff (2 ^ 20) ≠ 0 := by
    rw [hcoeff]; exact mul_ne_zero hu.ne_zero (by decide)
  have hdeg : (perPoly 20).natDegree = 2 ^ 20 := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ hne
    rw [hP]; refine (natDegree_sub_le _ _).trans ?_; rw [hN, hXD]; simp
  refine ⟨hdeg, N.leadingCoeff, hu, ?_⟩
  rw [leadingCoeff, hdeg, hcoeff]

/-! ### Integrality -/

/-- `ℤ[i] → ℂ`. -/
def fI : GaussianInt →+* ℂ := Zsqrtd.lift ⟨I, by simp⟩

lemma fI_jj : fI jj = I := by simp [fI]

lemma isIntegral_I : IsIntegral ℤ I := by
  refine IsIntegral.of_pow (n := 2) two_pos ?_
  rw [I_sq]; exact isIntegral_one.neg

lemma isIntegral_fI (z : GaussianInt) : IsIntegral ℤ (fI z) := by
  have : fI z = (z.re : ℂ) + z.im * I := by simp [fI]
  rw [this]
  exact (isIntegral_algebraMap (x := (z.re : ℤ))).add
    ((isIntegral_algebraMap (x := (z.im : ℤ))).mul isIntegral_I)

/-- `C = 2²⁰ - 1`. -/
def Cc : ℂ := 2 ^ 20 - 1

lemma isIntegral_intCast (n : ℤ) : IsIntegral ℤ (n : ℂ) := by
  simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := n)

lemma isIntegral_Cc : IsIntegral ℤ Cc := by
  have : Cc = ((2 ^ 20 - 1 : ℤ) : ℂ) := by rw [Cc]; push_cast; ring
  rw [this]; exact isIntegral_intCast _

/-- A nonzero periodic point of period `20` of `φ`, times `C`, is an algebraic integer. -/
theorem isIntegral_C_mul_of_periodic {x : ℂ} (hx0 : x ≠ 0) (hper : (phi I)^[20] x = x) :
    IsIntegral ℤ (Cc * x) := by
  have hit := phi_iterate_eq_eval I 20 x
  have hD : (phiND I 20).2.eval x ≠ 0 := by
    intro h; rw [h, div_zero, hper] at hit; exact hx0 hit
  have heval : ((perPoly 20).map fI).eval x = 0 := by
    rw [perPoly_map, fI_jj, eval_sub, eval_mul, eval_X]
    rw [hper, eq_div_iff hD] at hit
    linear_combination -hit
  let A := integralClosure ℤ ℂ
  let g : GaussianInt →+* A := fI.codRestrict A fun z ↦ isIntegral_fI z
  have hg : ∀ z, (g z : ℂ) = fI z := fun z ↦ rfl
  have hmap : ((perPoly 20).map g).map (algebraMap A ℂ) = (perPoly 20).map fI := by
    rw [Polynomial.map_map]; rfl
  have hroot : aeval x ((perPoly 20).map g) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hmap, heval]
  have hint := isIntegral_trans (R := ℤ) _ (isIntegral_leadingCoeff_smul _ x hroot)
  obtain ⟨-, a, ha, hlc⟩ := perPoly_20
  obtain ⟨u, hu⟩ := ha.exists_left_inv
  have hlc0 : g (perPoly 20).leadingCoeff ≠ 0 := by
    intro h
    have : fI (perPoly 20).leadingCoeff = 0 := by rw [← hg, h]; rfl
    rw [hlc, map_mul] at this
    have hfa : fI a ≠ 0 := by
      intro h'; have := congrArg fI hu; rw [map_mul, h', mul_zero, map_one] at this
      exact zero_ne_one this
    have h2 : fI (1 - 2 ^ 20) ≠ 0 := by rw [map_sub, map_one, map_pow, map_ofNat]; norm_num
    exact mul_ne_zero hfa h2 this
  rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc0, Algebra.smul_def] at hint
  have e : (algebraMap A ℂ) (g (perPoly 20).leadingCoeff) = fI a * (1 - 2 ^ 20) := by
    show (g _ : ℂ) = _
    rw [hg, hlc, map_mul, map_sub, map_one, map_pow, map_ofNat]
  rw [e] at hint
  have hua : fI u * fI a = 1 := by rw [← map_mul, hu, map_one]
  have : Cc * x = -(fI u * (fI a * (1 - 2 ^ 20) * x)) := by
    rw [Cc]; linear_combination ((1 - 2 ^ 20) * x) * hua
  rw [this]
  exact ((isIntegral_fI u).mul hint).neg

/-- A root of a monic quadratic with integral coefficients is integral. -/
lemma isIntegral_of_sq {x b c : ℂ} (hb : IsIntegral ℤ b) (hc : IsIntegral ℤ c)
    (h : x ^ 2 = b * x + c) : IsIntegral ℤ x := by
  let A := integralClosure ℤ ℂ
  let b' : A := ⟨b, hb⟩
  let c' : A := ⟨c, hc⟩
  set q : A[X] := C b' * X + C c'
  have hq : q.natDegree ≤ 1 := natDegree_linear_le
  have hm : (X ^ 2 - q).Monic := by
    refine monic_X_pow_sub ((degree_le_of_natDegree_le hq).trans_lt ?_)
    exact_mod_cast (by norm_num : (1 : ℕ) < 2)
  have hA : IsIntegral A x := by
    refine ⟨X ^ 2 - q, hm, ?_⟩
    simp only [q, eval₂_sub, eval₂_pow, eval₂_X, eval₂_add, eval₂_mul, eval₂_C]
    show x ^ 2 - (b * x + c) = 0
    rw [h, sub_self]
  exact isIntegral_trans _ hA

/-- **Integrality of `C·x` at `164`-division points.** -/
theorem isIntegral_C_mul_xF {z : ℂ} (hz : z ∉ Lg.lattice) (h : (164 : ℂ) * z ∈ Lg.lattice) :
    IsIntegral ℤ (Cc * xF z) := by
  suffices H : ∀ k : ℕ, ∀ z : ℂ, z ∉ Lg.lattice → (41 : ℂ) * ((1 + I) ^ k * z) ∈ Lg.lattice →
      IsIntegral ℤ (Cc * xF z) by
    refine H 4 z hz ?_
    have e : (41 : ℂ) * ((1 + I) ^ 4 * z) = (-1 : ℤ) * ((164 : ℂ) * z) := by
      have : (1 + I) ^ 4 = (-4 : ℂ) := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, show (1 + I) ^ 2 = 2 * I by
          ring_nf; rw [I_sq]; ring, mul_pow, I_sq]; norm_num
      rw [this]; push_cast; ring
    rw [e]; exact natCast_mul_mem _ h
  intro k
  induction k with
  | zero =>
    intro z hz h41
    simp only [pow_zero, one_mul] at h41
    have h1 : (1 + I) * z ∉ Lg.lattice := by simpa using not_mem_of_41 hz h41 1
    exact isIntegral_C_mul_of_periodic (xF_ne_zero h1) (periodic_of_41 hz h41)
  | succ k ih =>
    intro z hz h41
    by_cases h1 : (1 + I) * z ∈ Lg.lattice
    · rw [xF_eq_zero_of h1, mul_zero]; exact isIntegral_zero
    · have hint := ih ((1 + I) * z) h1 (by
        rw [show (41 : ℂ) * ((1 + I) ^ k * ((1 + I) * z)) = 41 * ((1 + I) ^ (k + 1) * z) by ring]
        exact h41)
      rw [xF_one_add_I h1] at hint
      have hx0 := xF_ne_zero h1
      set x := xF z
      have hphi : phi I x * (2 * x) = -I * (x ^ 2 - 1) := by
        unfold phi; field_simp
      have hb : IsIntegral ℤ (2 * I * (Cc * phi I x)) := by
        have h2 : IsIntegral ℤ (2 : ℂ) := by simpa using isIntegral_intCast 2
        exact (h2.mul isIntegral_I).mul hint
      have hc : IsIntegral ℤ (Cc ^ 2) := isIntegral_Cc.pow 2
      refine isIntegral_of_sq hb hc ?_
      linear_combination (-(Cc ^ 2) * I) * hphi + Cc ^ 2 * (x ^ 2 - 1) * I_sq

/-- The chord slope of two points in normalised coordinates. -/
def slp (z w : ℂ) : ℂ := (yF z - yF w) / (xF z - xF w)

lemma slp_sq {z w : ℂ} (hz : z ∉ Lg.lattice) (hw : w ∉ Lg.lattice) (hzw : z + w ∉ Lg.lattice)
    (hne : xF z ≠ xF w) : slp z w ^ 2 = xF z + xF w + xF (z + w) := by
  have hΦ := Φ_add z w
  rw [Φ_of_notMem hzw, Φ_of_notMem hz, Φ_of_notMem hw, Affine.Point.add_of_X_ne hne] at hΦ
  simp only [Affine.Point.some.injEq] at hΦ
  rw [hΦ.1, Affine.slope_of_X_ne hne]
  simp only [Affine.addX, E1, baseChange, map_a₁, map_a₂, map_zero, zero_mul, add_zero, sub_zero]
  rw [slp]; ring

/-- **Integrality of `C·λ`.** -/
theorem isIntegral_C_mul_slp {z w : ℂ} (hz : z ∉ Lg.lattice) (hw : w ∉ Lg.lattice)
    (hzw : z + w ∉ Lg.lattice) (hne : xF z ≠ xF w) (h1 : (164 : ℂ) * z ∈ Lg.lattice)
    (h2 : (164 : ℂ) * w ∈ Lg.lattice) : IsIntegral ℤ (Cc * slp z w) := by
  have h3 : (164 : ℂ) * (z + w) ∈ Lg.lattice := by rw [mul_add]; exact add_mem h1 h2
  have hs := (isIntegral_C_mul_xF hz h1).add (isIntegral_C_mul_xF hw h2) |>.add
    (isIntegral_C_mul_xF hzw h3)
  refine isIntegral_of_sq (b := 0) (c := Cc * (Cc * xF z + Cc * xF w + Cc * xF (z + w)))
    isIntegral_zero (isIntegral_Cc.mul hs) ?_
  rw [mul_pow, slp_sq hz hw hzw hne]; ring

end BSDTrackA.WInt
