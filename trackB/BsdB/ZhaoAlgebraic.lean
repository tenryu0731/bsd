import BsdB.ZhaoCM
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Periodic points of `φ` are algebraic, and a 2-adic absolute value on them

Track B, Zhao route (descending from `ℂ` to a field with a 2-adic absolute value).

* `phiNum`, `phiDen`: polynomials with `φ^[k](a) = N_k(a) / D_k(a)` for every `a`.
* `isAlgebraic_of_periodic`: a nonzero periodic point of `φ` in a field of characteristic 0 is
  algebraic over `ℚ`.  Proof: it is a root of `N_n - X D_n`, and this polynomial is nonzero
  because in `ℚ̄₂` the point `1/2` escapes to infinity under `φ` (`|φ(a)| > |a| > 1`).
-/

namespace BsdB.Zhao

open Polynomial

section Poly

variable {R : Type*} [CommRing R]

/-- Numerator and denominator of `φ^[k]`. -/
noncomputable def phiND (j : R) : ℕ → R[X] × R[X]
  | 0 => (X, 1)
  | k + 1 => (C (-j) * ((phiND j k).1 ^ 2 - (phiND j k).2 ^ 2), C 2 * (phiND j k).1 * (phiND j k).2)

lemma phiND_map {S : Type*} [CommRing S] (f : R →+* S) (j : R) (k : ℕ) :
    (phiND j k).1.map f = (phiND (f j) k).1 ∧ (phiND j k).2.map f = (phiND (f j) k).2 := by
  induction k with
  | zero => simp [phiND]
  | succ k ih =>
    simp only [phiND]
    refine ⟨?_, ?_⟩ <;> simp [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, ih.1, ih.2, map_ofNat]

end Poly

variable {K : Type*} [Field K]

lemma phi_iterate_eq_eval (i : K) (k : ℕ) (a : K) :
    (phi i)^[k] a = (phiND i k).1.eval a / (phiND i k).2.eval a := by
  induction k with
  | zero => simp [phiND]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [phiND, eval_mul, eval_C, eval_sub, eval_pow]
    set n := (phiND i k).1.eval a
    set d := (phiND i k).2.eval a
    unfold phi
    by_cases hn : n = 0
    · simp [hn]
    by_cases hd : d = 0
    · simp [hd]
    by_cases h2 : (2 : K) = 0
    · simp [h2]
    field_simp

lemma av_iterate_ge (v : AbsoluteValue K ℝ) (hv : ∀ a b, v (a + b) ≤ max (v a) (v b))
    (h2 : v 2 < 1) {i : K} (hi : i ^ 2 = -1) (h20 : (2 : K) ≠ 0) {a : K} (ha : 1 < v a) (k : ℕ) :
    v a ≤ v ((phi i)^[k] a) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (av_phi_gt_of_gt v hv h2 hi h20 (ha.trans_le ih)).le

/-- The Gaussian-integer polynomial `N_n - X D_n` whose roots contain the period-`n` points. -/
noncomputable def perPoly (n : ℕ) : GaussianInt[X] :=
  (phiND (Zsqrtd.sqrtd : GaussianInt) n).1 - X * (phiND (Zsqrtd.sqrtd : GaussianInt) n).2

lemma perPoly_map {S : Type*} [CommRing S] (f : GaussianInt →+* S) (n : ℕ) :
    (perPoly n).map f = (phiND (f Zsqrtd.sqrtd) n).1 - X * (phiND (f Zsqrtd.sqrtd) n).2 := by
  rw [perPoly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, (phiND_map f _ n).1,
    (phiND_map f _ n).2]

/-- `N_n - X D_n ≠ 0`: in `ℚ̄₂`, the point `1/2` is not periodic. -/
lemma perPoly_ne_zero {n : ℕ} (hn : 0 < n) : perPoly n ≠ 0 := by
  intro h0
  let M := PadicAlgCl 2
  obtain ⟨j, hj⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : M) two_pos
  let f : GaussianInt →+* M := Zsqrtd.lift ⟨j, by rw [← sq, hj]; simp⟩
  have hfj : f Zsqrtd.sqrtd = j := by simp [f]
  have hmap := perPoly_map f n
  rw [h0, Polynomial.map_zero, hfj] at hmap
  let v := NormedField.toAbsoluteValue M
  have hv : ∀ a b : M, v (a + b) ≤ max (v a) (v b) := PadicAlgCl.isNonarchimedean 2
  have hv2 : v 2 = 1 / 2 := by
    show ‖(2 : M)‖ = 1 / 2
    have : ‖(2 : M)‖ = ‖(2 : ℚ_[2])‖ := by
      rw [← PadicAlgCl.norm_extends, map_ofNat]
    rw [this]
    have := Padic.norm_p (p := 2)
    norm_num at this ⊢; exact this
  have h2 : v 2 < 1 := by rw [hv2]; norm_num
  have h20 : (2 : M) ≠ 0 := two_ne_zero
  have hj2 : j ^ 2 = -1 := hj
  set a : M := 2⁻¹
  have ha : 1 < v a := by
    show 1 < ‖(2⁻¹ : M)‖
    rw [norm_inv]; change 1 < (v 2)⁻¹; rw [hv2]; norm_num
  have hev := congrArg (Polynomial.eval a) hmap
  simp only [eval_zero, eval_sub, eval_mul, eval_X] at hev
  have hit := phi_iterate_eq_eval j n a
  by_cases hd : (phiND j n).2.eval a = 0
  · rw [hd, mul_zero, sub_zero] at hev
    rw [← hev, hd, div_zero] at hit
    have := av_iterate_ge v hv h2 hj2 h20 ha n
    rw [hit, map_zero] at this
    linarith
  · have hper : (phi j)^[n] a = a := by
      rw [hit, div_eq_iff hd]; linear_combination -hev
    exact not_periodic_of_gt v hv h2 hj2 ha hn hper

/-- **Periodic points are algebraic.**  A nonzero periodic point of `φ` in a field of
characteristic zero is algebraic over `ℚ`. -/
theorem isAlgebraic_of_periodic [CharZero K] {i x : K} (hi : i ^ 2 = -1) (hx0 : x ≠ 0) {n : ℕ}
    (hn : 0 < n) (hper : (phi i)^[n] x = x) : IsAlgebraic ℚ x := by
  let E := IntermediateField.adjoin ℚ ({i} : Set K)
  have hiE : i ∈ E := IntermediateField.mem_adjoin_simple_self ℚ i
  let iE : E := ⟨i, hiE⟩
  have hiE2 : iE * iE = ((-1 : ℤ) : E) := by
    ext; simp [iE, ← sq, hi]
  let g : GaussianInt →+* E := Zsqrtd.lift ⟨iE, hiE2⟩
  have hg : Function.Injective g :=
    Zsqrtd.lift_injective _ (fun m hm => by nlinarith [sq_nonneg m])
  have hint : IsIntegral ℚ i := ⟨X ^ 2 + 1, by monicity!, by simp [hi]⟩
  have : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional hint
  have : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.of_finite ℚ E
  refine IsAlgebraic.restrictScalars (R := ℚ) (S := E) ?_
  refine ⟨(perPoly n).map g, ?_, ?_⟩
  · rw [Ne, Polynomial.map_eq_zero_iff hg]; exact perPoly_ne_zero hn
  · have hgi : (algebraMap E K) (g Zsqrtd.sqrtd) = i := by simp [g, iE]
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_map, perPoly_map,
      RingHom.comp_apply, hgi]
    simp only [eval_sub, eval_mul, eval_X]
    have hit := phi_iterate_eq_eval i n x
    have hd : (phiND i n).2.eval x ≠ 0 := by
      intro hd; rw [hd, div_zero] at hit; exact hx0 (hper ▸ hit)
    rw [hper, eq_div_iff hd] at hit
    linear_combination -hit

open WeierstrassCurve.Affine in
/-- The coordinates of a point of odd order on `y² = x³ - x` over a field of characteristic 0
are algebraic over `ℚ`. -/
theorem isAlgebraic_of_odd_order [CharZero K] [DecidableEq K] {i : K} (hi : i ^ 2 = -1)
    {x y : K} (h : (EK K).Nonsingular x y) {m : ℕ} (hm : Odd m)
    (hP : m • (Point.some x y h : (EK K).Point) = 0) :
    IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y := by
  obtain ⟨hx0, hn, hper⟩ := periodic_of_odd_order hi two_ne_zero h hm hP
  have hx := isAlgebraic_of_periodic hi hx0 hn hper
  refine ⟨hx, ?_⟩
  have hxi : IsIntegral ℚ x := hx.isIntegral
  have hy2 : y ^ 2 = x ^ 3 - x := Wi_equation.mp h.1
  apply IsAlgebraic.of_pow two_pos
  rw [hy2]
  exact ((hxi.pow 3).sub hxi).isAlgebraic

/-- **A 2-adic absolute value on the field generated by algebraic numbers.**  If every element of
`S` is algebraic over `ℚ`, the field `ℚ(S)` embeds into `ℚ̄₂`, so it carries a nonarchimedean
absolute value with `|2| = 1/2`. -/
theorem exists_two_adic_av {L : Type*} [Field L] [CharZero L] (S : Set L)
    (hS : ∀ s ∈ S, IsAlgebraic ℚ s) :
    ∃ v : AbsoluteValue (IntermediateField.adjoin ℚ S) ℝ,
      (∀ a b, v (a + b) ≤ max (v a) (v b)) ∧ v 2 = 1 / 2 := by
  have : Algebra.IsAlgebraic ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.isAlgebraic_adjoin fun s hs => (hS s hs).isIntegral
  let σ := IsAlgClosed.lift (R := ℚ) (S := IntermediateField.adjoin ℚ S) (M := PadicAlgCl 2)
  let v := (NormedField.toAbsoluteValue (PadicAlgCl 2)).comp
    (f := (σ : IntermediateField.adjoin ℚ S →+* PadicAlgCl 2)) σ.toRingHom.injective
  refine ⟨v, fun a b => ?_, ?_⟩
  · show ‖σ (a + b)‖ ≤ max ‖σ a‖ ‖σ b‖
    rw [map_add]; exact PadicAlgCl.isNonarchimedean 2 _ _
  · show ‖σ 2‖ = 1 / 2
    rw [map_ofNat]
    have : ‖(2 : PadicAlgCl 2)‖ = ‖(2 : ℚ_[2])‖ := by
      rw [← PadicAlgCl.norm_extends, map_ofNat]
    rw [this]
    have := Padic.norm_p (p := 2)
    norm_num at this ⊢; exact this

end BsdB.Zhao
