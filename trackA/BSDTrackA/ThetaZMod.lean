import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.NumberTheory.LSeries.HurwitzZetaOdd
import Mathlib.Data.ZMod.Basic
import BSDTrackA.CM32Product

/-!
# Theta functions with periodic weights and their functional equations

For `Φ : ZMod N → ℂ` and `t > 0`:
* `Σ_{a ∈ ℤ} Φ(a) e^{-π a² t} = (N² t)^{-1/2} Σ_{n ∈ ℤ} Φ̂(n) e^{-π n² / (N² t)}`,
* `Σ_{a ∈ ℤ} Φ(a) a e^{-π a² t} = N (N² t)^{-3/2} Σ_{n ∈ ℤ} (-i n) Φ̂(n) e^{-π n² / (N² t)}`,
where `Φ̂(n) = Σ_{r} Φ(r) e^{2πi r n / N}`.

Proof: split `ℤ` by residues mod `N`; each class is a Hurwitz kernel `evenKernel (r/N)` (resp.
`oddKernel`), whose functional equation (Poisson summation, in Mathlib) produces
`cosKernel (r/N)` (resp. `sinKernel`), whose integer expansion recombines into `Φ̂`.
This is the engine for the functional equations of whole families of twisted theta series.
-/

open Real Complex HurwitzZeta

namespace BSDTrackA.ThetaZMod

variable {N : ℕ} [NeZero N]

/-- The (unnormalised, `+`-sign) discrete Fourier transform, as a function on `ℤ`. -/
noncomputable def dual (Φ : ZMod N → ℂ) (n : ℤ) : ℂ :=
  ∑ r : ZMod N, Φ r * cexp (2 * π * I * ((r.val : ℝ) / N) * n)

/-- `ℤ ≃ ZMod N × ℤ`, `r.val + N j ↤ (r, j)`. -/
def resEquiv : ZMod N × ℤ ≃ ℤ where
  toFun x := (x.1.val : ℤ) + N * x.2
  invFun a := ((a : ZMod N), (a - ((a : ZMod N).val : ℤ)) / N)
  left_inv x := by
    obtain ⟨r, j⟩ := x
    have hN : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
    have hr : (((r.val : ℤ) + N * j : ℤ) : ZMod N) = r := by
      push_cast; simp
    simp only [Prod.mk.injEq]
    refine ⟨hr, ?_⟩
    rw [hr, show (r.val : ℤ) + N * j - r.val = N * j by ring, Int.mul_ediv_cancel_left _ hN]
  right_inv a := by
    have hN : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
    simp only
    rw [ZMod.val_intCast]
    have h2 : a - a % N = N * (a / N) := by linarith [Int.emod_add_ediv_mul a N]
    rw [h2, Int.mul_ediv_cancel_left _ hN]
    linarith [Int.emod_add_ediv_mul a N]

lemma resEquiv_apply (r : ZMod N) (j : ℤ) : resEquiv (r, j) = (r.val : ℤ) + N * j := rfl

lemma cast_resEquiv (r : ZMod N) (j : ℤ) : (((r.val : ℤ) + N * j : ℤ) : ZMod N) = r := by
  rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self N,
    zero_mul, add_zero, ZMod.natCast_zmod_val r]

/-- Splitting a summable family on `ℤ` by residues mod `N`. -/
lemma hasSum_split {f : ℤ → ℂ} (hf : Summable f) (g : ZMod N → ℂ)
    (hg : ∀ r, HasSum (fun j : ℤ ↦ f ((r.val : ℤ) + N * j)) (g r)) :
    HasSum f (∑ r, g r) := by
  have h1 : HasSum (f ∘ (resEquiv (N := N))) (∑' a, f a) := by
    rw [resEquiv.hasSum_iff]; exact hf.hasSum
  have h2 := h1.prod_fiberwise (f := fun x : ZMod N × ℤ ↦ f (resEquiv (N := N) x)) (g := g)
    (fun r ↦ by simpa [resEquiv_apply] using hg r)
  rw [(hasSum_fintype g).unique h2]
  exact hf.hasSum

lemma norm_le_sum (Φ : ZMod N → ℂ) (r : ZMod N) : ‖Φ r‖ ≤ ∑ s, ‖Φ s‖ :=
  Finset.single_le_sum (f := fun s ↦ ‖Φ s‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ r)

lemma summable_even (Φ : ZMod N → ℂ) {t : ℝ} (ht : 0 < t) :
    Summable (fun a : ℤ ↦ Φ a * rexp (-π * (a : ℝ) ^ 2 * t)) := by
  have hs := (CM32.summable_exp_sq (c := π * t) (by positivity)).mul_left (∑ s, ‖Φ s‖)
  refine Summable.of_norm_bounded hs fun a ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [show -π * (a : ℝ) ^ 2 * t = -(π * t) * (a : ℝ) ^ 2 by ring]
  exact mul_le_mul_of_nonneg_right (norm_le_sum Φ _) (Real.exp_pos _).le

lemma summable_odd (Φ : ZMod N → ℂ) {t : ℝ} (ht : 0 < t) :
    Summable (fun a : ℤ ↦ Φ a * a * rexp (-π * (a : ℝ) ^ 2 * t)) := by
  have hs := (CM32.summable_abs_mul_exp (c := π * t) (by positivity)).mul_left (∑ s, ‖Φ s‖)
  refine Summable.of_norm_bounded hs fun a ↦ ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_intCast]
  rw [show -π * (a : ℝ) ^ 2 * t = -(π * t) * (a : ℝ) ^ 2 by ring, mul_assoc]
  exact mul_le_mul_of_nonneg_right (norm_le_sum Φ _) (by positivity)

/-- Residue decomposition, even case. -/
lemma hasSum_even_kernel (Φ : ZMod N → ℂ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun a : ℤ ↦ Φ a * rexp (-π * (a : ℝ) ^ 2 * t))
      (∑ r, Φ r * evenKernel (((r.val : ℝ) / N : ℝ) : UnitAddCircle) ((N : ℝ) ^ 2 * t)) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  refine hasSum_split (summable_even Φ ht) _ fun r ↦ ?_
  have h := hasSum_int_evenKernel ((r.val : ℝ) / N) (show 0 < (N : ℝ) ^ 2 * t by positivity)
  rw [← hasSum_ofReal] at h
  refine (h.mul_left (Φ r)).congr_fun fun j ↦ ?_
  rw [cast_resEquiv]
  congr 3
  push_cast
  field_simp
  ring

/-- Residue decomposition, odd case (weight `a`). -/
lemma hasSum_odd_kernel (Φ : ZMod N → ℂ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun a : ℤ ↦ Φ a * a * rexp (-π * (a : ℝ) ^ 2 * t))
      (∑ r, Φ r * N * oddKernel (((r.val : ℝ) / N : ℝ) : UnitAddCircle) ((N : ℝ) ^ 2 * t)) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  refine hasSum_split (summable_odd Φ ht) _ fun r ↦ ?_
  have h := hasSum_int_oddKernel ((r.val : ℝ) / N) (show 0 < (N : ℝ) ^ 2 * t by positivity)
  rw [← hasSum_ofReal] at h
  refine (h.mul_left (Φ r * N)).congr_fun fun j ↦ ?_
  rw [cast_resEquiv]
  have hexp : rexp (-π * ((j : ℝ) + (r.val : ℝ) / N) ^ 2 * ((N : ℝ) ^ 2 * t)) =
      rexp (-π * ((((r.val : ℤ) + N * j : ℤ) : ℤ) : ℝ) ^ 2 * t) := by
    congr 1; push_cast; field_simp; ring
  rw [hexp]
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  push_cast
  field_simp
  ring

/-- **Functional equation, even case.** -/
theorem hasSum_even_dual (Φ : ZMod N → ℂ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ ↦ (((N : ℝ) ^ 2 * t) ^ (-(1 / 2 : ℝ)) : ℝ) * dual Φ n *
        rexp (-π * (n : ℝ) ^ 2 * (1 / ((N : ℝ) ^ 2 * t))))
      (∑ r, Φ r * evenKernel (((r.val : ℝ) / N : ℝ) : UnitAddCircle) ((N : ℝ) ^ 2 * t)) := by
  have hx : 0 < (N : ℝ) ^ 2 * t := by
    have : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    positivity
  have h : ∀ r : ZMod N, HasSum (fun n : ℤ ↦ Φ r * (((N : ℝ) ^ 2 * t) ^ (-(1 / 2 : ℝ)) : ℝ) *
      (cexp (2 * π * I * (((r.val : ℝ) / N : ℝ) : ℂ) * n) *
        rexp (-π * (n : ℝ) ^ 2 * (1 / ((N : ℝ) ^ 2 * t)))))
      (Φ r * evenKernel (((r.val : ℝ) / N : ℝ) : UnitAddCircle) ((N : ℝ) ^ 2 * t)) := by
    intro r
    have h1 := (hasSum_int_cosKernel ((r.val : ℝ) / N) (one_div_pos.2 hx)).mul_left
      (Φ r * (((N : ℝ) ^ 2 * t) ^ (-(1 / 2 : ℝ)) : ℝ))
    convert h1 using 1
    rw [evenKernel_functional_equation, Real.rpow_neg hx.le, one_div]
    push_cast; ring
  convert hasSum_sum (fun r _ ↦ h r) using 1
  funext n
  simp only [dual, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  push_cast; ring

/-- **Functional equation, odd case.** -/
theorem hasSum_odd_dual (Φ : ZMod N → ℂ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ ↦ ((N * ((N : ℝ) ^ 2 * t) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * (-I * n) * dual Φ n *
        rexp (-π * (n : ℝ) ^ 2 * (1 / ((N : ℝ) ^ 2 * t))))
      (∑ r, Φ r * N * oddKernel (((r.val : ℝ) / N : ℝ) : UnitAddCircle) ((N : ℝ) ^ 2 * t)) := by
  have hx : 0 < (N : ℝ) ^ 2 * t := by
    have : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    positivity
  have h : ∀ r : ZMod N, HasSum (fun n : ℤ ↦ Φ r * ((N * ((N : ℝ) ^ 2 * t) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
      (-I * n * cexp (2 * π * I * (((r.val : ℝ) / N : ℝ) : ℂ) * n) *
        rexp (-π * (n : ℝ) ^ 2 * (1 / ((N : ℝ) ^ 2 * t)))))
      (Φ r * N * oddKernel (((r.val : ℝ) / N : ℝ) : UnitAddCircle) ((N : ℝ) ^ 2 * t)) := by
    intro r
    have h1 := (hasSum_int_sinKernel ((r.val : ℝ) / N) (one_div_pos.2 hx)).mul_left
      (Φ r * ((N * ((N : ℝ) ^ 2 * t) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ))
    convert h1 using 1
    rw [oddKernel_functional_equation, Real.rpow_neg hx.le, one_div]
    push_cast; ring
  convert hasSum_sum (fun r _ ↦ h r) using 1
  funext n
  simp only [dual, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  push_cast; ring

/-! ## Two-dimensional lattice version -/

lemma hasSum_prod {f g : ℤ → ℂ} {A B : ℂ} (hf : HasSum f A) (hg : HasSum g B) :
    HasSum (fun x : ℤ × ℤ ↦ f x.1 * g x.2) (A * B) :=
  hf.mul hg (summable_mul_of_summable_norm (summable_norm_iff.2 hf.summable)
    (summable_norm_iff.2 hg.summable))

/-- Two-dimensional dual: `Ψ̂(m, n) = Σ_{(r,s)} Ψ(r,s) e^{2πi (r m + s n)/N}`. -/
noncomputable def dual2 (Ψ : ZMod N × ZMod N → ℂ) (y : ℤ × ℤ) : ℂ :=
  ∑ p : ZMod N × ZMod N, Ψ p * (cexp (2 * π * I * ((p.1.val : ℝ) / N) * y.1) *
    cexp (2 * π * I * ((p.2.val : ℝ) / N) * y.2))

/-- The common value of both sides of the 2D functional equation. -/
noncomputable def kval (Ψ : ZMod N × ZMod N → ℂ) (t : ℝ) : ℂ :=
  ∑ p : ZMod N × ZMod N, Ψ p *
    ((N : ℂ) * oddKernel (((p.1.val : ℝ) / N : ℝ) : UnitAddCircle) ((N : ℝ) ^ 2 * t) *
      evenKernel (((p.2.val : ℝ) / N : ℝ) : UnitAddCircle) ((N : ℝ) ^ 2 * t))

/-- Indicator of a residue class. -/
noncomputable def delta (r : ZMod N) (a : ZMod N) : ℂ := if a = r then 1 else 0

lemma sum_delta (r : ZMod N) (F : ZMod N → ℂ) : ∑ a, delta r a * F a = F r := by
  simp [delta]

lemma dual_delta (r : ZMod N) (n : ℤ) :
    dual (delta r) n = cexp (2 * π * I * ((r.val : ℝ) / N) * n) := by
  simp [dual, delta]

lemma hasSum_odd_delta (r : ZMod N) {t : ℝ} (ht : 0 < t) :
    HasSum (fun a : ℤ ↦ delta r a * a * rexp (-π * (a : ℝ) ^ 2 * t))
      ((N : ℂ) * oddKernel (((r.val : ℝ) / N : ℝ) : UnitAddCircle) ((N : ℝ) ^ 2 * t)) := by
  convert hasSum_odd_kernel (delta r) ht using 1
  simp [delta]

lemma hasSum_even_delta (r : ZMod N) {t : ℝ} (ht : 0 < t) :
    HasSum (fun a : ℤ ↦ delta r a * rexp (-π * (a : ℝ) ^ 2 * t))
      (evenKernel (((r.val : ℝ) / N : ℝ) : UnitAddCircle) ((N : ℝ) ^ 2 * t)) := by
  convert hasSum_even_kernel (delta r) ht using 1
  simp [delta]

lemma sum_delta2 (x : ℤ × ℤ) (F : ZMod N × ZMod N → ℂ) :
    ∑ p : ZMod N × ZMod N, F p * (delta p.1 x.1 * delta p.2 x.2) = F (x.1, x.2) := by
  rw [Fintype.sum_eq_single ((x.1 : ZMod N), (x.2 : ZMod N))]
  · simp [delta]
  · intro p hp
    by_cases h1 : (x.1 : ZMod N) = p.1
    · have h2 : (x.2 : ZMod N) ≠ p.2 := fun h2 ↦ hp (Prod.ext h1.symm h2.symm)
      simp [delta, h2]
    · simp [delta, h1]

/-- **2D lattice sum, direct side**: `Σ Ψ(a,b) a e^{-π(a²+b²)t} = kval Ψ t`. -/
theorem hasSum_lattice (Ψ : ZMod N × ZMod N → ℂ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun x : ℤ × ℤ ↦ Ψ ((x.1 : ZMod N), (x.2 : ZMod N)) * x.1 *
      rexp (-π * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) * t)) (kval Ψ t) := by
  have h : ∀ p : ZMod N × ZMod N, HasSum (fun x : ℤ × ℤ ↦ Ψ p *
      ((delta p.1 x.1 * x.1 * rexp (-π * (x.1 : ℝ) ^ 2 * t)) *
        (delta p.2 x.2 * rexp (-π * (x.2 : ℝ) ^ 2 * t))))
      (Ψ p * ((N : ℂ) * oddKernel (((p.1.val : ℝ) / N : ℝ) : UnitAddCircle) ((N : ℝ) ^ 2 * t) *
        evenKernel (((p.2.val : ℝ) / N : ℝ) : UnitAddCircle) ((N : ℝ) ^ 2 * t))) := fun p ↦
    (hasSum_prod (hasSum_odd_delta p.1 ht) (hasSum_even_delta p.2 ht)).mul_left (Ψ p)
  unfold kval
  convert hasSum_sum (fun p _ ↦ h p) using 1
  funext x
  rw [← sum_delta2 x (fun q ↦ Ψ q * x.1 * rexp (-π * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) * t))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have : rexp (-π * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) * t) =
      rexp (-π * (x.1 : ℝ) ^ 2 * t) * rexp (-π * (x.2 : ℝ) ^ 2 * t) := by
    rw [← Real.exp_add]; ring_nf
  rw [this]; push_cast; ring

/-- **2D lattice sum, dual side**: the Fourier-dual expansion of the same value. -/
theorem hasSum_lattice_dual (Ψ : ZMod N × ZMod N → ℂ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun y : ℤ × ℤ ↦ ((N * ((N : ℝ) ^ 2 * t) ^ (-(3 / 2 : ℝ)) *
        ((N : ℝ) ^ 2 * t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-I * y.1) * dual2 Ψ y *
        rexp (-π * ((y.1 : ℝ) ^ 2 + (y.2 : ℝ) ^ 2) * (1 / ((N : ℝ) ^ 2 * t)))) (kval Ψ t) := by
  have h : ∀ p : ZMod N × ZMod N, HasSum (fun y : ℤ × ℤ ↦ Ψ p *
      ((((N * ((N : ℝ) ^ 2 * t) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * (-I * y.1) * dual (delta p.1) y.1 *
        rexp (-π * (y.1 : ℝ) ^ 2 * (1 / ((N : ℝ) ^ 2 * t)))) *
       ((((N : ℝ) ^ 2 * t) ^ (-(1 / 2 : ℝ)) : ℝ) * dual (delta p.2) y.2 *
        rexp (-π * (y.2 : ℝ) ^ 2 * (1 / ((N : ℝ) ^ 2 * t))))))
      (Ψ p * ((N : ℂ) * oddKernel (((p.1.val : ℝ) / N : ℝ) : UnitAddCircle) ((N : ℝ) ^ 2 * t) *
        evenKernel (((p.2.val : ℝ) / N : ℝ) : UnitAddCircle) ((N : ℝ) ^ 2 * t))) := by
    intro p
    have h1 := hasSum_odd_dual (delta p.1) ht
    have h2 := hasSum_even_dual (delta p.2) ht
    have := (hasSum_prod h1 h2).mul_left (Ψ p)
    convert this using 1
    · simp [delta]
  unfold kval
  convert hasSum_sum (fun p _ ↦ h p) using 1
  funext y
  simp only [dual2, dual_delta, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have : rexp (-π * ((y.1 : ℝ) ^ 2 + (y.2 : ℝ) ^ 2) * (1 / ((N : ℝ) ^ 2 * t))) =
      rexp (-π * (y.1 : ℝ) ^ 2 * (1 / ((N : ℝ) ^ 2 * t))) *
        rexp (-π * (y.2 : ℝ) ^ 2 * (1 / ((N : ℝ) ^ 2 * t))) := by
    rw [← Real.exp_add]; ring_nf
  rw [this]; push_cast; ring

end BSDTrackA.ThetaZMod
