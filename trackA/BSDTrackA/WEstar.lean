import BSDTrackA.WUnif
import BSDTrackA.ZhaoLZeta

/-!
# `E₁*(z) = ζ(z) - π z̄` for `ℤ[i]`, the slope formula, and `L(E_n, 1)` as a real sum

Track E (E-01).

* `Estar_add`: `E₁*` is `ℤ[i]`-periodic (off the lattice); `Estar_I_mul`, `Estar_neg`,
  `Estar_conj`: weight-one symmetries.
* `sum_slope`: **the slope formula**.  If `N a ∈ ℤ[i]`, `a ∉ ℤ[i]` and `b + k a` is generic, then
  `Σ_{k<N} R(b + k a, a) = -N E₁*(a)`, where `R(z, w) = (℘' z - ℘' w) / (2 (℘ z - ℘ w))` is the
  (unnormalised) slope of the chord.  So `E₁*` at a torsion point is an explicit algebraic
  expression in the coordinates of torsion points (no complex multiplication theory needed).
* `Ln_one_eq_sum_Estar`: `L(E_n, 1) = (1/N) Σ_p Ψ_n(p) E₁*(z_p)` with `N = 4n`, and the sum is
  real.
-/

open Complex PeriodPair
open scoped Real ComplexConjugate

noncomputable section

namespace BSDTrackA.WEstar

open BSDTrackA.WZeta BSDTrackA.WAdd BSDTrackA.ZhaoW BSDTrackA.WUnif BSDTrackA.KronZ

/-- `E₁*(z) = ζ(z) - π z̄`. -/
def Estar (z : ℂ) : ℂ := zeta Lg z - π * conj z

lemma add_int_mul {f : ℂ → ℂ} {a c : ℂ} (h : ∀ w, f (w + a) = f w + c) (n : ℤ) :
    ∀ w, f (w + n * a) = f w + n * c := by
  induction n using Int.induction_on with
  | zero => intro w; simp
  | succ k ih =>
    intro w
    rw [show w + (((k : ℤ) + 1 : ℤ) : ℂ) * a = (w + ((k : ℤ) : ℂ) * a) + a by push_cast; ring, h,
      ih]
    push_cast; ring
  | pred k ih =>
    intro w
    have := h (w + ((-(k : ℤ) - 1 : ℤ) : ℂ) * a)
    rw [show w + ((-(k : ℤ) - 1 : ℤ) : ℂ) * a + a = w + ((-(k : ℤ) : ℤ) : ℂ) * a by
      push_cast; ring, ih] at this
    push_cast at this ⊢
    linear_combination -this

lemma E_add_lattice (z : ℂ) (m n : ℤ) : E (z + (m + n * I)) = E z - 2 * n * I := by
  have h1 := add_int_mul (f := E) (a := 1) (c := 0) (fun w ↦ by rw [E_add_one, add_zero]) m
  have h2 := add_int_mul (f := E) (a := I) (c := -2 * I) (fun w ↦ by rw [E_add_I]; ring) n
  rw [show z + (m + n * I) = (z + m * 1) + n * I by ring, h2, h1]
  ring

lemma mem_lattice_iff {l : ℂ} : l ∈ Lg.lattice ↔ ∃ m n : ℤ, l = m + n * I := by
  constructor
  · intro hl
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hl
    exact ⟨m, n, by simp [Lg]⟩
  · rintro ⟨m, n, rfl⟩
    exact PeriodPair.mem_lattice.2 ⟨m, n, by simp [Lg]⟩

/-- **Quasi-periodicity**: `ζ(z + l) = ζ(z) + π l̄`. -/
lemma zeta_add_lattice {z : ℂ} (hz : z ∉ Lg.lattice) {l : ℂ} (hl : l ∈ Lg.lattice) :
    zeta Lg (z + l) = zeta Lg z + π * conj l := by
  obtain ⟨m, n, rfl⟩ := mem_lattice_iff.1 hl
  have hz' : z + (m + n * I) ∉ Lg.lattice := fun h ↦ hz ((notMem_add_coe hl).1 h)
  rw [zeta_eq_pi_E hz', zeta_eq_pi_E hz, E_add_lattice]
  simp only [map_add, map_mul, conj_I, map_intCast]
  ring_nf

lemma Estar_add {z : ℂ} (hz : z ∉ Lg.lattice) {l : ℂ} (hl : l ∈ Lg.lattice) :
    Estar (z + l) = Estar z := by
  rw [Estar, Estar, zeta_add_lattice hz hl, map_add]
  ring

lemma Estar_I_mul (z : ℂ) : Estar (I * z) = -I * Estar z := by
  rw [Estar, Estar, zeta_I_mul, map_mul, conj_I]
  ring

lemma Estar_neg (z : ℂ) : Estar (-z) = -Estar z := by
  rw [Estar, Estar, zeta_neg, map_neg]
  ring

lemma conj_mem {x : ℂ} (hx : x ∈ Lg.lattice) : conj x ∈ Lg.lattice := by
  obtain ⟨m, n, rfl⟩ := mem_lattice_iff.1 hx
  refine mem_lattice_iff.2 ⟨m, -n, ?_⟩
  simp only [map_add, map_mul, map_intCast, conj_I]
  push_cast; ring

/-- Complex conjugation on the lattice. -/
def conjL : Lg.lattice ≃ Lg.lattice where
  toFun l := ⟨conj (l : ℂ), conj_mem l.2⟩
  invFun l := ⟨conj (l : ℂ), conj_mem l.2⟩
  left_inv l := by ext; simp
  right_inv l := by ext; simp

lemma zeta_conj (z : ℂ) : zeta Lg (conj z) = conj (zeta Lg z) := by
  rw [zeta, zeta, Complex.conj_tsum, ← conjL.tsum_eq]
  congr 1; funext l
  simp [conjL, map_add, map_div₀, map_pow, map_sub]

lemma Estar_conj (z : ℂ) : Estar (conj z) = conj (Estar z) := by
  rw [Estar, Estar, zeta_conj, map_sub, map_mul, Complex.conj_conj, Complex.conj_ofReal]

/-! ### The slope formula -/

/-- **The slope formula**: `Σ_{k<N} R(b + k a, a) = -N E₁*(a)` for an `N`-division point `a`. -/
theorem sum_slope {N : ℕ} {a b : ℂ} (ha : a ∉ Lg.lattice) (hNa : (N : ℂ) * a ∈ Lg.lattice)
    (hb : ∀ k < N, b + k * a ∉ Lg.lattice)
    (hb' : ∀ k < N, ℘[Lg] (b + k * a) ≠ ℘[Lg] a) :
    ∑ k ∈ Finset.range N, slopeW Lg (b + k * a) a = -(N : ℂ) * Estar a := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hb0 : b ∉ Lg.lattice := by simpa using hb 0 hN
  have hterm : ∀ k < N, slopeW Lg (b + k * a) a =
      zeta Lg (b + ((k + 1 : ℕ) : ℂ) * a) - zeta Lg (b + (k : ℕ) * a) - zeta Lg a := by
    intro k hk
    have hk1 : b + k * a + a ∉ Lg.lattice := by
      rcases Nat.lt_or_ge (k + 1) N with h | h
      · have := hb (k + 1) h; push_cast at this; convert this using 1; ring_nf
      · have hkN : k + 1 = N := by omega
        intro hmem
        apply hb0
        have : b + k * a + a = b + (N : ℂ) * a := by rw [← hkN]; push_cast; ring
        rw [this] at hmem
        simpa using sub_mem hmem hNa
    have hZ := zeta_add_theorem Lg (b := a) (hb k hk) ha hk1
    have hpq : ℘[Lg] (b + k * a) - ℘[Lg] a ≠ 0 := sub_ne_zero.2 (hb' k hk)
    rw [slopeW, div_eq_iff (mul_ne_zero two_ne_zero hpq)]
    push_cast
    rw [show b + ((k : ℂ) + 1) * a = b + k * a + a by ring]
    linear_combination -2 * hZ
  rw [Finset.sum_congr rfl fun k hk ↦ hterm k (Finset.mem_range.1 hk), Finset.sum_sub_distrib,
    Finset.sum_range_sub (fun k ↦ zeta Lg (b + (k : ℕ) * a)), Finset.sum_const,
    Finset.card_range]
  simp only [Nat.cast_zero, zero_mul, add_zero, nsmul_eq_mul]
  rw [zeta_add_lattice hb0 hNa, Estar, map_mul, Complex.conj_natCast]
  ring

/-! ### `L(E_n, 1)` -/

variable {n : ℕ}

/-- The division point `z_p = (p₁ + p₂ i) / N`. -/
def zp (N : ℕ) (p : ZMod N × ZMod N) : ℂ :=
  (((p.1.val : ℝ) / N : ℝ) : ℂ) + (((p.2.val : ℝ) / N : ℝ) : ℂ) * I

lemma re_Estar_zp (N : ℕ) (p : ZMod N × ZMod N) :
    (Estar (zp N p)).re = (zeta Lg (zp N p)).re - π * ((p.1.val : ℝ) / N) := by
  simp [Estar, zp, Complex.mul_re]

theorem Ln_one_eq_sum_re (hsq : Squarefree n) (hn : Odd n) :
    haveI : NeZero n := ⟨by rintro rfl; simp at hn⟩
    Family.Ln n hsq hn 1 = (1 / ((4 * n : ℕ) : ℂ)) *
      ∑ p : ZMod (4 * n) × ZMod (4 * n), Family.Ψn n p * (((Estar (zp (4 * n) p)).re : ℝ) : ℂ) := by
  have : NeZero n := ⟨by rintro rfl; simp at hn⟩
  rw [Ln_one_eq_sum_zeta hsq hn, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [re_Estar_zp]
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hN : ((4 * n : ℕ) : ℂ) ≠ 0 := by
    have := NeZero.ne n; exact_mod_cast (by omega : 4 * n ≠ 0)
  simp only [zp]
  push_cast
  field_simp

end BSDTrackA.WEstar
