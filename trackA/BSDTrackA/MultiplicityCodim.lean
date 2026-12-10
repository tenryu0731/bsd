import Mathlib

/-!
# Algebraic vs geometric multiplicity of the eigenvalue 1 (principle 37 (6), Y-01 correction)

Principle 37 (6) (and B247) state that in `SO(n)` the locus where the eigenvalue `1` has
multiplicity `≥ k` has codimension `k(k-1)/2`.  Y-01 (review/Y-01-machine-search.md §2) found by
point counts over `𝔽₃, 𝔽₅, 𝔽₇` that this holds for the **geometric** multiplicity
`dim ker(g - 1)` only; for the **algebraic** multiplicity `ord_{t=1} det(1 - t g)` (the analogue of
the order of vanishing of `L`) the codimension in the algebraic group (no positivity `P`) is
`⌊k/2⌋`, the generic element having a single Jordan block `(k)`, and on compact groups the two
agree because of unitarity (type `P` of principle 38).

The codimension count itself is not formalised here.  What is formalised is the mechanism, for
the smallest case `k = 3`:

* `ker_sq_sub_one_le` / `ker_pow_sub_one_le` — **with `P`**: if `β` is anisotropic and `g` an
  isometry, then `ker (g - 1)^k = ker (g - 1)` for all `k ≥ 1`, i.e. algebraic = geometric
  multiplicity at `1` (any commutative ring, any module, no finite dimension).
* `Split.witness` — **without `P`**: for the split form `β = x₁y₃ + x₃y₁ + 2x₂y₂` on `ℚ³`, the
  element `g = exp(n) ∈ SO(β)` has `(g - 1)³ = 0`, `(g - 1)² ≠ 0` and `ker (g - 1) = ℚ·e₀`:
  algebraic multiplicity 3, geometric multiplicity 1 (Jordan block `(3)`).

Linear algebra only; a correction of the wording of a principle, not progress on BSD.
-/

namespace BSDTrackA.MultiplicityCodim

section Aniso

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- **Positivity identifies the multiplicities.** For an anisotropic `β` and an isometry `g`,
`(g - 1)² x = 0 → (g - 1) x = 0`. -/
theorem ker_sq_sub_one_le (β : LinearMap.BilinForm R V) (g : Module.End R V)
    (hiso : ∀ x y, β (g x) (g y) = β x y) (haniso : ∀ x, β x x = 0 → x = 0) (x : V)
    (hx : ((g - 1 : Module.End R V) ^ 2) x = 0) : (g - 1) x = 0 := by
  set y := (g - 1) x with hy
  have hgy : g y = y := by
    have : (g - 1) y = 0 := by rw [hy, ← mul_apply_eq_comp, ← sq]; exact hx
    rw [LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at this
    exact this
  apply haniso
  have hyx : y = g x - x := by rw [hy, LinearMap.sub_apply, one_apply_eq_self]
  calc β y y = β (g x) y - β x y := by rw [hyx, LinearMap.map_sub₂, ← hyx]
    _ = β (g x) (g y) - β x y := by rw [hgy]
    _ = 0 := by rw [hiso, sub_self]

/-- The same for every power: `ker (g - 1)^k = ker (g - 1)` (`k ≥ 1`). -/
theorem ker_pow_sub_one_le (β : LinearMap.BilinForm R V) (g : Module.End R V)
    (hiso : ∀ x y, β (g x) (g y) = β x y) (haniso : ∀ x, β x x = 0 → x = 0) :
    ∀ (k : ℕ) (x : V), ((g - 1 : Module.End R V) ^ (k + 1)) x = 0 → (g - 1) x = 0 := by
  intro k
  induction k with
  | zero => intro x hx; simpa using hx
  | succ k ih =>
    intro x hx
    apply ih
    have hz := ker_sq_sub_one_le β g hiso haniso (((g - 1 : Module.End R V) ^ k) x) (by
      rw [← mul_apply_eq_comp, ← pow_add]; convert hx using 2; ring_nf)
    rw [← mul_apply_eq_comp, ← pow_succ'] at hz
    exact hz

end Aniso

namespace Split

open Matrix

/-- The split form `β(x, y) = x₀y₂ + x₂y₀ + 2x₁y₁` (Gram matrix). -/
def J : Matrix (Fin 3) (Fin 3) ℚ := !![0, 0, 1; 0, 2, 0; 1, 0, 0]

/-- `g = exp(n)`, `n = [[0,2,0],[0,0,-1],[0,0,0]] ∈ 𝔰𝔬(β)`. -/
def g : Matrix (Fin 3) (Fin 3) ℚ := !![1, 2, -1; 0, 1, -1; 0, 0, 1]

/-- **Without positivity the multiplicities differ**: `g ∈ SO(β)` (`β` non-degenerate) has
algebraic multiplicity 3 and geometric multiplicity 1 at the eigenvalue `1`. -/
theorem witness :
    gᵀ * J * g = J ∧ g.det = 1 ∧ J.det ≠ 0 ∧ (g - 1) ^ 3 = 0 ∧ (g - 1) ^ 2 ≠ 0 ∧
      ∀ v : Fin 3 → ℚ, (g - 1) *ᵥ v = 0 → v 1 = 0 ∧ v 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g, J, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  · simp [g, det_fin_three]
  · simp [J, det_fin_three]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g, pow_succ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.sub_apply,
        Matrix.one_apply]
  · intro h
    have := congrFun (congrFun h 0) 2
    simp [g, sq, Matrix.mul_apply, Fin.sum_univ_three, Matrix.sub_apply, Matrix.one_apply] at this
  · intro v hv
    have h1 := congrFun hv 1
    have h0 := congrFun hv 0
    simp [g, mulVec, dotProduct, Fin.sum_univ_three, Matrix.sub_apply, Matrix.one_apply] at h0 h1
    constructor <;> linarith

end Split

end BSDTrackA.MultiplicityCodim
