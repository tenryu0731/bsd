import Mathlib
import BSDTrackA.FormNoGo

/-!
# Base dimension: fibre duality is never a carrier of the derived pairing (B-35)

Campaign B-35 (bsd-research/log/B.md B460–B462, review/B-35-cc-model.md) asked why the
`Ш`-direction analogue of Schneider's conjecture (`Sch^Ш`) holds over `ℂ(C)` although `Ш` is
infinite there.  Over `ℂ(C)` the base `C` has (étale) dimension 2 and the Selmer analogue
`H¹(C, j_* V)` carries the Poincaré cup product, non-degenerate on all of it: there is no
monodromy operator at all.  Adding a third direction (a circle with monodromy `γ = exp N`:
the constant field of `𝔽_q(C)`, or the local monodromy of `ℂ((t))(C)`) the arithmetic Selmer
space becomes `ker N` inside the fibre cohomology `W`, and the derived (Bockstein) pairing is the
fibre form `B` restricted to `ker N` (invariants → coinvariants → dual; cf. Ulmer,
arXiv:1101.1939, Lecture 2, Prop. 9.4).  The lemmas below show that a non-degenerate fibre form
never forces non-degeneracy on `ker N`: that happens iff `N = 0`.  The only way a form forces
`N = 0` is anisotropy (positivity, type `P` of principle 38).

* `bilin_ker_radical_of_ne_zero` — if `N` is nilpotent, `N ≠ 0` and `B (N x) y = ε B x (N y)`,
  there is `x ≠ 0` in `ker N` orthogonal to all of `ker N` (no non-degeneracy hypothesis on `B`).
* `nondeg_on_ker_iff` — for a non-degenerate `B`: `B|ker N` is non-degenerate `↔ N = 0`.
* `eq_zero_of_anisotropic` — an anisotropic `B` admits no non-zero nilpotent `ε`-adjoint `N`.
* `Kummer.*` — the concrete model of B-35 §2 (Kummer surface of `E₁ × E₂`, `E₂` a Tate curve
  over `ℂ((t))`): `W = H¹(E₁) ⊗ H¹(E₂)` with `B = J ⊗ J` (signature `(2,2)`), `N = 1 ⊗ n`;
  `N ≠ 0`, `N² = 0`, and `ker N` (the `Ш` direction of the quadratic twist over `ℂ((t))(x)`) is
  totally isotropic, so the derived pairing vanishes identically there.

Linear algebra only; these are obstructions to a strategy, not progress on BSD.
-/

namespace BsdB.BaseDimension

open BSDTrackA.FormNoGo

section General

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **Radical of the derived pairing.** If `N` is nilpotent and non-zero and
`B (N x) y = ε * B x (N y)`, then some non-zero `x ∈ ker N` is `B`-orthogonal to every
`y ∈ ker N`. -/
theorem bilin_ker_radical_of_ne_zero (B : LinearMap.BilinForm K V) (N : Module.End K V) (ε : K)
    (hN : ∀ x y, B (N x) y = ε * B x (N y)) (hnil : IsNilpotent N) (hne : N ≠ 0) :
    ∃ x : V, x ≠ 0 ∧ N x = 0 ∧ ∀ y, N y = 0 → B x y = 0 := by
  classical
  have hex : ∃ m, N ^ m = 0 := hnil
  have hmz : N ^ Nat.find hex = 0 := Nat.find_spec hex
  have hm0 : Nat.find hex ≠ 0 := by
    intro h0
    apply hne
    rw [h0, pow_zero] at hmz
    calc N = N * 1 := (mul_one N).symm
      _ = 0 := by rw [hmz, mul_zero]
  have hm1 : Nat.find hex ≠ 1 := by
    intro h1
    apply hne
    rw [h1, pow_one] at hmz
    exact hmz
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hk1 : 1 ≤ k := by omega
  have hNk : N ^ k ≠ 0 := Nat.find_min hex (by omega)
  obtain ⟨v, hv⟩ : ∃ v, (N ^ k) v ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hNk (LinearMap.ext hcon)
  refine ⟨(N ^ k) v, hv, ?_, ?_⟩
  · rw [← Module.End.mul_apply, ← pow_succ', ← hk, hmz, LinearMap.zero_apply]
  · intro y hy
    rw [bilin_pow_apply B N ε hN]
    have : (N ^ k) y = 0 := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [pow_succ, Module.End.mul_apply, hy, map_zero]
    rw [this, map_zero, mul_zero]

/-- **Base-dimension lemma.** For a non-degenerate `B` and a nilpotent `ε`-adjoint `N`, the
restriction of `B` to `ker N` is non-degenerate iff `N = 0`. -/
theorem nondeg_on_ker_iff (B : LinearMap.BilinForm K V) (N : Module.End K V) (ε : K)
    (hN : ∀ x y, B (N x) y = ε * B x (N y)) (hnil : IsNilpotent N)
    (hB : ∀ x, (∀ y, B x y = 0) → x = 0) :
    (∀ x, N x = 0 → (∀ y, N y = 0 → B x y = 0) → x = 0) ↔ N = 0 := by
  constructor
  · intro hker
    by_contra hne
    obtain ⟨x, hx0, hxN, hxB⟩ := bilin_ker_radical_of_ne_zero B N ε hN hnil hne
    exact hx0 (hker x hxN hxB)
  · rintro rfl x _ hx
    exact hB x fun y => hx y (LinearMap.zero_apply y)

/-- **Positivity is the only form-theoretic carrier.** If `B` is anisotropic, every nilpotent
`ε`-adjoint `N` vanishes. -/
theorem eq_zero_of_anisotropic (B : LinearMap.BilinForm K V) (N : Module.End K V) (ε : K)
    (hN : ∀ x y, B (N x) y = ε * B x (N y)) (hnil : IsNilpotent N)
    (haniso : ∀ x, B x x = 0 → x = 0) : N = 0 := by
  classical
  by_contra hne
  obtain ⟨x, hx0, hxN, hxB⟩ := bilin_ker_radical_of_ne_zero B N ε hN hnil hne
  exact hx0 (haniso x (hxB x hxN))

end General

/-! ### The Kummer model (B-35 §2)

Basis `a₁⊗b₁, a₁⊗b₂, a₂⊗b₁, a₂⊗b₂` of `H¹(E₁) ⊗ H¹(E₂)`; `J(a₁,a₂) = 1`, `J(b₁,b₂) = 1`;
the Tate-curve monodromy is `b₂ ↦ b₁`, `b₁ ↦ 0` on `H¹(E₂)`. -/

namespace Kummer

/-- `N = 1 ⊗ n`: `a_i ⊗ b₂ ↦ a_i ⊗ b₁`, `a_i ⊗ b₁ ↦ 0`. -/
def N (x : Fin 4 → ℚ) : Fin 4 → ℚ := ![x 1, 0, x 3, 0]

/-- `B = J ⊗ J`. -/
def B (x y : Fin 4 → ℚ) : ℚ := x 0 * y 3 - x 1 * y 2 - x 2 * y 1 + x 3 * y 0

theorem B_symm (x y : Fin 4 → ℚ) : B x y = B y x := by
  unfold B; ring

theorem N_skew (x y : Fin 4 → ℚ) : B (N x) y + B x (N y) = 0 := by
  simp [B, N] <;> ring

theorem B_nondeg (x : Fin 4 → ℚ) (h : ∀ y, B x y = 0) : x = 0 := by
  have h0 := h ![1, 0, 0, 0]
  have h1 := h ![0, 1, 0, 0]
  have h2 := h ![0, 0, 1, 0]
  have h3 := h ![0, 0, 0, 1]
  simp [B] at h0 h1 h2 h3
  funext i
  fin_cases i <;> simp [h0, h1, h2, h3]

theorem N_sq (x : Fin 4 → ℚ) : N (N x) = 0 := by
  funext i
  fin_cases i <;> simp [N]

theorem N_ne_zero : N ![0, 1, 0, 0] ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [N] at this

/-- The `Ш` direction `ker N` is 2-dimensional (`x₁ = x₃ = 0`) and totally isotropic: the
derived pairing vanishes identically on it. -/
theorem ker_isotropic (x y : Fin 4 → ℚ) (hx : N x = 0) (hy : N y = 0) : B x y = 0 := by
  have hx1 := congrFun hx 0
  have hx3 := congrFun hx 2
  have hy1 := congrFun hy 0
  have hy3 := congrFun hy 2
  simp [N] at hx1 hx3 hy1 hy3
  simp [B, hx1, hx3, hy1, hy3]

/-- Two independent vectors of `ker N`. -/
theorem ker_two : N ![1, 0, 0, 0] = 0 ∧ N ![0, 0, 1, 0] = 0 := by
  constructor <;> (funext i; fin_cases i <;> simp [N])

end Kummer

end BsdB.BaseDimension
