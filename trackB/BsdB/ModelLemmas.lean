import Mathlib

/-!
# Small assumption-free lemmas from the model campaigns (L-11)

Three elementary statements proposed to the Lean thread by research campaigns. None of them is
about `L(E, s)`; they fix the linear-algebra or combinatorial core of a model so that later
campaigns can cite a checked statement.

* **Lemma S** (H-24 §6; walls map, principle 20, axiom form `A6b`):
  `nilpotent_eq_zero_iff_sepLeft_ker`. For a nilpotent `N` that is self-adjoint or skew-adjoint
  for a bilinear form `B` (`B (N x) y = ε * B x (N y)`) with trivial left kernel,
  `N = 0 ↔` the restriction of `B` to `ker N` has trivial left kernel. This is the converse
  direction of B125 / B140 (`BSDTrackA.FormNoGo.isotropic_span_jordan_chain`: a Jordan chain
  makes part of the form isotropic). The core is `exists_mem_ker_mem_range`: a nonzero nilpotent
  has a nonzero vector in `ker N ∩ range N`.
* **The invisibility lemma and the shuffle** (B-25 §5, item 4): for an antisymmetric kernel `F`
  on a finite set, `∑ F(x,y) g(x) g(y) = 0` (`antisymm_quadratic_eq_zero`); for a piecewise
  constant `1`-form with increments `a₁, …, aₙ` along a path, the iterated integral
  `∫ω ω = ½ (∫ω)²` (`iter2_eq_half_sq`).
* **Lemma L** (H-23 §3): in a "cellular" model whose lengths are `ℕ`-combinations of the lengths
  of the `E` edges of a connected graph with all vertex degrees `≥ 3` and first Betti number
  `b`, the length group has `ℚ`-rank `≤ E ≤ 3 (b - 1)` (`rank_le_of_cellular`). So a finite
  rank `r` of the analytic side and an infinite-rank length group do not coexist in such models.

H-23's proposition J (`ord_{s=0} det(I - B e^{-sL}) ≥ b₁ + corank G` on a metric graph) needs the
edge-transfer determinant of a metric graph and is not formalised here.
-/

namespace BsdB.ModelLemmas

open Module

/-! ### Lemma S (H-24) -/

section LemmaS

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- A nonzero nilpotent endomorphism has a nonzero vector in `ker N ∩ range N`. -/
theorem exists_mem_ker_mem_range (N : Module.End K V) (hN : IsNilpotent N) (hN0 : N ≠ 0) :
    ∃ w : V, w ≠ 0 ∧ N w = 0 ∧ ∃ u, N u = w := by
  classical
  have hex : ∃ k : ℕ, N ^ (k + 1) = 0 := by
    obtain ⟨n, hn⟩ := hN
    rcases n with _ | n
    · have h1 : (1 : Module.End K V) = 0 := by simpa using hn
      exact absurd (by rw [← one_mul N, h1, zero_mul]) hN0
    · exact ⟨n, hn⟩
  have hk0 : Nat.find hex ≠ 0 := by
    intro h
    have hs := Nat.find_spec hex
    rw [h, zero_add, pow_one] at hs
    exact hN0 hs
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := Nat.exists_eq_succ_of_ne_zero hk0
  have hne : N ^ (j + 1) ≠ 0 := Nat.find_min hex (by omega)
  obtain ⟨v, hv⟩ : ∃ v, (N ^ (j + 1)) v ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (LinearMap.ext h)
  refine ⟨(N ^ (j + 1)) v, hv, ?_, (N ^ j) v, ?_⟩
  · have hs := Nat.find_spec hex
    rw [hj] at hs
    rw [← Module.End.mul_apply, ← pow_succ', hs, LinearMap.zero_apply]
  · rw [← Module.End.mul_apply, ← pow_succ']

/-- **Lemma S** (H-24 §6). Let `B` be a bilinear form with trivial left kernel and `N` a nilpotent
endomorphism with `B (N x) y = ε * B x (N y)` (self-adjoint for `ε = 1`, skew for `ε = -1`).
Then `N = 0` iff the restriction of `B` to `ker N` has trivial left kernel. The direction `⇐`
uses neither the non-degeneracy of `B` nor finite dimension. -/
theorem nilpotent_eq_zero_iff_sepLeft_ker (B : LinearMap.BilinForm K V)
    (hB : LinearMap.SeparatingLeft B) (N : Module.End K V) (hN : IsNilpotent N) (ε : K)
    (hadj : ∀ x y, B (N x) y = ε * B x (N y)) :
    N = 0 ↔ ∀ x, N x = 0 → (∀ y, N y = 0 → B x y = 0) → x = 0 := by
  constructor
  · rintro rfl x _ hx
    exact hB x fun y => hx y rfl
  · intro h
    by_contra hN0
    obtain ⟨w, hw0, hNw, u, rfl⟩ := exists_mem_ker_mem_range N hN hN0
    refine hw0 (h _ hNw fun y hy => ?_)
    rw [hadj, hy, map_zero, mul_zero]

end LemmaS

/-! ### The invisibility lemma and the shuffle (B-25) -/

section Shuffle

variable {K : Type*} [Field K] [CharZero K]

/-- **Invisibility** (B-25): an antisymmetric kernel pairs any `g` with itself to `0`. -/
theorem antisymm_quadratic_eq_zero {ι : Type*} [Fintype ι] (F : ι → ι → K)
    (hF : ∀ x y, F x y = -F y x) (g : ι → K) :
    ∑ x, ∑ y, F x y * g x * g y = 0 := by
  set S := ∑ x, ∑ y, F x y * g x * g y with hS
  have h : S = -S := by
    rw [hS]
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hF y x]
    ring
  have h2 : (2 : K) * S = 0 := by linear_combination h
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-- The iterated integral `∫_{t₁ < t₂} ω(t₁) ω(t₂)` of a piecewise constant `1`-form along a path
of unit segments, where `ω = aᵢ dt` on the `i`-th segment (in order). Splitting off the first
segment: both points in it give `a²/2`, the first in it and the second later give
`a · (a₂ + ⋯ + aₙ)`, both later give the iterated integral of the rest. -/
def iter2 : List K → K
  | [] => 0
  | a :: l => a ^ 2 / 2 + a * l.sum + iter2 l

/-- **Shuffle** (B-25): `∫ω ω = ½ (∫ω)²` for a piecewise constant `1`-form. -/
theorem iter2_eq_half_sq (l : List K) : iter2 l = l.sum ^ 2 / 2 := by
  induction l with
  | nil => simp [iter2]
  | cons a l ih =>
    rw [iter2, ih, List.sum_cons]
    ring

end Shuffle

/-! ### Lemma L (H-23) -/

/-- Edge count of a connected graph with all vertex degrees `≥ 3` (`3V ≤ 2E`, handshake) and
first Betti number `b` (`E - V + 1 = b`): `E ≤ 3 (b - 1)`. -/
theorem edges_le_of_degree_ge_three {V E b : ℕ} (hdeg : 3 * V ≤ 2 * E)
    (heuler : E + 1 = V + b) : E ≤ 3 * (b - 1) := by
  omega

/-- A set of reals that are `ℕ`-combinations of `E` reals spans a `ℚ`-space of dimension `≤ E`. -/
theorem finrank_span_le_of_nat_combinations {E : ℕ} (ℓ : Fin E → ℝ) (S : Set ℝ)
    (hS : ∀ s ∈ S, ∃ n : Fin E → ℕ, s = ∑ i, (n i : ℝ) * ℓ i) :
    finrank ℚ (Submodule.span ℚ S) ≤ E := by
  have hle : Submodule.span ℚ S ≤ Submodule.span ℚ (Set.range ℓ) := by
    rw [Submodule.span_le]
    intro s hs
    obtain ⟨n, rfl⟩ := hS s hs
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← nsmul_eq_mul]
    exact nsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _
  have : FiniteDimensional ℚ (Submodule.span ℚ (Set.range ℓ)) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range ℓ)
  calc finrank ℚ (Submodule.span ℚ S)
      ≤ finrank ℚ (Submodule.span ℚ (Set.range ℓ)) :=
        LinearMap.finrank_le_finrank_of_injective (f := Submodule.inclusion hle)
          (Submodule.inclusion_injective hle)
    _ ≤ Fintype.card (Fin E) := finrank_range_le_card ℓ
    _ = E := Fintype.card_fin E

/-- **Lemma L** (H-23 §3). If the lengths `S` (closed-geodesic lengths of a metric graph) are
`ℕ`-combinations of the `E` edge lengths of a connected graph with all degrees `≥ 3` (degree-2
vertices suppressed: lengths along a suppressed chain add) and first Betti number `b`, then the
length group has `ℚ`-rank `≤ 3 (b - 1)`. -/
theorem rank_le_of_cellular {V E b : ℕ} (hdeg : 3 * V ≤ 2 * E) (heuler : E + 1 = V + b)
    (ℓ : Fin E → ℝ) (S : Set ℝ) (hS : ∀ s ∈ S, ∃ n : Fin E → ℕ, s = ∑ i, (n i : ℝ) * ℓ i) :
    finrank ℚ (Submodule.span ℚ S) ≤ 3 * (b - 1) :=
  (finrank_span_le_of_nat_combinations ℓ S hS).trans (edges_le_of_degree_ge_three hdeg heuler)

end BsdB.ModelLemmas
