import Mathlib

/-!
# Models for principles 19 (7), 32 and 36 (A-27, unconditional)

Campaign A-27 (`bsd-research/review/S-22-tickets.md` §1) rewrites principles 19 (7) ("the ∞
column"), 32 ("cut-off") and 36 ("Galois conjugates") of `bsd-research/walls-map.md` as
"premise P ⇒ conclusion C" and looks for models satisfying P and violating C. None was found in
number fields; this file proves C inside the finite models, and records the premise used.

Principle 19 (7). The decomposition group `D_v ⊂ G_F` of an infinite place `v` of a number field
has order `≤ 2`. For `C₂ = ⟨σ⟩` a `1`-cocycle with values in `M` is determined by `v = f σ`,
subject to `v + σ v = 0`, and a coboundary is `σ w - w`.
1. `two_smul_cocycle_isCoboundary`: twice a cocycle is a coboundary, so `H¹(C₂, M)` is killed by
   `2` for every coefficient module `M`. This covers `p = 2` (`H¹(ℝ, E[2^k])` and `H¹(ℝ, T_2 E)`
   are killed by `2`, hence bounded in `k`): the place `∞` contributes at most a bounded
   `2`-torsion datum, never an order.
2. `cocycle_isCoboundary_of_two_bijective`: if multiplication by `2` is bijective on `M`
   (`ℤ/p^k`, `ℤ_p`, `ℚ_p` with `p` odd, any `ℚ`-space such as `V_2 E`) then `H¹(C₂, M) = 0`.
   The premise actually used is `|D_∞| ≤ 2` (number field), not `p` odd; the same bound explains
   why a Hecke character ramified only at infinite places (it exists over fields whose narrow
   class group is larger than the class group, e.g. `ℚ(√3)`) gives only a quadratic local datum.

Principle 32. Tower model: the order at step `T` (a finite set of components `χ`, e.g. the
characters of a layer of a cyclotomic, anticyclotomic or Kummer tower) is `Σ_{χ ∈ T} ord χ`.
3. `tower_excess_le`: if `ord χ` equals the forced order `forced χ` (root number, `Γ`-factors,
   orbit signs) outside a finite exceptional set `S` (a non-vanishing theorem for almost all
   components, of Rohrlich / Cornut–Vatsal type), then the excess over the forced part is bounded
   by `Σ_{χ ∈ S} ord χ`, independently of the step. Unbounded growth along a chain can only come
   from `forced`.

Principle 36. Function-field model of GIAO (Galois invariance of the analytic order).
4. `rootMultiplicity_map_of_fixed`: if `L ∈ K[X]` (the `L`-function of a function-field newform
   is a polynomial in `q^{-s}` with coefficients in the Hecke field) and `σ : K →+* K` is injective
   and fixes the centre `a` (`a = q^{-1} ∈ ℚ`), then `L^σ` and `L` vanish to the same order at
   `a`, at every depth. The premise used is that all of `L` carries a `ℚ`-structure (principle
   19 (3)); over number fields only the critical values do.

No arithmetic input, no extra axioms.
-/

namespace BsdB.PrincipleModelsArith

open Polynomial

section Involution

variable {M : Type*} [AddCommGroup M]

/-- `H¹(C₂, M)` is killed by `2`: if `v + σ v = 0` (the cocycle condition for `C₂ = ⟨σ⟩`) then
`2 • v = σ w - w` with `w = -v`. -/
theorem two_smul_cocycle_isCoboundary (σ : M →+ M) (v : M) (hv : v + σ v = 0) :
    ∃ w : M, σ w - w = 2 • v := by
  refine ⟨-v, ?_⟩
  have h : σ v = -v := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact hv
  rw [map_neg, h]
  abel

/-- If multiplication by `2` is bijective on `M` then `H¹(C₂, M) = 0`: every cocycle is a
coboundary. -/
theorem cocycle_isCoboundary_of_two_bijective (σ : M →+ M)
    (h2 : Function.Bijective (fun m : M => 2 • m)) (v : M) (hv : v + σ v = 0) :
    ∃ w : M, σ w - w = v := by
  obtain ⟨u, hu⟩ := h2.2 v
  have hu' : 2 • u = v := hu
  have hσv : σ v = -v := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact hv
  have hσu : σ u = -u := by
    apply h2.1
    show 2 • σ u = 2 • (-u)
    rw [← map_nsmul σ, hu', hσv, ← hu']
    abel
  refine ⟨-u, ?_⟩
  rw [map_neg, hσu, ← hu']
  abel

end Involution

section Tower

/-- Tower model of principle 32: outside a finite exceptional set `S` the order of a component
equals its forced order, so the excess of the total order over the forced total is bounded by
`Σ_{χ ∈ S} ord χ` at every step `T`. -/
theorem tower_excess_le {ι : Type*} [DecidableEq ι] (ord forced : ι → ℕ) (S : Finset ι)
    (hS : ∀ χ, χ ∉ S → ord χ = forced χ) (T : Finset ι) :
    ∑ χ ∈ T, ord χ ≤ ∑ χ ∈ T, forced χ + ∑ χ ∈ S, ord χ := by
  calc ∑ χ ∈ T, ord χ
      = ∑ χ ∈ T.filter (fun χ => χ ∈ S), ord χ
          + ∑ χ ∈ T.filter (fun χ => χ ∉ S), ord χ :=
        (Finset.sum_filter_add_sum_filter_not T (fun χ => χ ∈ S) ord).symm
    _ = ∑ χ ∈ T.filter (fun χ => χ ∈ S), ord χ
          + ∑ χ ∈ T.filter (fun χ => χ ∉ S), forced χ := by
        congr 1
        exact Finset.sum_congr rfl (fun x hx => hS x (Finset.mem_filter.1 hx).2)
    _ ≤ ∑ χ ∈ S, ord χ + ∑ χ ∈ T, forced χ :=
        add_le_add
          (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => (Finset.mem_filter.1 hx).2)
            (fun _ _ _ => Nat.zero_le _))
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Nat.zero_le _))
    _ = ∑ χ ∈ T, forced χ + ∑ χ ∈ S, ord χ := add_comm _ _

end Tower

section FunctionFieldGIAO

/-- Function-field GIAO: an injective ring endomorphism fixing the centre `a` preserves the order
of vanishing of a polynomial `L` at `a`, at every depth. -/
theorem rootMultiplicity_map_of_fixed {K : Type*} [CommRing K] (σ : K →+* K)
    (hσ : Function.Injective σ) (L : K[X]) (a : K) (ha : σ a = a) :
    rootMultiplicity a (L.map σ) = rootMultiplicity a L := by
  rw [eq_rootMultiplicity_map (p := L) hσ a, ha]

/-- In particular the vanishing `L^{(k)}(a) = 0` for `k < n` is `σ`-invariant: `L` has a root of
multiplicity `≥ n` at `a` iff `L^σ` does. -/
theorem le_rootMultiplicity_map_iff_of_fixed {K : Type*} [CommRing K] (σ : K →+* K)
    (hσ : Function.Injective σ) (L : K[X]) (a : K) (ha : σ a = a) (n : ℕ) :
    n ≤ rootMultiplicity a (L.map σ) ↔ n ≤ rootMultiplicity a L := by
  rw [rootMultiplicity_map_of_fixed σ hσ L a ha]

end FunctionFieldGIAO

end BsdB.PrincipleModelsArith
