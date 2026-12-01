import Mathlib

/-!
# Linear-algebra models for principles 12 and 23 (X-10, unconditional)

Campaign X-10 (`bsd-research/review/S-21-tickets.md` §1) rewrites principles 12, 20 (L side),
23 and 34 of `bsd-research/walls-map.md` as "premise P ⇒ conclusion C" and looks for models
satisfying P and violating C. This file proves C inside the linear-algebra models, and records
which premise is used.

Principle 12 (number of places). Local logarithms `log_v : E(ℚ) ⊗ ℚ → Lie(E/ℚ_v)` land in a
one-dimensional space.
1. `alternating_compLinearMap_eq_zero`: an alternating `ι`-form that factors `K`-linearly
   through a space of dimension `< card ι` vanishes. `alternating_eq_zero_of_finrank_one`: one
   place (dimension `1`) gives nothing for `r ≥ 2`. The premise used is `K`-linearity in the
   local value (premise P12-2 of X151: continuity / `ℚ_v`-linearity). Without it the model fails:
   `ℝ / ℚ ω` is an infinite-dimensional `ℚ`-space and `E(ℚ) ⊗ ℚ → ℝ / ℚ ω` is injective.
2. `det_eq_zero_of_legs_not_injective`, `det_eq_zero_of_one_place`: if the rows ("legs") of a
   matrix depend only on a place and two legs share a place, the determinant is `0` (points of
   `E(ℚ)` take the same value at every real place after base change).
3. Non-commutative torus model (rotation algebra `C(T^k) ⋊ ℤ^r`, rotation numbers
   `θ_{v,j} = log_v P_j / ω_v`): its `K_0` trace image is spanned by the Pfaffians of `Θ`
   (Elliott, recalled from memory). `pf4_eq_zero_of_one_leg`: with one leg all `4 × 4`
   Pfaffians vanish. `pf4_two_legs`: with two legs the `4 × 4` Pfaffian is minus the `2 × 2`
   minor of the leg matrix. `pf4_two_legs_ne_zero`: it can be nonzero.

Principle 23 (determinant). An element `ω ∈ ∧^r V` (`dim V = r`) is preserved exactly by the
maps of determinant `1`.
4. `exists_det_one_fix_move`, `mem_of_fixed_by_det_one`: for any subspace `U` (the span of known
   points, even of dimension `r - 1`) and `v ∉ U`, a transvection of determinant `1` fixes `U`
   pointwise and moves `v`. So, without a pairing on `V`, no construction equivariant for the
   stabiliser of `(ω, P_1, …, P_k)` produces a vector outside the span of the `P_i`: the
   contraction lemma (H142) needs the pairing (C3).
5. `skew3_mulVec_axis`: a second form on the same coefficient space changes this. A `3 × 3`
   alternating matrix kills its axis vector, a line determined without any point (the
   weight-direction line `ℓ_wt` of A-21 is of this type, `p`-adic).

No arithmetic input, no extra axioms.
-/

namespace BsdB.PrincipleModels

open Module

section OnePlace

variable {K V W N : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup N] [Module K N]

/-- An alternating form that factors linearly through a space of dimension `< card ι`
vanishes. -/
theorem alternating_compLinearMap_eq_zero {ι : Type*} [Fintype ι] [FiniteDimensional K W]
    (g : W [⋀^ι]→ₗ[K] N) (f : V →ₗ[K] W) (h : finrank K W < Fintype.card ι) :
    g.compLinearMap f = 0 := by
  ext v
  simp only [AlternatingMap.compLinearMap_apply, zero_apply]
  exact g.map_linearDependent _ fun hli => absurd hli.fintype_card_le_finrank (not_le.mpr h)

/-- One place: a local logarithm to a line gives no alternating form of degree `≥ 2`. -/
theorem alternating_eq_zero_of_finrank_one {ι : Type*} [Fintype ι] [FiniteDimensional K W]
    (g : W [⋀^ι]→ₗ[K] N) (f : V →ₗ[K] W) (hW : finrank K W = 1)
    (hι : 2 ≤ Fintype.card ι) : g.compLinearMap f = 0 :=
  alternating_compLinearMap_eq_zero g f (by omega)

/-- Legs sharing a place give equal rows, hence determinant `0`. -/
theorem det_eq_zero_of_legs_not_injective {n S : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n K) (place : n → S) (row : S → n → K) (hM : ∀ i, M i = row (place i))
    (h : ¬ Function.Injective place) : M.det = 0 := by
  simp only [Function.Injective] at h
  push_neg at h
  obtain ⟨i, j, hij, hne⟩ := h
  exact Matrix.det_zero_of_row_eq hne (by rw [hM, hM, hij])

/-- All legs at a single place (the archimedean place of `ℚ`): determinant `0` for `r ≥ 2`. -/
theorem det_eq_zero_of_one_place {n S : Type*} [Fintype n] [DecidableEq n] [Subsingleton S]
    (M : Matrix n n K) (place : n → S) (row : S → n → K) (hM : ∀ i, M i = row (place i))
    (hn : 1 < Fintype.card n) : M.det = 0 := by
  obtain ⟨i, j, hne⟩ := Fintype.exists_pair_of_one_lt_card hn
  exact Matrix.det_zero_of_row_eq hne (by rw [hM, hM, Subsingleton.elim (place i) (place j)])

end OnePlace

section Torus

variable {R ι : Type*} [CommRing R]

/-- The Pfaffian of the principal `4 × 4` minor on `a, b, c, d` of an antisymmetric `θ`. -/
def pf4 (θ : ι → ι → R) (a b c d : ι) : R :=
  θ a b * θ c d - θ a c * θ b d + θ a d * θ b c

/-- One leg (`θ i j = 0` unless one index is the leg `o`): every `4 × 4` Pfaffian vanishes. -/
theorem pf4_eq_zero_of_one_leg (θ : ι → ι → R) (o : ι)
    (hθ : ∀ i j, i ≠ o → j ≠ o → θ i j = 0) {a b c d : ι}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    pf4 θ a b c d = 0 := by
  have key : ∀ x y z w : ι, x ≠ z → x ≠ w → y ≠ z → y ≠ w → θ x y * θ z w = 0 := by
    intro x y z w hxz hxw hyz hyw
    by_cases hx : x = o
    · rw [hx] at hxz hxw
      rw [hθ z w (Ne.symm hxz) (Ne.symm hxw), mul_zero]
    · by_cases hy : y = o
      · rw [hy] at hyz hyw
        rw [hθ z w (Ne.symm hyz) (Ne.symm hyw), mul_zero]
      · rw [hθ x y hx hy, zero_mul]
  unfold pf4
  rw [key a b c d hac had hbc hbd, key a c b d hab had hbc.symm hcd,
    key a d b c hab hac hbd.symm hcd.symm]
  ring

/-- Two legs `o₁, o₂` (`θ o₁ o₂ = 0`, the two coordinate circles commute): the Pfaffian on
`o₁, o₂, i, j` is minus the `2 × 2` minor of the leg matrix. -/
theorem pf4_two_legs (θ : ι → ι → R) {o₁ o₂ : ι} (h : θ o₁ o₂ = 0) (i j : ι) :
    pf4 θ o₁ o₂ i j = -(θ o₁ i * θ o₂ j - θ o₁ j * θ o₂ i) := by
  unfold pf4
  rw [h]
  ring

/-- With two legs the Pfaffian can be nonzero (leg matrix the identity). -/
theorem pf4_two_legs_ne_zero :
    pf4 (fun i j : Fin 4 => (!![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0] :
      Matrix (Fin 4) (Fin 4) ℤ) i j) 0 1 2 3 = -1 := by
  first | decide | simp [pf4] | norm_num [pf4]

end Torus

section Determinant

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Without a pairing, `r - 1` points do not determine an `r`-th: for a subspace `U` and
`v ∉ U` (`dim V ≥ 2`) there is a map of determinant `1` (so preserving every
`ω ∈ ∧^{top} V`) that fixes `U` pointwise and moves `v`. -/
theorem exists_det_one_fix_move (U : Submodule K V) {v : V} (hv : v ∉ U)
    (hdim : 2 ≤ finrank K V) :
    ∃ g : V →ₗ[K] V, LinearMap.det g = 1 ∧ (∀ u ∈ U, g u = u) ∧ g v ≠ v := by
  obtain ⟨φ, hφv, hφU⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
  have hφU' : ∀ u ∈ U, φ u = 0 := by
    intro u hu
    have : φ u ∈ U.map φ := Submodule.mem_map_of_mem hu
    rwa [hφU, Submodule.mem_bot] at this
  obtain ⟨w, hw, hw0⟩ : ∃ w ∈ LinearMap.ker φ, w ≠ 0 := by
    apply Submodule.exists_mem_ne_zero_of_ne_bot
    intro hk
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    rw [hk, finrank_bot] at h1
    have h2 : finrank K (LinearMap.range φ) ≤ 1 :=
      (Submodule.finrank_le _).trans (Module.finrank_self K).le
    omega
  rw [LinearMap.mem_ker] at hw
  refine ⟨LinearMap.transvection φ w, ?_, ?_, ?_⟩
  · rw [LinearMap.transvection.det, hw, add_zero]
  · intro u hu
    rw [LinearMap.transvection.apply, hφU' u hu, zero_smul, add_zero]
  · intro h
    rw [LinearMap.transvection.apply, add_eq_left, smul_eq_zero] at h
    rcases h with h | h
    · exact hφv h
    · exact hw0 h

/-- A vector fixed by every determinant-one map fixing `U` lies in `U`. -/
theorem mem_of_fixed_by_det_one (U : Submodule K V) {v : V} (hdim : 2 ≤ finrank K V)
    (hfix : ∀ g : V →ₗ[K] V, LinearMap.det g = 1 → (∀ u ∈ U, g u = u) → g v = v) :
    v ∈ U := by
  by_contra hv
  obtain ⟨g, hg1, hgU, hgv⟩ := exists_det_one_fix_move U hv hdim
  exact hgv (hfix g hg1 hgU)

end Determinant

/-- A second (alternating) form in rank `3` determines a line without points: the axis. -/
theorem skew3_mulVec_axis {R : Type*} [CommRing R] (a b c : R) :
    !![0, a, b; -a, 0, c; -b, -c, 0] *ᵥ ![c, -b, a] = 0 := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

end BsdB.PrincipleModels
