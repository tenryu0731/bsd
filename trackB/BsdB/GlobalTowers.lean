import Mathlib

/-!
# Model cores of principles 8 and 28 (H-22)

Campaign H-22 (`bsd-research/log/H.md` H220–H223) rewrites the principles of
`bsd-research/walls-map.md` that close the "global object" entrances as "premise P ⇒
conclusion C" and tests them on models. This file proves the two conclusions that hold as
theorems once the premise is stated precisely.

1. Principle 8 ("there is no global tower moving all primes at once over `ℚ`"), discrete
   version. A *discrete* global tower is a continuous homomorphism from the idele class group
   to `ℤ`. For `ℚ`, `C_ℚ ≅ ℝ_{>0} × Ẑ^×` is (connected) × (compact), and
   `addHom_int_eq_zero_of_connected_times_compact` shows every such homomorphism is zero.
   For a global function field, `C_K ≅ ℤ × C_K^1` and the degree is a non-zero one
   (`exists_discrete_tower_of_int_factor`). Only the topological core is formalised; the
   structure of `C_ℚ` is classical and not formalised here.
   H220 records that the literal statement of principle 8 is false for an `ℓ`-adic tower (the
   cyclotomic `ℤ_ℓ`-extension, i.e. Iwasawa theory, which reads `ord_p` and hence lands on W2)
   and for a continuous `ℝ`-flow (Deninger, arXiv:1807.06400), whose missing piece is the
   cohomology carrying the determinant (O2). The discrete version is the part that is a theorem.

2. Principle 28 (2) ("at a non-archimedean `∞` the Euler product converges ultrametrically and
   its value is a 1-unit"). `norm_sub_one_le_of_tendsto_prod`: in an ultrametric normed field,
   a limit of partial products `∏ (1 + ε n)` with `‖ε n‖ ≤ ρ < 1` satisfies `‖x - 1‖ ≤ ρ`, so
   `x ≠ 0` (`ne_zero_of_tendsto_prod`). The premise that the point lies in the region where the
   Euler product converges is essential: `archimedean_prod_tendsto_zero` shows the same bound on
   the factors does not prevent the limit `0` in `ℝ`, and the `p`-adic `L`-function of an
   elliptic curve (non-archimedean, but not given by a convergent Euler product) does vanish at
   the centre. This corrects the reading (5) of principle 28 (H220).

No arithmetic input, no extra axioms.
-/

namespace BsdB.GlobalTowers

open Filter Topology

/-! ## 1. Principle 8: no discrete global tower over `ℚ` -/

section Tower

/-- A continuous `ℤ`-valued function on a compact additive monoid that is homogeneous for the
`ℕ`-action vanishes identically: its range is a compact, hence finite, subset of the discrete
space `ℤ`, while `j ↦ g (j • k) = j * g k` would be injective if `g k ≠ 0`. -/
theorem eq_zero_of_compact_of_nsmul {K : Type*} [AddMonoid K] [TopologicalSpace K]
    [CompactSpace K] (g : K → ℤ) (hg : Continuous g)
    (hsmul : ∀ (n : ℕ) (k : K), g (n • k) = (n : ℤ) * g k) (k : K) : g k = 0 := by
  by_contra hne
  have hfin : (Set.range g).Finite := (isCompact_range hg).finite_of_discrete
  have hinj : Function.Injective (fun j : ℕ => g (j • k)) := by
    intro i j hij
    have h' : (i : ℤ) * g k = (j : ℤ) * g k := by
      simpa only [hsmul] using hij
    exact_mod_cast mul_right_cancel₀ hne h'
  exact Set.infinite_of_injective_forall_mem hinj (fun j => Set.mem_range_self _) hfin

/-- Every continuous homomorphism from a compact additive group to the discrete group `ℤ` is
zero (`ℤ` has no non-trivial finite subgroup). -/
theorem addHom_int_eq_zero_of_compact {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [CompactSpace K] (f : K →+ ℤ) (hf : Continuous f) : f = 0 := by
  refine AddMonoidHom.ext fun k => ?_
  rw [AddMonoidHom.zero_apply]
  exact eq_zero_of_compact_of_nsmul f hf (fun n k => by rw [map_nsmul, nsmul_eq_mul]) k

/-- A continuous `ℤ`-valued function on a preconnected space vanishing at one point vanishes
everywhere. -/
theorem eq_zero_of_preconnected {A : Type*} [Zero A] [TopologicalSpace A] [PreconnectedSpace A]
    (g : A → ℤ) (hg : Continuous g) (h0 : g 0 = 0) (a : A) : g a = 0 := by
  rw [← h0]
  exact isPreconnected_univ.constant hg.continuousOn (Set.mem_univ a) (Set.mem_univ 0)

/-- **No discrete global tower for `ℚ`** (topological core of principle 8). If a topological
group is a product of a preconnected group `A` (for `C_ℚ`: `ℝ_{>0}`) and a compact group `K`
(for `C_ℚ`: `Ẑ^×`), then every continuous homomorphism to the discrete group `ℤ` is zero. -/
theorem addHom_int_eq_zero_of_connected_times_compact {A K : Type*}
    [AddCommGroup A] [TopologicalSpace A] [PreconnectedSpace A]
    [AddCommGroup K] [TopologicalSpace K] [CompactSpace K]
    (f : A × K →+ ℤ) (hf : Continuous f) : f = 0 := by
  have h1 : ∀ a : A, f (a, 0) = 0 :=
    eq_zero_of_preconnected (fun a => f (a, 0)) (hf.comp (Continuous.prodMk_left 0))
      (by show f 0 = 0; exact map_zero f)
  have h2 : ∀ k : K, f (0, k) = 0 :=
    eq_zero_of_compact_of_nsmul (fun k => f (0, k)) (hf.comp (Continuous.prodMk_right 0))
      (fun n k => by
        show f (0, n • k) = (n : ℤ) * f (0, k)
        rw [← nsmul_eq_mul, ← map_nsmul, Prod.smul_mk, smul_zero])
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨a, k⟩ := x
  rw [AddMonoidHom.zero_apply]
  have hx : ((a, k) : A × K) = (a, 0) + (0, k) := by simp
  rw [hx, map_add, h1 a, h2 k, add_zero]

/-- The function-field contrast: when the idele class group has a discrete factor `ℤ` (the
degree, `C_K ≅ ℤ × C_K^1` for a global function field), the projection is a continuous
non-zero homomorphism to `ℤ`, i.e. a discrete global tower (the constant field extensions). -/
theorem exists_discrete_tower_of_int_factor (K : Type*) [AddCommGroup K] [TopologicalSpace K] :
    ∃ f : ℤ × K →+ ℤ, Continuous f ∧ f ≠ 0 := by
  refine ⟨AddMonoidHom.fst ℤ K, continuous_fst, fun h => ?_⟩
  have h1 := DFunLike.congr_fun h ((1 : ℤ), (0 : K))
  simp at h1

end Tower

/-! ## 2. Principle 28 (2): ultrametric Euler products are 1-units -/

section Ultra

variable {F : Type*} [NormedField F] [IsUltrametricDist F]

/-- Partial products of factors `1 + ε n` with `‖ε n‖ ≤ ρ < 1` stay in the closed ball of
radius `ρ` around `1` in an ultrametric normed field. -/
theorem norm_prod_sub_one_le (ε : ℕ → F) {ρ : ℝ} (hρ1 : ρ < 1) (hε : ∀ n, ‖ε n‖ ≤ ρ)
    (N : ℕ) : ‖(∏ n ∈ Finset.range N, (1 + ε n)) - 1‖ ≤ ρ := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hε 0)
  induction N with
  | zero => simp [hρ0]
  | succ N ih =>
    rw [Finset.prod_range_succ]
    set P := ∏ n ∈ Finset.range N, (1 + ε n)
    have hP : ‖P‖ ≤ 1 := by
      calc ‖P‖ = ‖(P - 1) + 1‖ := by rw [sub_add_cancel]
        _ ≤ max ‖P - 1‖ ‖(1 : F)‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ 1 := by rw [norm_one]; exact max_le (ih.trans hρ1.le) le_rfl
    have heq : P * (1 + ε N) - 1 = (P - 1) + P * ε N := by ring
    rw [heq]
    calc ‖(P - 1) + P * ε N‖ ≤ max ‖P - 1‖ ‖P * ε N‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ ρ := by
        refine max_le ih ?_
        rw [norm_mul]
        calc ‖P‖ * ‖ε N‖ ≤ 1 * ‖ε N‖ := mul_le_mul_of_nonneg_right hP (norm_nonneg _)
          _ ≤ ρ := by rw [one_mul]; exact hε N

/-- **Principle 28 (2)**: the value of an ultrametrically convergent Euler product with factors
uniformly in `1 + B(0, ρ)`, `ρ < 1`, lies in the same ball around `1`. -/
theorem norm_sub_one_le_of_tendsto_prod (ε : ℕ → F) {ρ : ℝ} (hρ1 : ρ < 1)
    (hε : ∀ n, ‖ε n‖ ≤ ρ) {x : F}
    (hx : Tendsto (fun N => ∏ n ∈ Finset.range N, (1 + ε n)) atTop (𝓝 x)) :
    ‖x - 1‖ ≤ ρ := by
  have hclosed : IsClosed {y : F | ‖y - 1‖ ≤ ρ} :=
    isClosed_le (by fun_prop) continuous_const
  exact hclosed.mem_of_tendsto hx
    (Eventually.of_forall fun N => norm_prod_sub_one_le ε hρ1 hε N)

/-- In particular such a value is never `0`: there is no place for a central zero in the
region of ultrametric convergence. -/
theorem ne_zero_of_tendsto_prod (ε : ℕ → F) {ρ : ℝ} (hρ1 : ρ < 1)
    (hε : ∀ n, ‖ε n‖ ≤ ρ) {x : F}
    (hx : Tendsto (fun N => ∏ n ∈ Finset.range N, (1 + ε n)) atTop (𝓝 x)) : x ≠ 0 := by
  intro h0
  have h := norm_sub_one_le_of_tendsto_prod ε hρ1 hε hx
  rw [h0, zero_sub, norm_neg, norm_one] at h
  linarith

end Ultra

/-- The ultrametric premise is needed: in `ℝ` the factors `1 + (-1/2)` satisfy the same bound
`|ε| ≤ 1/2 < 1`, but the products tend to `0`. -/
theorem archimedean_prod_tendsto_zero :
    Tendsto (fun N : ℕ => ∏ _n ∈ Finset.range N, (1 + (-1 / 2 : ℝ))) atTop (𝓝 0) := by
  have h : (fun N : ℕ => ∏ _n ∈ Finset.range N, (1 + (-1 / 2 : ℝ))) =
      fun N => (1 / 2 : ℝ) ^ N := by
    funext N
    rw [Finset.prod_const, Finset.card_range]
    norm_num
  rw [h]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

end BsdB.GlobalTowers
