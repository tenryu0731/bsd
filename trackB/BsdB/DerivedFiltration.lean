/-
B154：導来高さのフィルトレーションと位数の公式（Bertolini–Darmon の Sel(k+1) = ker ⟨,⟩_k の線形代数版）

`N : V →ₗ[K] V` を「中心での変形パラメータ T の作用」とみる（岩澤加群の T 準素部分、
または Pencil の Jordan 構造）。導来フィルトレーションを
  S⁽ᵏ⁺¹⁾ := ker N ⊓ range (N^k)
で定める（k 段目まで持ち上がる核の元。Bertolini–Darmon の Sel(k+1)）。

主定理：Σ_{k<m} dim S⁽ᵏ⁺¹⁾ = dim ker (N^m)。
N が冪零なら右辺は dim V（= 位数・長さ）で、S⁽¹⁾ = ker N の次元がランクに当たる。
したがって「ランク = 位数」⇔ S⁽²⁾ = 0（1 段目の高さが非退化）。
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.LinearAlgebra.Eigenspace.Zero

namespace BsdB.DerivedFiltration

open Module LinearMap Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- 導来フィルトレーションの k+1 段目：`ker N ⊓ range (N^k)`。 -/
def derived (N : V →ₗ[K] V) (k : ℕ) : Submodule K V := ker N ⊓ range (N ^ k)

/-- 一段の公式：dim range N^(k+1) + dim S⁽ᵏ⁺¹⁾ = dim range N^k。 -/
theorem finrank_range_succ_add_derived (N : V →ₗ[K] V) (k : ℕ) :
    finrank K (range (N ^ (k + 1))) + finrank K (derived N k) =
      finrank K (range (N ^ k)) := by
  have hmap : map N (range (N ^ k)) = range (N ^ (k + 1)) := by
    rw [pow_succ', Module.End.mul_eq_comp, range_comp]
  have h := (N.submoduleMap (range (N ^ k))).finrank_range_add_finrank_ker
  rw [range_submoduleMap, finrank_top, ker_submoduleMap, hmap,
    (submoduleOfEquivInf (ker N) (range (N ^ k))).finrank_eq, inf_comm] at h
  exact h

omit [FiniteDimensional K V] in
theorem range_pow_zero (N : V →ₗ[K] V) : range (N ^ 0) = ⊤ := by
  rw [pow_zero, Module.End.one_eq_id, range_id]

/-- 主定理：Σ_{k<m} dim S⁽ᵏ⁺¹⁾ = dim ker (N^m)。 -/
theorem sum_finrank_derived (N : V →ₗ[K] V) (m : ℕ) :
    ∑ k ∈ Finset.range m, finrank K (derived N k) = finrank K (ker (N ^ m)) := by
  have key : ∀ m, ∑ k ∈ Finset.range m, finrank K (derived N k) + finrank K (range (N ^ m))
      = finrank K V := by
    intro m
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      rw [range_pow_zero N, finrank_top]
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih, ← finrank_range_succ_add_derived N m]
      ring
  have hrn := (N ^ m).finrank_range_add_finrank_ker
  have hk := key m
  omega

/-- 冪零なら：Σ_{k<m} dim S⁽ᵏ⁺¹⁾ = dim V（位数 = 導来フィルトレーションの次元の和）。 -/
theorem sum_finrank_derived_of_nilpotent (N : V →ₗ[K] V) (m : ℕ) (hN : N ^ m = 0) :
    ∑ k ∈ Finset.range m, finrank K (derived N k) = finrank K V := by
  rw [sum_finrank_derived, hN, ker_zero, finrank_top]

omit [FiniteDimensional K V] in
/-- 1 段目は核そのもの（ランク）。 -/
theorem derived_zero (N : V →ₗ[K] V) : derived N 0 = ker N := by
  rw [derived, range_pow_zero, inf_top_eq]

/-- ランク = 位数 ⇔ 2 段目が消える（1 段目の高さが非退化）。冪零の場合。 -/
theorem finrank_ker_eq_iff_derived_one_eq_bot (N : V →ₗ[K] V) (m : ℕ) (hN : N ^ m = 0) :
    finrank K (ker N) = finrank K V ↔ derived N 1 = ⊥ := by
  have h1 := finrank_range_succ_add_derived N 0
  have h2 := finrank_range_succ_add_derived N 1
  rw [derived_zero, range_pow_zero, finrank_top, zero_add, pow_one] at h1
  rw [pow_one] at h2
  constructor
  · intro h
    have hr : finrank K (range N) = 0 := by omega
    rw [← finrank_eq_zero]; omega
  · intro h
    rw [h, finrank_bot, add_zero] at h2
    -- range N^(n+1) = range N^n for all n ≥ 1 ⇒ range N = range N^m = 0
    have hstab : ∀ n, finrank K (range (N ^ (n + 1))) = finrank K (range N) := by
      intro n
      induction n with
      | zero => rw [pow_one]
      | succ n ih =>
        have hle : derived N (n + 1) ≤ derived N 1 := by
          apply inf_le_inf_left
          rw [pow_succ', pow_one, Module.End.mul_eq_comp]; exact range_comp_le_range _ _
        have h0 : derived N (n + 1) = ⊥ := le_bot_iff.mp (h ▸ hle)
        have h3 := finrank_range_succ_add_derived N (n + 1)
        rw [h0, finrank_bot, add_zero] at h3
        omega
    have hm : finrank K (range N) = 0 := by
      rcases m with _ | m
      · have htop : (⊤ : Submodule K V) = ⊥ := by
          ext v
          simp only [mem_top, mem_bot, true_iff]
          have := congrArg (fun f : V →ₗ[K] V => f v) hN
          simpa using this
        have hV : finrank K V = 0 := by rw [← finrank_top K V, htop, finrank_bot]
        omega
      · have := hstab m; rw [hN, range_zero, finrank_bot] at this; omega
    omega

end BsdB.DerivedFiltration

namespace BsdB.DerivedFiltration

open Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- B162：代数的重複度 = 導来フィルトレーションの次元の和。
`charpoly φ` の `μ` での重複度（解析側の「位数」に当たる）は、
`N = φ − μ` の導来フィルトレーション `ker N ⊓ range N^k` の次元の和に等しい。
`k = 0` の項は固有空間（幾何的重複度、「ランク」）である。 -/
theorem rootMultiplicity_eq_sum_derived (φ : Module.End K V) (μ : K) :
    (LinearMap.charpoly φ).rootMultiplicity μ =
      ∑ k ∈ Finset.range (finrank K V), finrank K (derived (φ - μ • 1) k) := by
  rw [sum_finrank_derived, ← LinearMap.finrank_maxGenEigenspace_eq,
    Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.End.genEigenspace_nat]

omit [FiniteDimensional K V] in
/-- 1 段目は固有空間。 -/
theorem derived_zero_eq_eigenspace (φ : Module.End K V) (μ : K) :
    derived (φ - μ • 1) 0 = Module.End.eigenspace φ μ := by
  rw [derived_zero, Module.End.eigenspace_def]

/-- 「ランク = 位数」⇔ 2 段目以降がすべて消える（中心の固有値で）。 -/
theorem finrank_eigenspace_eq_rootMultiplicity_iff (φ : Module.End K V) (μ : K) :
    finrank K (Module.End.eigenspace φ μ) = (LinearMap.charpoly φ).rootMultiplicity μ ↔
      ∀ k, 1 ≤ k → k < finrank K V → derived (φ - μ • 1) k = ⊥ := by
  rw [rootMultiplicity_eq_sum_derived, ← derived_zero_eq_eigenspace]
  rcases Nat.eq_zero_or_pos (finrank K V) with h0 | hpos
  · have : finrank K (derived (φ - μ • 1) 0) = 0 :=
      le_antisymm ((Submodule.finrank_le _).trans h0.le) (Nat.zero_le _)
    rw [h0, Finset.sum_range_zero, this]
    exact ⟨fun _ k _ hk => absurd hk (by omega), fun _ => rfl⟩
  · obtain ⟨n, hn⟩ : ∃ n, finrank K V = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    rw [hn, Finset.sum_range_succ']
    have key : ∀ a b : ℕ, (a = b + a ↔ b = 0) := fun a b => ⟨fun h => by omega, fun h => by omega⟩
    rw [key, Finset.sum_eq_zero_iff]
    constructor
    · intro h k hk1 hk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      exact Submodule.finrank_eq_zero.1 (h j (Finset.mem_range.2 (by omega)))
    · intro h j hj
      rw [h (j + 1) (by omega) (by simp at hj; omega), finrank_bot]

end BsdB.DerivedFiltration
