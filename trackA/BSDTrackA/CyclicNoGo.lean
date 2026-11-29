import BSDTrackA.ConditionalGlobal
open Module
namespace BSDTrackA
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A cyclic endomorphism (single Jordan block type) has eigenspaces of dimension ≤ 1. -/
theorem finrank_ker_le_one_of_cyclic (φ : Module.End K V) (μ : K) (v : V)
    (hv : Submodule.span K (Set.range fun i : ℕ => (φ ^ i) v) = ⊤) :
    finrank K (LinearMap.ker (φ - μ • (1 : Module.End K V))) ≤ 1 := by
  set ψ := φ - μ • (1 : Module.End K V) with hψ
  have hcomm : φ * ψ = ψ * φ := by
    simp [hψ, mul_sub, sub_mul]
  have hφ : ∀ x, φ x = ψ x + μ • x := by intro x; simp [hψ]
  have key : ∀ i : ℕ, (φ ^ i) v ∈ K ∙ v ⊔ LinearMap.range ψ := by
    intro i
    induction i with
    | zero => exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self v)
    | succ n ih =>
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 ih
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
      obtain ⟨w, rfl⟩ := hz
      have : (φ ^ (n + 1)) v = a • ψ v + a • μ • v + ψ (φ w) := by
        rw [pow_succ', mul_apply_eq_comp, ← hyz, map_add, map_smul, hφ v]
        have : φ (ψ w) = ψ (φ w) := by
          simpa using congrArg (fun f : Module.End K V => f w) hcomm
        rw [this, smul_add]
      rw [this]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact Submodule.mem_sup_right ⟨a • v, by simp⟩
      · exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
          (Submodule.mem_span_singleton_self v)))
      · exact Submodule.mem_sup_right ⟨φ w, rfl⟩
  have htop : K ∙ v ⊔ LinearMap.range ψ = ⊤ := by
    rw [eq_top_iff, ← hv, Submodule.span_le]
    rintro _ ⟨i, rfl⟩; exact key i
  have h1 := LinearMap.finrank_range_add_finrank_ker ψ
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ v) (LinearMap.range ψ)
  rw [htop, finrank_top] at h2
  have h3 : finrank K (K ∙ v) ≤ 1 :=
    (finrank_span_le_card ({v} : Set V)).trans (by simp)
  omega

/-- **No-go for cyclic (single-Jordan-block) realizations.** If the global realization
`(V, φ)` of `bsdRank_of_global_realization` is cyclic — as for spectral realizations of
Connes–Meyer type, where the local part at `s = 1` is `K[[s-1]]/(s-1)^r` — then hypothesis
(b) `finrank (φ.eigenspace μ) = mwRank W` forces `mwRank W ≤ 1`. Hence such a realization
can never serve for rank `≥ 2` (methods log A98). -/
theorem mwRank_le_one_of_cyclic_realization (W : WeierstrassCurve ℚ)
    (φ : Module.End K V) (μ : K) (v : V)
    (hv : Submodule.span K (Set.range fun i : ℕ => (φ ^ i) v) = ⊤)
    (hker : finrank K (φ.eigenspace μ) = mwRank W) :
    mwRank W ≤ 1 := by
  rw [← hker, Module.End.eigenspace_def]
  exact finrank_ker_le_one_of_cyclic φ μ v hv

end BSDTrackA
