import BsdExp.ShaSkeletonGenuine

/-! F-71 audit check (not part of the library): in `finite_tateShafarevich_389` the prime layers
are free data. Taking the perfect layer at every prime discharges `[AS-65]`, `[AS-12]`, `[AS-67]`
trivially, and the theorem becomes the assembly lemma with "`Ш[p^∞] = 0` outside `S0`" carried by
the link hypotheses. So the type does not tie `[AS-65]`–`[AS-67]` to 389a1. -/

open AddCommGroup BsdExp BsdExp.ShaSkeleton

theorem f71_389_from_links_only (S0 : Finset ℕ)
    (hS0 : ∀ p ∈ S0, p.Prime →
      Conj.ShaPrimaryFin (WeierstrassCurve.Affine.tateShafarevich E389) p)
    (hz : ∀ p, p.Prime → p ∉ S0 →
      ∀ a ∈ primaryComponent (WeierstrassCurve.Affine.tateShafarevich E389) p, a = 0) :
    Finite (WeierstrassCurve.Affine.tateShafarevich E389) := by
  have hsub : ∀ p, p.Prime → p ∉ S0 →
      Subsingleton (primaryComponent (WeierstrassCurve.Affine.tateShafarevich E389) p) :=
    fun p hp hpS => ⟨fun a b => Subtype.ext ((hz p hp hpS a a.2).trans (hz p hp hpS b b.2).symm)⟩
  refine finite_tateShafarevich_389 S0 (fun _ => perfectLayer 2)
    (fun p hp hpS => ⟨fun _ => rfl, fun _ => by haveI := hsub p hp hpS; exact Finite.of_subsingleton⟩)
    (fun p hp hpS _ => ?_) hS0 (fun _ _ _ => le_of_lt (by decide))
    (fun _ _ _ => perfectLayer_imc 2) ∅ Set.finite_empty (fun _ _ _ _ => ⟨rfl, rfl⟩)
  haveI := hsub p hp hpS
  show _ = p ^ 0
  rw [pow_zero, Nat.card_eq_one_iff_unique]
  exact ⟨inferInstance, ⟨0⟩⟩

#print axioms f71_389_from_links_only
