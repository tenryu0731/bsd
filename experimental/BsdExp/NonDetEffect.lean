import BsdExp.Witnesses
import BsdB.PositionSaturation

/-!
# X-43: what a non-determinantal `L`-side object would buy for the rank part of BSD

I-38 (`bsd-research/review/I-38-symmetry-groups.md`, project files) narrowed the gate `(P)(a)` of
principle 16 to "an `L`-side object depending on the lattice `Λ = W(ℚ)/tors` inside
`V_p Sel_{p^∞}` through more than `∧^top Λ`" (non-determinantal); none is known. X-43
(`bsd-research/review/X-43-nondet-effect.md`) measures what such an object would give if it
existed. In its minimal form it is a hypothesis `F (kummer) = Ψ (L-data)` on the *position* of the
Kummer map `ℚ_p ⊗ W(ℚ) ↪ Sel`, with `F` not `SL^±(Sel)`-invariant (the finest case is `F = id`,
non-determinantal by `BsdB.PositionSaturation.neg_comp_ne`). Here such a hypothesis is an arbitrary
predicate `Ax` on Kummer maps; nothing about `F`, `Ψ` or the `L`-side is assumed.

Main results:

* `iwasawaInputs_comp`: the known inputs `PadicRoute.IwasawaInputs` are invariant under moving the
  Kummer map by any automorphism `g` of `Sel` (pull back the control isomorphism, `ι` and the
  Bockstein form by `g⁻¹`).
* `bsdRank_iff_remainder_any_position` (`[AS-12]`, `[AS-15]`): given `W2-ord`, `BSDRank W` is
  equivalent to `Sch^Sel ∧ O1_p` evaluated at **any** injective Kummer map, not only the given one.
  The remainder of L-21 (`RemainingForm.bsdRank_iff_selmerNoJordan_and_sha`) is blind to the
  position.
* `remainder_effect_iff_saturation`: a position hypothesis `Ax` yields the remainder
  `Sch^Sel ∧ O1_p` at every position satisfying it iff the bare statement
  `∃ k', Injective k' ∧ Ax k'` (which does not mention the Kummer map) does. So the only part of a
  position hypothesis that acts on the rank wall is a dimension condition `Ψ (L) ∈ F (Inj)`;
  its non-determinantal content (the orbit finer than `SL^±`) is invisible.
* `finestPosition_remaining_world`: in the world of excess `k ≥ 1` of `Witnesses.remaining_world`
  (abstract data, conditional on `ord_∞ = rank + k`), *every* injective Kummer map (every position
  an `L`-side object could single out, the finest hypothesis included) satisfies the inputs,
  `[AS-12]`, `[AS-13]`, `[AS-28]` and `W2-ord`, while `O1_p` and `BSDRank W` fail. A relative
  non-implication in the sense of F-40 M6, like the other witnesses.

For the regulator side (`R_r`), `BsdB.PositionSaturation.det_effect_iff_saturation` shows that a
hypothesis on the lattice acts on statements about the Gram determinant only through its
`SL^±`-saturation, i.e. its determinantal shadow.
-/

open Module TensorProduct

namespace BsdExp.NonDetEffect

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℚ}
  {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
  {Sel : Type} [AddCommGroup Sel] [Module ℚ_[p] Sel] [FiniteDimensional ℚ_[p] Sel]
  {T : Module.End ℚ_[p] V} {charSeries Lp : PowerSeries ℤ_[p]}
  {height : LinearMap.BilinForm ℚ_[p] (ℚ_[p] ⊗[ℤ] W.toAffine.Point)}

/-- **The known inputs do not see the position**: moving the Kummer map by an automorphism `g` of
`Sel` preserves `IwasawaInputs` (control isomorphism, `ι` and Bockstein form pulled back by
`g⁻¹`). -/
theorem iwasawaInputs_comp {kummer : ℚ_[p] ⊗[ℤ] W.toAffine.Point →ₗ[ℚ_[p]] Sel}
    (hI : PadicRoute.IwasawaInputs W p T charSeries kummer height) (g : Sel ≃ₗ[ℚ_[p]] Sel) :
    PadicRoute.IwasawaInputs W p T charSeries ((g : Sel →ₗ[ℚ_[p]] Sel) ∘ₗ kummer) height := by
  obtain ⟨ctrl, ι, hSel, h1, h2⟩ := hI.bockstein
  refine ⟨hI.p_ne_two, hI.char_ne_zero, hI.charpoly_eq, g.injective.comp hI.kummer_injective,
    ⟨ctrl.trans g.symm.dualMap, g.symm.trans ι,
      hSel.compl₁₂ (g.symm : Sel →ₗ[ℚ_[p]] Sel) (g.symm : Sel →ₗ[ℚ_[p]] Sel), ?_, ?_⟩,
    hI.height_symm⟩
  · intro x y
    simp only [LinearEquiv.trans_apply, LinearEquiv.dualMap_apply, LinearMap.compl₁₂_apply,
      LinearEquiv.coe_toLinearMap]
    exact h1 _ _
  · intro a b
    simp only [LinearMap.compl₁₂_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply]
    exact h2 a b

/-- `O1_p` does not see the position. -/
theorem shaPrimaryFinite_comp_iff (kummer : ℚ_[p] ⊗[ℤ] W.toAffine.Point →ₗ[ℚ_[p]] Sel)
    (g : Sel ≃ₗ[ℚ_[p]] Sel) :
    Conj.ShaPrimaryFinite W ((g : Sel →ₗ[ℚ_[p]] Sel) ∘ₗ kummer) ↔
      Conj.ShaPrimaryFinite W kummer := by
  unfold Conj.ShaPrimaryFinite
  rw [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
  exact EquivLike.comp_surjective _ _

/-- **X-43 (i), position-blindness of the remainder**: given `W2-ord` `[AS-15]` and `[AS-12]`
(with the known inputs at one Kummer map `kummer`), `BSDRank W` is equivalent to
`Sch^Sel ∧ O1_p` evaluated at an arbitrary injective Kummer map `k'`. -/
theorem bsdRank_iff_remainder_any_position
    {kummer : ℚ_[p] ⊗[ℤ] W.toAffine.Point →ₗ[ℚ_[p]] Sel}
    (hI : PadicRoute.IwasawaInputs W p T charSeries kummer height)
    (hIMC : Conj.IMC charSeries Lp) (hW2 : Conj.W2Ord W Lp)
    {k' : ℚ_[p] ⊗[ℤ] W.toAffine.Point →ₗ[ℚ_[p]] Sel} (hk' : Function.Injective k') :
    BSDTrackA.BSDRank W ↔ Conj.SelmerNoJordan T ∧ Conj.ShaPrimaryFinite W k' := by
  obtain ⟨g, rfl⟩ :=
    BsdB.PositionSaturation.exists_linearEquiv_comp_eq hI.kummer_injective hk'
  let S : RemainingForm.SelmerSide W p :=
    { Sel := Sel, kummer := (g : Sel →ₗ[ℚ_[p]] Sel) ∘ₗ kummer, kummer_injective := hk' }
  exact RemainingForm.bsdRank_iff_selmerNoJordan_and_sha S (iwasawaInputs_comp hI g) hIMC hW2

/-- **X-43 (i), the effect of a position hypothesis is that of its saturation**: for an arbitrary
predicate `Ax` on Kummer maps (e.g. `F k = Ψ (L-data)` for a non-determinantal `F`), `Ax` yields
the remainder `Sch^Sel ∧ O1_p` at every position satisfying the inputs and `Ax` iff the statement
`∃ k', Injective k' ∧ Ax k'`, which does not mention the Kummer map, does. -/
theorem remainder_effect_iff_saturation
    (Ax : (ℚ_[p] ⊗[ℤ] W.toAffine.Point →ₗ[ℚ_[p]] Sel) → Prop) :
    (∀ k, PadicRoute.IwasawaInputs W p T charSeries k height → Ax k →
        Conj.SelmerNoJordan T ∧ Conj.ShaPrimaryFinite W k) ↔
      ∀ k : ℚ_[p] ⊗[ℤ] W.toAffine.Point →ₗ[ℚ_[p]] Sel,
        PadicRoute.IwasawaInputs W p T charSeries k height →
        (∃ k' : ℚ_[p] ⊗[ℤ] W.toAffine.Point →ₗ[ℚ_[p]] Sel, Function.Injective k' ∧ Ax k') →
          Conj.SelmerNoJordan T ∧ Conj.ShaPrimaryFinite W k := by
  constructor
  · rintro h k hI ⟨k', hk', hA⟩
    obtain ⟨g, rfl⟩ :=
      BsdB.PositionSaturation.exists_linearEquiv_comp_eq hI.kummer_injective hk'
    obtain ⟨hJ, hS⟩ := h _ (iwasawaInputs_comp hI g) hA
    exact ⟨hJ, (shaPrimaryFinite_comp_iff k g).1 hS⟩
  · intro h k hI hA
    exact h k hI ⟨k, hI.kummer_injective, hA⟩

/-- **X-43, the finest position hypothesis does not give `O1_p`**: in the world of excess `k ≥ 1`
(`Witnesses.remaining_world`; abstract data, conditional on a continuation of order `rank + k`),
every injective Kummer map `κ` into the world's Selmer space satisfies the known inputs, and
`[AS-12]`, `[AS-13]`, `[AS-28]`, `W2-ord` hold, while `O1_p` at `κ` and `BSDRank W` fail. So no
hypothesis singling out a position (of any fineness, `G_L = 1` included) removes `O1_p`. -/
theorem finestPosition_remaining_world [W.IsElliptic] (hp : p ≠ 2) {k : ℕ} (hk : 1 ≤ k)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    (hm : analyticOrderAt f 1 = ((BSDTrackA.mwRank W + k : ℕ) : ℕ∞))
    (κ : ℚ_[p] ⊗[ℤ] W.toAffine.Point →ₗ[ℚ_[p]] Witnesses.SelW p W k)
    (hκ : Function.Injective κ) :
    PadicRoute.IwasawaInputs W p (0 : Module.End ℚ_[p] (Witnesses.SelW p W k))
        (Witnesses.charW p W k) κ (Witnesses.heightW p W k) ∧
      Conj.IMC (Witnesses.charW p W k) (Witnesses.charW p W k) ∧
      Conj.Schneider W (Witnesses.heightW p W k) ∧
      Conj.SelmerNoJordan (0 : Module.End ℚ_[p] (Witnesses.SelW p W k)) ∧
      Conj.W2Ord W (Witnesses.charW p W k) ∧
      ¬ Conj.ShaPrimaryFinite W κ ∧ ¬ BSDTrackA.BSDRank W := by
  obtain ⟨hI, hIMC, hSch, hJ, -, hW2, -, -, hSha, hB⟩ :=
    Witnesses.remaining_world p W hp hk hf hL hm
  obtain ⟨g, rfl⟩ :=
    BsdB.PositionSaturation.exists_linearEquiv_comp_eq hI.kummer_injective hκ
  exact ⟨iwasawaInputs_comp hI g, hIMC, hSch, hJ, hW2,
    fun h => hSha ((shaPrimaryFinite_comp_iff _ g).1 h), hB⟩

end BsdExp.NonDetEffect
