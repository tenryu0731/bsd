import BSDTrackA.ConditionalRank
import EllipticCurves.MordellWeil
import EllipticCurves.SelmerGroupNumberField
import EllipticCurves.VariableChange

/-!
# Conditional rank-`r` BSD from a 2-Selmer bound, for every elliptic curve over `ℚ` (L-18)

`BSDTrackA.bsdRank_of_selmer2_bound` (file `ConditionalSelmer2`) needs all `2`-torsion of `W` to
be rational, because Track B's 2-Selmer group `BsdB.Selmer.selmer2` is built from the three
roots `e₁, e₂, e₃`. Here the Selmer group is the one of Michael Stoll's library
`MichaelStollBayreuth/EllipticCurves` (dependency, commit c96c377):

  `W'.selmerGroup₂ (𝓞 ℚ) (fun v : InfinitePlace ℚ ↦ v.Completion)`

for a model `W' = C • W` with `a₁ = a₃ = 0` (any admissible change of variables `C`; one exists by
`WeierstrassCurve.exists_variableChange_isCharNeTwoNF`). It is the subgroup of the square classes
`Aˣ/(Aˣ)²` of the étale algebra `A = ℚ[X]/(f)` (`y² = f(x)`) cut out by the norm condition and the
local conditions at **every** finite place and every infinite place, i.e. the classical 2-Selmer
group of `W/ℚ`, for an arbitrary cubic `f` (irreducible, or with one or three rational roots).

Result (`bsdRank_of_selmer2Stoll_bound`): if `W.LSeries` continues to an entire function with a
zero of order exactly `r` at `1`, `W(ℚ)` contains `r` independent points, and
`#Sel⁽²⁾(W/ℚ) ≤ 2 ^ r · #W(ℚ)[2]`, then `BSDRank W`.

Status of the hypotheses: the Selmer bound is a finite, checkable statement about a concretely
defined group (it holds exactly when `rank W(ℚ) ≤ r` and `Ш(W/ℚ)[2] = 0`, given the other
hypotheses); the analytic continuation is a known theorem (modularity) that is not formalised; the
order of vanishing is the analytic input. So this is a reduction in the sense of the project rules,
not a result beyond analytic rank `≤ 1` by itself. Compared with `bsdRank_of_selmer2_bound` it only
removes the condition that the `2`-torsion be rational.

The finiteness of the Selmer group (needed so that the cardinality bound is not vacuous) is Stoll's
`finite_selmerGroup₂`, fed with the class number theorem and Dirichlet's unit theorem for the field
factors of `A` (`NumberField.finite_classGroup_integralClosure`,
`NumberField.fg_units_integralClosure`), exactly as in Stoll's `fg_point_of_numberField`.
-/

open WeierstrassCurve WeierstrassCurve.Affine NumberField

namespace BSDTrackA

/-- The 2-Selmer group of `W/ℚ` (Stoll's `selmerGroup₂` for the ring of integers `𝓞 ℚ` and the
completions at the infinite places), computed on the model `C • W` with `a₁ = a₃ = 0`. -/
noncomputable abbrev selmer2Stoll (W : WeierstrassCurve ℚ) [W.IsElliptic] (C : VariableChange ℚ)
    [(C • W).IsCharNeTwoNF] : Subgroup (C • W).toAffine.M :=
  (C • W).toAffine.selmerGroup₂ (𝓞 ℚ) (fun v : InfinitePlace ℚ ↦ v.Completion)

/-- The 2-Selmer group of an elliptic curve over `ℚ` is finite (Stoll's `finite_selmerGroup₂`). -/
theorem finite_selmer2Stoll (W : WeierstrassCurve ℚ) [W.IsElliptic] (C : VariableChange ℚ)
    [(C • W).IsCharNeTwoNF] : Finite (selmer2Stoll W C) := by
  have (p : (C • W).toAffine.f.Factors) :
      Finite (ClassGroup ((C • W).toAffine.ringOfIntegersFactor (𝓞 ℚ) p)) :=
    NumberField.finite_classGroup_integralClosure ℚ (AdjoinRoot (p : Polynomial ℚ))
  have (p : (C • W).toAffine.f.Factors) :
      IsMulFG ((C • W).toAffine.ringOfIntegersFactor (𝓞 ℚ) p)ˣ :=
    NumberField.fg_units_integralClosure ℚ (AdjoinRoot (p : Polynomial ℚ))
  exact (C • W).toAffine.finite_selmerGroup₂

/-- The change of variables does not change the size of the rational `2`-torsion. -/
theorem card_ker_nsmul_two_variableChange (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (C : VariableChange ℚ) :
    Nat.card (nsmulAddMonoidHom (α := (C • W).toAffine.Point) 2).ker =
      Nat.card (nsmulAddMonoidHom (α := W.toAffine.Point) 2).ker := by
  let e := Point.equivVariableChange W C
  refine Nat.card_congr (e.toEquiv.subtypeEquiv fun P ↦ ?_)
  simp only [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]
  change 2 • P = 0 ↔ 2 • e P = 0
  rw [← map_nsmul e]
  exact e.map_eq_zero_iff.symm

/-- **The 2-Selmer rank bound for every elliptic curve over `ℚ`**:
`2 ^ rank W(ℚ) · #W(ℚ)[2] ≤ #Sel⁽²⁾(W/ℚ)`. -/
theorem two_pow_mwRank_mul_le_card_selmer2Stoll (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (C : VariableChange ℚ) [(C • W).IsCharNeTwoNF] :
    2 ^ mwRank W * Nat.card (nsmulAddMonoidHom (α := W.toAffine.Point) 2).ker ≤
      Nat.card (selmer2Stoll W C) := by
  have := finite_selmer2Stoll W C
  have : IsAddFG (C • W).toAffine.Point := fg_point_of_numberField (W := (C • W).toAffine)
  have h := (C • W).toAffine.pow_rank_le_card_of_range_μ_le
    ((C • W).toAffine.range_μ_le_selmerGroup₂ (𝓞 ℚ) (fun v : InfinitePlace ℚ ↦ v.Completion))
  have hrank : Module.finrank ℤ (C • W).toAffine.Point = mwRank W :=
    LinearEquiv.finrank_eq (Point.equivVariableChange W C).toIntLinearEquiv
  rwa [hrank, card_ker_nsmul_two_variableChange] at h

/-- The rational `2`-torsion of an elliptic curve is nonempty, so its size is positive. -/
theorem card_ker_nsmul_two_pos (W : WeierstrassCurve ℚ) [W.IsElliptic] (C : VariableChange ℚ)
    [(C • W).IsCharNeTwoNF] :
    0 < Nat.card (nsmulAddMonoidHom (α := W.toAffine.Point) 2).ker := by
  rw [← card_ker_nsmul_two_variableChange W C, (C • W).toAffine.card_ker_nsmul_two]
  exact Nat.succ_pos _

/-- **Conditional rank-`r` BSD from a 2-Selmer bound, for every elliptic curve `W/ℚ`.**
If `W.LSeries` continues to an entire `f` with `ord_{s=1} f = r`, `W(ℚ)` has `r` independent
points, and the 2-Selmer group (Stoll's definition, on any model `C • W` with `a₁ = a₃ = 0`)
has at most `2 ^ r · #W(ℚ)[2]` elements, then `BSDRank W`. -/
theorem bsdRank_of_selmer2Stoll_bound (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (C : VariableChange ℚ) [(C • W).IsCharNeTwoNF] (r : ℕ)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    (hord : analyticOrderAt f 1 = (r : ℕ∞))
    (hpts : ∃ P : Fin r → W.toAffine.Point, LinearIndependent ℤ P)
    (hsel : Nat.card (selmer2Stoll W C) ≤
      2 ^ r * Nat.card (nsmulAddMonoidHom (α := W.toAffine.Point) 2).ker) :
    BSDRank W := by
  have : Module.Finite ℤ W.toAffine.Point := moduleFinite_point W
  have hle : mwRank W ≤ r := by
    have h1 := (two_pow_mwRank_mul_le_card_selmer2Stoll W C).trans hsel
    have h2 := Nat.le_of_mul_le_mul_right h1 (card_ker_nsmul_two_pos W C)
    exact (Nat.pow_le_pow_iff_right (le_refl 2)).1 h2
  have hge : r ≤ mwRank W := by
    obtain ⟨P, hP⟩ := hpts
    simpa [mwRank] using hP.fintype_card_le_finrank
  exact ⟨f, hf, hL, by rw [hord, le_antisymm hle hge]⟩

/-- The same statement with the model quantified existentially: it suffices that the Selmer bound
holds on **some** model `C • W` with `a₁ = a₃ = 0` (one always exists,
`WeierstrassCurve.exists_variableChange_isCharNeTwoNF`). -/
theorem bsdRank_of_selmer2Stoll_bound' (W : WeierstrassCurve ℚ) [W.IsElliptic] (r : ℕ)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    (hord : analyticOrderAt f 1 = (r : ℕ∞))
    (hpts : ∃ P : Fin r → W.toAffine.Point, LinearIndependent ℤ P)
    (hsel : ∃ C : VariableChange ℚ, ∃ _ : (C • W).IsCharNeTwoNF,
      Nat.card (selmer2Stoll W C) ≤
        2 ^ r * Nat.card (nsmulAddMonoidHom (α := W.toAffine.Point) 2).ker) :
    BSDRank W := by
  obtain ⟨C, _, hC⟩ := hsel
  exact bsdRank_of_selmer2Stoll_bound W C r f hf hL hord hpts hC

end BSDTrackA
