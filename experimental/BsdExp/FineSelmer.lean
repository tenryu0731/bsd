import BsdExp.ConjecturesFine
import BsdExp.PadicRoute
import BsdB.FineSelmerCore

/-!
# `[AS-28] ⇔ [AS-58] ∧ [AS-59]` for `rank ≥ 1` (L-25, proposition A61)

Campaign L-25 (ticket `bsd-research/review/S-60-tickets.md` §5 (2)). A-61
(`review/A-61-fine-selmer.md` §2) splits the Selmer-form Schneider conjecture `Sch^Sel` `[AS-28]`
into the fine-Selmer part `Sch_0` `[AS-58]` and one bit in the `loc_p` direction `[AS-59]`, using
the Poitou–Tate sequence `0 → H¹_Iw(ℚ,T) → H¹_{/f,Iw}(ℚ_p,T) → X_Sel → X_0 → 0` (ordinary `p`;
Kato 2004 §17, recalled from memory) and the elementary proposition A61, formalised in the main
line as `BsdB.FineSelmerCore`.

**Abstract data** (as in `BsdExp.PadicRoute`): `V` stands for `X_Sel ⊗ ℚ_p` with `T = γ - 1`
(the same `V`, `T` as in `PadicRoute.IwasawaInputs`), `V0` for `X_0 ⊗ ℚ_p` with `T0`, `π` for
the surjection `X_Sel → X_0`, and `c ∈ V` for a generator of the image of the rank-one module
`H¹_{/f,Iw}(ℚ_p,T)`. `FineSelmerInputs` bundles what is known about them: `π` is onto and
`Γ`-equivariant, its kernel is the cyclic module `K[T]·c` (exactness and `Λ`-rank one), and
`c ∉ range T` when `rank E(ℚ) ≥ 1` (A61 (e): `loc_p ≠ 0`, the Kummer image of a point of infinite
order in `E(ℚ_p) ⊗ ℚ_p`). Strength of the bundle: known (Poitou–Tate, Kato), not formalised,
recalled from memory as in A-61.

Main results:
* `fineSelmerNoJordan_of_selmerNoJordan` — `[AS-28] ⇒ [AS-58]` (A61 (a)), no rank condition.
* `selmerNoJordan_iff_fine_and_locP` — **`rank ≥ 1 ⇒ ([AS-28] ⇔ [AS-58] ∧ [AS-59])`**.
* `selmerNoJordan_iff_locP_of_fine` — under `[AS-58]`, `[AS-28] ⇔ [AS-59]`.
* `finrank_ker_inf_range_le_one_of_fine` — under `[AS-58]`, at most one Jordan block of length
  `≥ 2` at `T = 0` (A61 (b), lemma "one block").
* `schneider_iff_fine_and_locP_of_sha` — with `PadicRoute.IwasawaInputs` and `Ш[p^∞]` finite
  `[AS-14]`: the classical Schneider conjecture `[AS-13]` is `[AS-58] ∧ [AS-59]` for `rank ≥ 1`.

None of this moves a wall: `[AS-58]` and `[AS-59]` are open, and the result is a reformulation
of `Sch^Sel` (A-61, S-60).
-/

open Module LinearMap TensorProduct BsdB.FineSelmerCore

namespace BsdExp.FineSelmer

/-- The known inputs relating the Selmer module, the fine Selmer module and the `loc_p` image
(Poitou–Tate, ordinary `p`; A-61 §2). Strength: known theorems, not formalised. -/
structure FineSelmerInputs (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] (T : Module.End ℚ_[p] V)
    {V0 : Type*} [AddCommGroup V0] [Module ℚ_[p] V0] (T0 : Module.End ℚ_[p] V0)
    (π : V →ₗ[ℚ_[p]] V0) (c : V) : Prop where
  /-- `X_Sel → X_0` is onto (Poitou–Tate). -/
  surj : Function.Surjective π
  /-- `π` is `Γ`-equivariant. -/
  comm : ∀ v, π (T v) = T0 (π v)
  /-- The kernel is the image of `H¹_{/f,Iw}(ℚ_p,T)`, cyclic since that module has `Λ`-rank `1`. -/
  ker_eq : LinearMap.ker π = cyclicSpan T c
  /-- A61 (e): for `rank E(ℚ) ≥ 1`, `loc_p ≠ 0`, i.e. `c ∉ X·M` (here `c ∉ range T`). -/
  loc_ne : 1 ≤ BSDTrackA.mwRank W → c ∉ LinearMap.range T

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℚ}
  {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
  {V0 : Type*} [AddCommGroup V0] [Module ℚ_[p] V0]
  {T : Module.End ℚ_[p] V} {T0 : Module.End ℚ_[p] V0} {π : V →ₗ[ℚ_[p]] V0} {c : V}

omit [FiniteDimensional ℚ_[p] V] in
/-- `[AS-58]` on `V0` is "no Jordan block modulo `ker π`" on `V`. -/
theorem fineSelmerNoJordan_iff (hF : FineSelmerInputs W p T T0 π c) :
    Conj.FineSelmerNoJordan T0 ↔ NoJordanMod T (LinearMap.ker π) := by
  constructor
  · intro h v hv
    rw [LinearMap.mem_ker] at hv ⊢
    rw [hF.comm, hF.comm] at hv
    rw [hF.comm]
    exact h _ hv
  · intro h w hw
    obtain ⟨v, rfl⟩ := hF.surj w
    rw [← hF.comm, ← hF.comm] at hw
    have hv := h v (LinearMap.mem_ker.2 hw)
    rw [LinearMap.mem_ker, hF.comm] at hv
    exact hv

/-- **`[AS-28] ⇒ [AS-58]`** (proposition A61 (a)), for every rank. -/
theorem fineSelmerNoJordan_of_selmerNoJordan (hF : FineSelmerInputs W p T T0 π c)
    (h : Conj.SelmerNoJordan T) : Conj.FineSelmerNoJordan T0 := by
  rw [fineSelmerNoJordan_iff hF, hF.ker_eq]
  exact noJordanMod_of_noJordan (map_mem_cyclicSpan T c) h

/-- **`rank E(ℚ) ≥ 1 ⇒ ([AS-28] ⇔ [AS-58] ∧ [AS-59])`** (A-61, proposition A61 (a)(c)). -/
theorem selmerNoJordan_iff_fine_and_locP (hF : FineSelmerInputs W p T T0 π c)
    (hr : 1 ≤ BSDTrackA.mwRank W) :
    Conj.SelmerNoJordan T ↔ Conj.FineSelmerNoJordan T0 ∧ Conj.LocPOneBit T (LinearMap.ker π) := by
  rw [fineSelmerNoJordan_iff hF, hF.ker_eq]
  exact noJordan_iff (hF.loc_ne hr)

/-- Under `[AS-58]` and `rank ≥ 1`, `[AS-28]` is the single bit `[AS-59]`. -/
theorem selmerNoJordan_iff_locP_of_fine (hF : FineSelmerInputs W p T T0 π c)
    (hr : 1 ≤ BSDTrackA.mwRank W) (h : Conj.FineSelmerNoJordan T0) :
    Conj.SelmerNoJordan T ↔ Conj.LocPOneBit T (LinearMap.ker π) := by
  rw [selmerNoJordan_iff_fine_and_locP hF hr]
  exact ⟨fun h' => h'.2, fun h' => ⟨h, h'⟩⟩

/-- Under `[AS-58]`, `X_Sel ⊗ ℚ_p` has at most one Jordan block of length `≥ 2` at `T = 0`
(A61 (b), lemma "one block"): `dim (ker T ⊓ range T) ≤ 1`. -/
theorem finrank_ker_inf_range_le_one_of_fine (hF : FineSelmerInputs W p T T0 π c)
    (h : Conj.FineSelmerNoJordan T0) :
    finrank ℚ_[p] (LinearMap.ker T ⊓ LinearMap.range T : Submodule ℚ_[p] V) ≤ 1 := by
  have h0 := (fineSelmerNoJordan_iff hF).1 h
  rw [hF.ker_eq] at h0
  exact finrank_ker_inf_range_le_one h0

/-- With `PadicRoute.IwasawaInputs` and `Ш[p^∞]` finite `[AS-14]`, for `rank ≥ 1` the classical
Schneider conjecture `[AS-13]` is `[AS-58] ∧ [AS-59]`. -/
theorem schneider_iff_fine_and_locP_of_sha {charSeries : PowerSeries ℤ_[p]}
    {Sel : Type*} [AddCommGroup Sel] [Module ℚ_[p] Sel]
    {kummer : ℚ_[p] ⊗[ℤ] W.toAffine.Point →ₗ[ℚ_[p]] Sel}
    {height : LinearMap.BilinForm ℚ_[p] (ℚ_[p] ⊗[ℤ] W.toAffine.Point)}
    (hI : PadicRoute.IwasawaInputs W p T charSeries kummer height)
    (hSha : Conj.ShaPrimaryFinite W kummer) (hF : FineSelmerInputs W p T T0 π c)
    (hr : 1 ≤ BSDTrackA.mwRank W) :
    Conj.Schneider W height ↔
      Conj.FineSelmerNoJordan T0 ∧ Conj.LocPOneBit T (LinearMap.ker π) := by
  rw [← PadicRoute.selmerNoJordan_iff_schneider_of_sha hI hSha]
  exact selmerNoJordan_iff_fine_and_locP hF hr

end BsdExp.FineSelmer
