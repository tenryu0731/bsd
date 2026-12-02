import Mathlib

/-!
# The `ρ`-part over a division algebra: abstract data and its conjectures (X-28)

Campaign X-28 (ticket `bsd-research/review/S-56-tickets.md` §3, project files). Same rules as
`BsdExp/Conjectures.lean` (kept in a separate file to avoid edit collisions with parallel
campaigns): each conjecture is a `def … : Prop` in `BsdExp.Conj`, used only as a hypothesis, with
its ledger ID from `bsd-research/assumptions-ledger.md`.

**Setting (not formalised).** `G = Gal(L/ℚ)` finite, `ρ` an irreducible representation of `G`
with Schur index `d` over `ℚ_p`, `W_ρ` the simple `ℚ_p[G]`-module of `ρ`, `D = End_G(W_ρ)` (a
division algebra of index `d` over `ℚ_p(χ_ρ)`), `E/ℚ` with good ordinary reduction at `p`,
`L ∩ ℚ_∞ = ℚ` (A-58, `BsdB.DivisionMultiplicity`). Every `ρ`-part below is `Hom_G(W_ρ, ·)`, a
`D`-module, and every multiplicity is counted, as in F-45 N5, as the multiplicity of `ρ` over
`ℚ̄_p`: a `D`-module of `D`-rank `n` carries `ρ`-multiplicity `d · n` (`W_ρ ⊗ ℚ̄_p` contains each
conjugate of `ρ` exactly `d` times).

**The data** (`RhoData`, abstract in the sense of L-19 note D2: Lean does not know what the
objects are, only the structure the known theorems give them):
* `V` — `Hom_G(W_ρ, X(E/Lℚ_∞) ⊗ ℚ_p)`, finite-dimensional over `D` (`X` is Λ-torsion, Kato);
* `T` — `γ - 1`, a `D`-linear endomorphism of `V` (`γ` commutes with `G` since `L ∩ ℚ_∞ = ℚ`);
* `Sel` — `Hom_G(W_ρ, V_p Sel_{p^∞}(E/L))` with the control isomorphism `Sel ≃ ker T`
  (Mazur's control theorem, `ρ`-part; the convention of `BsdExp.PadicRoute.IwasawaInputs`);
* `Pt` — `Hom_G(W_ρ, ℚ_p ⊗ E(L))` with the injective Kummer map `Pt ↪ Sel`;
* `ordInf` — `ord_{s=1} L(E, ρ, s)`, `ordP` — `ord_{T=0} L_p(E, ρ)` (both `ρ`-normalised).

The order of the characteristic element is *defined* from the data: `ord_{T=0} char_Λ(X^ρ) =
d · dim_D (T-primary part of V)` (`RhoData.ordChar`). This is the structure theorem read over `D`
(A-58: the Jordan type of `T` over `ℚ̄_p` is the type over `D` with each part repeated `d` times);
for `D = ℚ_p`, `d = 1` it is `BsdExp.PadicRoute.order_charSeries`
(`BsdExp.RhoPart.ofCurve_ordChar`).
-/

open Module

namespace BsdExp.RhoPart

section Primary

variable {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module D V]

/-- The `T`-primary part `⋃ₖ ker Tᵏ` of a `D`-linear endomorphism (the generalised `0`-eigenspace;
over a field it is `Module.End.maxGenEigenspace T 0`, `BsdExp.RhoPart.primary_eq_maxGenEigenspace`).
-/
def primary (T : V →ₗ[D] V) : Submodule D V where
  carrier := {v | ∃ k : ℕ, (T ^ k) v = 0}
  add_mem' := by
    intro a b ha hb
    obtain ⟨m, hm⟩ : ∃ k : ℕ, (T ^ k) a = 0 := ha
    obtain ⟨n, hn⟩ : ∃ k : ℕ, (T ^ k) b = 0 := hb
    show ∃ k : ℕ, (T ^ k) (a + b) = 0
    refine ⟨m + n, ?_⟩
    have ha' : (T ^ (m + n)) a = (T ^ n) ((T ^ m) a) := by
      rw [add_comm, pow_add, Module.End.mul_apply]
    have hb' : (T ^ (m + n)) b = (T ^ m) ((T ^ n) b) := by
      rw [pow_add, Module.End.mul_apply]
    rw [map_add, ha', hb', hm, hn, map_zero, map_zero, add_zero]
  zero_mem' := by
    show ∃ k : ℕ, (T ^ k) 0 = 0
    exact ⟨0, map_zero _⟩
  smul_mem' := by
    intro c v hv
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (T ^ k) v = 0 := hv
    show ∃ k : ℕ, (T ^ k) (c • v) = 0
    exact ⟨k, by rw [map_smul, hk, smul_zero]⟩

theorem mem_primary {T : V →ₗ[D] V} {v : V} : v ∈ primary T ↔ ∃ k : ℕ, (T ^ k) v = 0 :=
  Iff.rfl

end Primary

/-- **Abstract data of the `ρ`-part** of `(E, L, p)` over the division algebra `D = End_G(W_ρ)`
(see the module docstring for what each field stands for). -/
structure RhoData (D : Type) [DivisionRing D] where
  /-- The Schur index of `ρ` over `ℚ_p`: a `D`-line carries `ρ`-multiplicity `d`. -/
  d : ℕ
  d_pos : 0 < d
  /-- `Hom_G(W_ρ, X(E/Lℚ_∞) ⊗ ℚ_p)`. -/
  V : Type
  [addCommGroup : AddCommGroup V]
  [module : Module D V]
  [finiteDimensional : FiniteDimensional D V]
  /-- `γ - 1`, `D`-linear. -/
  T : V →ₗ[D] V
  /-- `Hom_G(W_ρ, V_p Sel_{p^∞}(E/L))`. -/
  Sel : Type
  [selAddCommGroup : AddCommGroup Sel]
  [selModule : Module D Sel]
  /-- The control isomorphism `Sel^ρ ≃ ker T`. -/
  ctrl : Sel ≃ₗ[D] LinearMap.ker T
  /-- `Hom_G(W_ρ, ℚ_p ⊗ E(L))`. -/
  Pt : Type
  [ptAddCommGroup : AddCommGroup Pt]
  [ptModule : Module D Pt]
  /-- The Kummer map `Pt^ρ → Sel^ρ`. -/
  kummer : Pt →ₗ[D] Sel
  kummer_injective : Function.Injective kummer
  /-- `ord_{s=1} L(E, ρ, s)`. -/
  ordInf : ℕ∞
  /-- `ord_{T=0} L_p(E, ρ)`. -/
  ordP : ℕ∞

attribute [instance] RhoData.addCommGroup RhoData.module RhoData.finiteDimensional
  RhoData.selAddCommGroup RhoData.selModule RhoData.ptAddCommGroup RhoData.ptModule

namespace RhoData

variable {D : Type} [DivisionRing D] (R : RhoData D)

instance finiteDimensional_sel : FiniteDimensional D R.Sel :=
  Module.Finite.equiv R.ctrl.symm

instance finiteDimensional_pt : FiniteDimensional D R.Pt :=
  FiniteDimensional.of_injective R.kummer R.kummer_injective

/-- `ord_{T=0} char_Λ(X^ρ)`, `ρ`-normalised: `d · dim_D` of the `T`-primary part (the structure
theorem read over `D`). -/
noncomputable def ordChar : ℕ∞ := ((R.d * finrank D (primary R.T) : ℕ) : ℕ∞)

theorem ordChar_eq : R.ordChar = ((R.d * finrank D (primary R.T) : ℕ) : ℕ∞) := rfl

/-- `r_p(ρ)`: the `ρ`-multiplicity of `V_p Sel_{p^∞}(E/L)`. -/
noncomputable def selRank : ℕ := R.d * finrank D R.Sel

/-- The `ρ`-multiplicity of `E(L) ⊗ ℚ_p` (the `ρ`-part of the Mordell–Weil rank). -/
noncomputable def mwRank : ℕ := R.d * finrank D R.Pt

/-- **The Selmer form of the `ρ`-part of BSD**: `ord_{s=1} L(E, ρ, s) = r_p(ρ)`. -/
def SelmerRankBSD : Prop := R.ordInf = (R.selRank : ℕ∞)

/-- **The rank part of the `ρ`-part of BSD**: `ord_{s=1} L(E, ρ, s) = m_ρ(E(L) ⊗ ℚ_p)`. -/
def BSDRank : Prop := R.ordInf = (R.mwRank : ℕ∞)

/-- **`h_p(P) ≠ 0`** for a point `x` of the `ρ`-part: the image of `x` in `Sel ≃ ker T` is not in
`T V`. Through the control theorem `V / TV ≃ Sel^*` (`PadicRoute.IwasawaInputs.bockstein`) this is
"the Bockstein (`p`-adic height) pairing `⟨κ x, ·⟩` on `Sel` is nonzero"; on a `D`-line
`Sel = κ(x) D` with the `ρ`-invariant form one-dimensional (H-33 lemma Pf) it is the single number
`h_p(x) ≠ 0`. -/
def HeightNonzero (x : R.Pt) : Prop :=
  ((R.ctrl (R.kummer x) : LinearMap.ker R.T) : R.V) ∉ LinearMap.range R.T

end RhoData

end BsdExp.RhoPart

namespace BsdExp.Conj

open BsdExp.RhoPart

variable {D : Type} [DivisionRing D]

/-- **[AS-50] The `ρ`-part of the cyclotomic main conjecture, divisibility `char_ρ ∣ L_p(E, ρ)`**
(the Selmer upper bound, Euler-system direction), read on orders:
`ord_{T=0} char_Λ(X^ρ) ≤ ord_{T=0} L_p(E, ρ)`. For `ρ = 1` it is the order form of Kato's
`[AS-11]` (`BsdExp.RhoPart.bsdRank_of_rankOne_curve` uses `[AS-11]` through
`PadicRoute.order_eq_of_kato`). Strength: open in general. Known (recalled from memory, unverified
here) for `ρ` a Dirichlet character by Kato's Euler system; for 2-dimensional odd `ρ` the Euler
systems of diagonal classes (Bertolini–Seveso–Venerucci, Darmon–Rotger) give Selmer bounds under
non-vanishing hypotheses; for quaternionic (even) `ρ` no Euler system is known (I-19 lemma E). -/
def IMCRhoUpper (R : RhoData D) : Prop := R.ordChar ≤ R.ordP

/-- **[AS-50] The `ρ`-part of the main conjecture, divisibility `L_p(E, ρ) ∣ char_ρ`**
(Skinner–Urban direction), read on orders: `ord_{T=0} L_p(E, ρ) ≤ ord_{T=0} char_Λ(X^ρ)`. For
`ρ = 1` the order form of `[AS-27]`. Strength: open in general for `ρ ≠ 1`. -/
def IMCRhoLower (R : RhoData D) : Prop := R.ordP ≤ R.ordChar

/-- **[AS-51] `W2-ord_ρ`**: `ord_{s=1} L(E, ρ, s) = ord_{T=0} L_p(E, ρ)`. For `ρ = 1` it is
`[AS-15]` (`BsdExp.Conj.W2Ord`). Strength: BSD-level (it is the conjunction of the `ρ`-part of BSD
and of the `p`-adic BSD conjecture for `E ⊗ ρ`, as for `[AS-15]`). -/
def W2OrdRho (R : RhoData D) : Prop := R.ordInf = R.ordP

/-- **[AS-51] The `(Σ)` (`p`-adic) half of `W2-ord_ρ`**: `ord_{T=0} L_p(E, ρ) ≤ ord_{s=1}
L(E, ρ, s)`. For `ρ = 1`, `[AS-17]`. Strength: open (for `ord_∞ = d` it is equivalent, under
`[AS-50]`, to `h_p(P) ≠ 0` and `r_p(ρ) = d`: `BsdExp.RhoPart.w2OrdRhoLe_iff`). -/
def W2OrdRhoLe (R : RhoData D) : Prop := R.ordP ≤ R.ordInf

/-- **[AS-51] The `(T)` half of `W2-ord_ρ`**: `ord_{s=1} L(E, ρ, s) ≤ ord_{T=0} L_p(E, ρ)`. For
`ρ = 1`, `[AS-18]`. Strength: open in general; at `D`-rank one it follows from `[AS-50]` (upper
bound) and a nonzero point (`BsdExp.RhoPart.rankOne`). -/
def W2OrdRhoGe (R : RhoData D) : Prop := R.ordInf ≤ R.ordP

/-- **[AS-52] `Sch^Sel_ρ`**: no Jordan block of `T` at `0` on the `ρ`-part (`T(Tv) = 0 ⇒ Tv = 0`),
the `ρ`-part of the Selmer-form Schneider conjecture `[AS-28]` (`BsdExp.Conj.SelmerNoJordan`).
Strength: open; at `D`-rank one it follows from `[AS-50]` and the `(Σ)` half of `[AS-51]`
(`BsdExp.RhoPart.noJordan_of_rankOne`). -/
def SelmerNoJordanRho (R : RhoData D) : Prop := ∀ v : R.V, R.T (R.T v) = 0 → R.T v = 0

/-- **[AS-53] `O1_ρ`**: `Ш(E/L)[p^∞]^ρ` is finite, i.e. the Kummer map of the `ρ`-part is onto
(`V_p Ш^ρ = 0`); the `ρ`-part of `[AS-14]` (`BsdExp.Conj.ShaPrimaryFinite`). Strength: open in
general (BSD-level); at `D`-rank one it follows from `[AS-50]`, the `(Σ)` half of `[AS-51]` and one
nonzero point (`BsdExp.RhoPart.rankOne`, A-58). -/
def ShaRhoFinite (R : RhoData D) : Prop := Function.Surjective R.kummer

end BsdExp.Conj
