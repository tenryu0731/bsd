import BsdExp.ConjecturesRho
import BsdExp.RemainingForm

/-!
# X-28: the remaining form of the `ρ`-part over `D`, side by side with `E/ℚ`

Campaign X-28 (ticket `bsd-research/review/S-56-tickets.md` §3; write-up
`bsd-research/review/X-28-rho-remaining.md`, project files). The data and conjectures are in
`BsdExp/ConjecturesRho.lean` (`RhoData`, `[AS-50]`–`[AS-53]`).

For `E/ℚ` the rank part of BSD beyond `W2-ord` is exactly `Sch^Sel ∧ O1_p` (L-21,
`BsdExp.RemainingForm.bsdRank_iff_selmerNoJordan_and_sha`). A-58 (`BsdB.DivisionMultiplicity`)
found that on a `ρ`-part of `D`-rank one these two are absorbed by "one point" and
"`ord_T char_ρ = d`". This file writes both shapes over the same abstract data and separates which
inputs are independent.

Main results.

* **General `D`-rank** (the L-21 form over `D`): given `W2-ord_ρ` `[AS-51]` and both halves of
  `[AS-50]`, `SelmerRankBSD_ρ ⇔ Sch^Sel_ρ` (`selmerRankBSD_iff_noJordan`) and
  `BSDRank_ρ ⇔ Sch^Sel_ρ ∧ O1_ρ` (`bsdRank_iff`).
* **`D`-rank one** (ticket (i)): `ord_∞ = d` with the upper half of `[AS-50]` and the `(Σ)` half of
  `[AS-51]` gives `Sch^Sel_ρ` with no point (`noJordan_of_rankOne`); one nonzero point adds
  `O1_ρ`, both forms of the `ρ`-part of BSD, the `(T)` half of `[AS-51]` and `h_p(P) ≠ 0`
  (`rankOne`). Under both halves of `[AS-50]`, the `(Σ)` half of `[AS-51]` is equivalent to
  `h_p(P) ≠ 0 ∧ r_p(ρ) = d` (`w2OrdRhoLe_iff`).
* **Witnesses** (relative non-implications for abstract data, F-40 M6; they say nothing about
  actual `ρ`-parts): `D`-rank two with all of `[AS-50]`, `[AS-51]`, `O1_ρ` and a point but not
  `Sch^Sel_ρ` (`exists_jordan_world`, A-58 (b) `D[T]/T²`); `D`-rank two with all of `[AS-50]`,
  `[AS-51]`, `Sch^Sel_ρ` and a point with `h_p ≠ 0` but not `O1_ρ` (`exists_sha_world`);
  `D`-rank one without a point: `O1_ρ` fails (`exists_noPoint_world`); without the upper half of
  `[AS-50]`: `Sch^Sel_ρ` fails (`exists_noUpper_world`); `h_p(P) ≠ 0` without `r_p(ρ) = d` does
  not give the `(Σ)` half (`exists_height_not_padicHalf_world`).
* **`ρ = 1`** (ticket (iii)): with `D = ℚ_p`, `d = 1` (`ofCurve`), L-21's statement is re-derived
  from `bsdRank_iff` (`bsdRank_iff_selmerNoJordan_and_sha_of_rho`), and the `D`-rank-one theorem is
  the analytic-rank-one case of `E/ℚ` (`bsdRank_of_rankOne_curve`: Kato `[AS-11]`, `[AS-17]`,
  `ord_∞ = 1` and a point).

Honest scope. The `D`-rank-one statements are the rank-one argument read over `D` (A-58); the scale
`d` is the only difference from `E/ℚ`, and for `E/ℚ` (`d = 1`) `D`-rank one is analytic rank one.
Nothing here moves a wall of `E/ℚ`; no result goes beyond analytic rank `≤ 1`.
-/

open Module

namespace BsdExp.RhoPart

/-! ### Linear algebra over a division ring -/

section LinearAlgebra

variable {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module D V] (T : V →ₗ[D] V)

theorem ker_le_primary : LinearMap.ker T ≤ primary T := fun v hv =>
  mem_primary.2 ⟨1, by rw [pow_one]; exact LinearMap.mem_ker.1 hv⟩

/-- Without a Jordan block at `0` the primary part is the kernel. -/
theorem primary_le_ker_of_noJordan (h : ∀ v : V, T (T v) = 0 → T v = 0) :
    primary T ≤ LinearMap.ker T := by
  intro v hv
  obtain ⟨k, hk⟩ := mem_primary.1 hv
  clear hv
  rw [LinearMap.mem_ker]
  induction k generalizing v with
  | zero =>
    rw [pow_zero, Module.End.one_apply] at hk
    rw [hk, map_zero]
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply] at hk
    exact h v (ih (T v) hk)

theorem noJordan_of_primary_le_ker (h : primary T ≤ LinearMap.ker T) (v : V)
    (hv : T (T v) = 0) : T v = 0 := by
  have hmem : v ∈ primary T := mem_primary.2 ⟨2, by rw [pow_two, Module.End.mul_apply]; exact hv⟩
  exact LinearMap.mem_ker.1 (h hmem)

/-- If `T` is injective its primary part is `0`. -/
theorem primary_eq_bot_of_injective (h : Function.Injective T) : primary T = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  obtain ⟨k, hk⟩ := mem_primary.1 hv
  rw [Submodule.mem_bot]
  have hinj : Function.Injective (T ^ k) := by
    rw [Module.End.coe_pow]
    exact h.iterate k
  exact hinj (by rw [hk, map_zero])

/-- No Jordan block at `0` is `ker T ∩ T V = 0` (the Bockstein is injective on `ker T`). -/
theorem noJordan_iff_disjoint :
    (∀ v : V, T (T v) = 0 → T v = 0) ↔ Disjoint (LinearMap.ker T) (LinearMap.range T) := by
  rw [Submodule.disjoint_def]
  constructor
  · intro h x hxk hxr
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.1 hxr
    exact h y (LinearMap.mem_ker.1 hxk)
  · intro h v hv
    exact h (T v) (LinearMap.mem_ker.2 hv) (LinearMap.mem_range_self T v)

/-- On a one-dimensional kernel, `ker T ∩ T V = 0` is "the generator is not in `T V`". -/
theorem disjoint_iff_notMem_range {x : V} (hxk : x ∈ LinearMap.ker T) (hx0 : x ≠ 0)
    (h1 : finrank D (LinearMap.ker T) = 1) :
    Disjoint (LinearMap.ker T) (LinearMap.range T) ↔ x ∉ LinearMap.range T := by
  constructor
  · intro hd hxr
    exact hx0 (Submodule.disjoint_def.1 hd x hxk hxr)
  · intro hxr
    rw [Submodule.disjoint_def]
    intro y hyk hyr
    have hne : (⟨x, hxk⟩ : LinearMap.ker T) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (K := D) _ hne).1 h1 ⟨y, hyk⟩
    have hc' : c • x = y := congrArg Subtype.val hc
    by_contra hy
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hc'
      exact hy hc'.symm
    apply hxr
    have hx : x = c⁻¹ • y := by rw [← hc', smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [hx]
    exact Submodule.smul_mem _ _ hyr

variable [FiniteDimensional D V]

theorem finrank_ker_le_primary :
    finrank D (LinearMap.ker T) ≤ finrank D (primary T) :=
  Submodule.finrank_mono (ker_le_primary T)

/-- No Jordan block at `0` iff `dim ker T = dim (T-primary part)` (over a division ring). -/
theorem noJordan_iff_finrank :
    (∀ v : V, T (T v) = 0 → T v = 0) ↔
      finrank D (LinearMap.ker T) = finrank D (primary T) := by
  constructor
  · intro h
    rw [le_antisymm (primary_le_ker_of_noJordan T h) (ker_le_primary T)]
  · intro h
    exact noJordan_of_primary_le_ker T
      (Submodule.eq_of_le_of_finrank_eq (ker_le_primary T) h).ge

/-- A primary part of dimension `≤ 1` has no Jordan block (no point needed). -/
theorem noJordan_of_finrank_primary_le_one (h : finrank D (primary T) ≤ 1) :
    ∀ v : V, T (T v) = 0 → T v = 0 := by
  rw [noJordan_iff_finrank]
  have hkp := finrank_ker_le_primary T
  by_cases hk : LinearMap.ker T = ⊥
  · rw [primary_eq_bot_of_injective T (LinearMap.ker_eq_bot.1 hk), hk]
  · have : 1 ≤ finrank D (LinearMap.ker T) := Submodule.one_le_finrank_iff.2 hk
    omega

end LinearAlgebra

/-- Over a field the primary part is the maximal generalised `0`-eigenspace. -/
theorem primary_eq_maxGenEigenspace {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : Module.End K V) : primary T = T.maxGenEigenspace 0 := by
  ext v
  rw [mem_primary, Module.End.mem_maxGenEigenspace]
  simp only [zero_smul, sub_zero]

/-! ### The general `D`-rank: the L-21 form over `D` -/

namespace RhoData

variable {D : Type} [DivisionRing D] (R : RhoData D)

theorem finrank_sel : finrank D R.Sel = finrank D (LinearMap.ker R.T) := R.ctrl.finrank_eq

theorem finrank_pt_le : finrank D R.Pt ≤ finrank D R.Sel :=
  LinearMap.finrank_le_finrank_of_injective R.kummer_injective

theorem ordChar_le_iff (n : ℕ) :
    R.ordChar ≤ ((R.d * n : ℕ) : ℕ∞) ↔ finrank D (primary R.T) ≤ n := by
  rw [ordChar_eq, ENat.natCast_le_natCast]
  exact ⟨fun h => Nat.le_of_mul_le_mul_left h R.d_pos, fun h => Nat.mul_le_mul le_rfl h⟩

theorem ordChar_eq_iff (n : ℕ) :
    R.ordChar = ((R.d * n : ℕ) : ℕ∞) ↔ finrank D (primary R.T) = n := by
  rw [ordChar_eq, ENat.natCast_inj]
  exact ⟨Nat.eq_of_mul_eq_mul_left R.d_pos, fun h => by rw [h]⟩

/-- The image of a nonzero point in `ker T` is nonzero. -/
theorem ctrl_kummer_ne_zero {x : R.Pt} (hx : x ≠ 0) :
    ((R.ctrl (R.kummer x) : LinearMap.ker R.T) : R.V) ≠ 0 := by
  intro h
  apply hx
  apply R.kummer_injective
  apply R.ctrl.injective
  rw [map_zero, map_zero]
  exact Subtype.ext h

/-- `Sch^Sel_ρ ⇒ h_p(P) ≠ 0` for every nonzero point. -/
theorem heightNonzero_of_noJordan (hJ : Conj.SelmerNoJordanRho R) {x : R.Pt} (hx : x ≠ 0) :
    R.HeightNonzero x := by
  intro hr
  exact R.ctrl_kummer_ne_zero hx (Submodule.disjoint_def.1 ((noJordan_iff_disjoint R.T).1 hJ) _
    (R.ctrl (R.kummer x)).2 hr)

theorem ordInf_eq_ordChar (hU : Conj.IMCRhoUpper R) (hL : Conj.IMCRhoLower R)
    (hW : Conj.W2OrdRho R) : R.ordInf = R.ordChar :=
  Eq.trans hW (le_antisymm hL hU)

end RhoData

open RhoData

variable {D : Type} [DivisionRing D] (R : RhoData D)

/-- **The Selmer form, general `D`-rank**: given `W2-ord_ρ` `[AS-51]` and `[AS-50]`,
`ord_∞ = r_p(ρ) ⇔ Sch^Sel_ρ` (the `ρ`-analogue of
`BsdExp.RemainingForm.selmerRankBSD_iff_selmerNoJordan`). -/
theorem selmerRankBSD_iff_noJordan (hU : Conj.IMCRhoUpper R) (hL : Conj.IMCRhoLower R)
    (hW : Conj.W2OrdRho R) : R.SelmerRankBSD ↔ Conj.SelmerNoJordanRho R := by
  have hk := R.finrank_sel
  show R.ordInf = ((R.d * finrank D R.Sel : ℕ) : ℕ∞) ↔
    ∀ v : R.V, R.T (R.T v) = 0 → R.T v = 0
  rw [R.ordInf_eq_ordChar hU hL hW, R.ordChar_eq_iff, noJordan_iff_finrank R.T]
  constructor <;> intro h <;> omega

/-- **The rank form, general `D`-rank** (the `ρ`-analogue of L-21's
`bsdRank_iff_selmerNoJordan_and_sha`): given `W2-ord_ρ` `[AS-51]` and `[AS-50]`,
`BSDRank_ρ ⇔ Sch^Sel_ρ ∧ O1_ρ`. -/
theorem bsdRank_iff (hU : Conj.IMCRhoUpper R) (hL : Conj.IMCRhoLower R) (hW : Conj.W2OrdRho R) :
    R.BSDRank ↔ Conj.SelmerNoJordanRho R ∧ Conj.ShaRhoFinite R := by
  have hk := R.finrank_sel
  have hpt := R.finrank_pt_le
  have hkp := finrank_ker_le_primary R.T
  show R.ordInf = ((R.d * finrank D R.Pt : ℕ) : ℕ∞) ↔ _
  rw [R.ordInf_eq_ordChar hU hL hW, R.ordChar_eq_iff]
  constructor
  · intro h
    refine ⟨(noJordan_iff_finrank R.T).2 (by omega), ?_⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).1
      R.kummer_injective
  · rintro ⟨hJ, hS⟩
    have h1 := (noJordan_iff_finrank R.T).1 hJ
    have h2 := LinearMap.finrank_le_finrank_of_surjective (f := R.kummer) hS
    omega

/-! ### `D`-rank one (ticket (i)) -/

/-- **`Sch^Sel_ρ` at `D`-rank one needs no point**: `ord_∞ = d`, the upper half of `[AS-50]` and the
`(Σ)` half of `[AS-51]` give `dim_D (T-primary part) ≤ 1`, hence no Jordan block. -/
theorem noJordan_of_rankOne (hU : Conj.IMCRhoUpper R) (hLe : Conj.W2OrdRhoLe R)
    (hd : R.ordInf = (R.d : ℕ∞)) : Conj.SelmerNoJordanRho R := by
  have h : R.ordChar ≤ ((R.d * 1 : ℕ) : ℕ∞) := by
    rw [mul_one, ← hd]
    exact le_trans hU hLe
  exact noJordan_of_finrank_primary_le_one R.T ((R.ordChar_le_iff 1).1 h)

/-- **Ticket (i): the `ρ`-part at `D`-rank one.** If `ord_{s=1} L(E, ρ, s) = d` (one `D`-line),
the upper half of `[AS-50]` and the `(Σ)` half of `[AS-51]` hold, and the `ρ`-part has a nonzero
point `x`, then: the Selmer form and the rank form of the `ρ`-part of BSD, `Sch^Sel_ρ`, `O1_ρ`
(`Ш^ρ[p^∞]` finite), the full `W2-ord_ρ` (the `(T)` half comes for free) and `h_p(x) ≠ 0`. -/
theorem rankOne (hU : Conj.IMCRhoUpper R) (hLe : Conj.W2OrdRhoLe R)
    (hd : R.ordInf = (R.d : ℕ∞)) {x : R.Pt} (hx : x ≠ 0) :
    R.SelmerRankBSD ∧ R.BSDRank ∧ Conj.SelmerNoJordanRho R ∧ Conj.ShaRhoFinite R ∧
      Conj.W2OrdRho R ∧ R.HeightNonzero x := by
  have hprim : finrank D (primary R.T) ≤ 1 := by
    have h : R.ordChar ≤ ((R.d * 1 : ℕ) : ℕ∞) := by
      rw [mul_one, ← hd]
      exact le_trans hU hLe
    exact (R.ordChar_le_iff 1).1 h
  have hpt : 1 ≤ finrank D R.Pt := by
    have hspan := finrank_span_singleton (K := D) hx
    rw [← hspan]
    exact Submodule.finrank_le _
  have hsel := R.finrank_pt_le
  have hk := R.finrank_sel
  have hkp := finrank_ker_le_primary R.T
  have hJ : Conj.SelmerNoJordanRho R := (noJordan_iff_finrank R.T).2 (by omega)
  have hS : Conj.ShaRhoFinite R :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).1 R.kummer_injective
  have hchar : R.ordChar = (R.d : ℕ∞) := by
    have h1 : finrank D (primary R.T) = 1 := by omega
    rw [R.ordChar_eq, h1, mul_one]
  have hsel1 : finrank D R.Sel = 1 := by omega
  have hpt1 : finrank D R.Pt = 1 := by omega
  refine ⟨?_, ?_, hJ, hS, ?_, R.heightNonzero_of_noJordan hJ hx⟩
  · show R.ordInf = ((R.d * finrank D R.Sel : ℕ) : ℕ∞)
    rw [hd, hsel1, mul_one]
  · show R.ordInf = ((R.d * finrank D R.Pt : ℕ) : ℕ∞)
    rw [hd, hpt1, mul_one]
  · have hge : R.ordInf ≤ R.ordP := by
      rw [hd, ← hchar]
      exact hU
    exact le_antisymm hge hLe

/-- **Ticket (i), with the full `W2-ord_ρ`** (the form written in the ticket). -/
theorem rankOne_of_w2OrdRho (hU : Conj.IMCRhoUpper R) (hW : Conj.W2OrdRho R)
    (hd : R.ordInf = (R.d : ℕ∞)) {x : R.Pt} (hx : x ≠ 0) :
    R.SelmerRankBSD ∧ R.BSDRank ∧ Conj.SelmerNoJordanRho R ∧ Conj.ShaRhoFinite R ∧
      R.HeightNonzero x := by
  have hLe : Conj.W2OrdRhoLe R := le_of_eq (Eq.symm hW)
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := rankOne R hU hLe hd hx
  exact ⟨h1, h2, h3, h4, h6⟩

/-- **`h_p(P) ≠ 0` and the `p`-adic half.** Under both halves of `[AS-50]`, with `ord_∞ = d` and a
nonzero point `x`, the `(Σ)` half of `W2-ord_ρ` is equivalent to `h_p(x) ≠ 0` together with
`r_p(ρ) = d` (`dim_D Sel = 1`). The second condition cannot be dropped:
`exists_height_not_padicHalf_world`. -/
theorem w2OrdRhoLe_iff (hU : Conj.IMCRhoUpper R) (hL : Conj.IMCRhoLower R)
    (hd : R.ordInf = (R.d : ℕ∞)) {x : R.Pt} (hx : x ≠ 0) :
    Conj.W2OrdRhoLe R ↔ R.HeightNonzero x ∧ finrank D R.Sel = 1 := by
  constructor
  · intro hLe
    obtain ⟨hSB, -, -, -, -, hH⟩ := rankOne R hU hLe hd hx
    refine ⟨hH, ?_⟩
    have h : ((R.d * finrank D R.Sel : ℕ) : ℕ∞) = ((R.d * 1 : ℕ) : ℕ∞) := by
      rw [mul_one, ← hd]
      exact Eq.symm hSB
    exact Nat.eq_of_mul_eq_mul_left R.d_pos (ENat.natCast_inj.1 h)
  · rintro ⟨hH, h1⟩
    have hk1 : finrank D (LinearMap.ker R.T) = 1 := by rw [← R.finrank_sel]; exact h1
    have hdisj := (disjoint_iff_notMem_range R.T (R.ctrl (R.kummer x)).2
      (R.ctrl_kummer_ne_zero hx) hk1).2 hH
    have hJ := (noJordan_iff_disjoint R.T).2 hdisj
    have hprim : finrank D (primary R.T) = 1 := by
      rw [← (noJordan_iff_finrank R.T).1 hJ]
      exact hk1
    show R.ordP ≤ R.ordInf
    rw [hd]
    refine le_trans hL ?_
    rw [R.ordChar_eq, hprim, mul_one]

/-! ### Witnesses (relative non-implications for abstract data, F-40 M6)

The worlds below are abstract data. They show which implications among the hypotheses of this
file cannot be proved *from these hypotheses*; they say nothing about actual `ρ`-parts. Each world
exists for every division ring `D` and every Schur index `d ≥ 1`. -/

section Worlds

variable (D)

/-- `T(a, b) = (b, 0)` on `D × D` (the module `D[T]/T²`, A-58 (b)). -/
def shiftT : (D × D) →ₗ[D] (D × D) := (LinearMap.inl D D D).comp (LinearMap.snd D D D)

theorem shiftT_apply (v : D × D) : shiftT D v = (v.2, 0) := rfl

theorem primary_shiftT : primary (shiftT D) = ⊤ := by
  refine eq_top_iff.2 fun v _ => mem_primary.2 ⟨2, ?_⟩
  have h : (shiftT D ^ 2) v = shiftT D (shiftT D v) := by rw [pow_two, Module.End.mul_apply]
  rw [h]
  exact Prod.ext rfl rfl

theorem finrank_primary_shiftT : finrank D (primary (shiftT D)) = 2 := by
  rw [primary_shiftT, finrank_top, Module.finrank_prod, Module.finrank_self] <;> rfl

theorem primary_zero_prod : primary (0 : (D × D) →ₗ[D] (D × D)) = ⊤ :=
  eq_top_iff.2 fun v _ => mem_primary.2 ⟨1, by simp⟩

theorem finrank_primary_zero_prod : finrank D (primary (0 : (D × D) →ₗ[D] (D × D))) = 2 := by
  rw [primary_zero_prod, finrank_top, Module.finrank_prod, Module.finrank_self] <;> rfl

theorem primary_zero_self : primary (0 : D →ₗ[D] D) = ⊤ :=
  eq_top_iff.2 fun v _ => mem_primary.2 ⟨1, by simp⟩

theorem finrank_primary_zero_self : finrank D (primary (0 : D →ₗ[D] D)) = 1 := by
  rw [primary_zero_self, finrank_top, Module.finrank_self] <;> rfl

/-- The Jordan world: `V = D[T]/T²` (`D`-rank two, one Jordan block), `Sel = Pt = ker T`
(`Ш^ρ` finite), `ord_∞ = o`, `ord_p = 2d`... see `jordanWorld_ordChar`. -/
def jordanWorld (d : ℕ) (hd : 0 < d) (oInf oP : ℕ∞) : RhoData D where
  d := d
  d_pos := hd
  V := D × D
  T := shiftT D
  Sel := LinearMap.ker (shiftT D)
  ctrl := LinearEquiv.refl D _
  Pt := LinearMap.ker (shiftT D)
  kummer := LinearMap.id
  kummer_injective := fun _ _ h => h
  ordInf := oInf
  ordP := oP

theorem jordanWorld_ordChar (d : ℕ) (hd : 0 < d) (oInf oP : ℕ∞) :
    (jordanWorld D d hd oInf oP).ordChar = ((2 * d : ℕ) : ℕ∞) := by
  show ((d * finrank D (primary (shiftT D)) : ℕ) : ℕ∞) = _
  rw [finrank_primary_shiftT, mul_comm]

theorem jordanWorld_not_noJordan (d : ℕ) (hd : 0 < d) (oInf oP : ℕ∞) :
    ¬ Conj.SelmerNoJordanRho (jordanWorld D d hd oInf oP) := by
  intro h
  have h0 := h ((0 : D), (1 : D)) (Prod.ext rfl rfl)
  have h1 : (1 : D) = 0 := congrArg Prod.fst h0
  exact one_ne_zero h1

/-- The point `(1, 0)` of the Jordan world (`Pt = ker T`). -/
def jordanPoint : LinearMap.ker (shiftT D) :=
  ⟨((1 : D), (0 : D)), LinearMap.mem_ker.2 (Prod.ext rfl rfl)⟩

theorem jordanPoint_ne_zero : jordanPoint D ≠ 0 := by
  intro h
  have h1 : (1 : D) = 0 :=
    congrArg (fun z : LinearMap.ker (shiftT D) => (z : D × D).1) h
  exact one_ne_zero h1

/-- **Ticket (ii): `D`-rank two, `Sch^Sel_ρ` is an independent residual.** For every `D` and `d`
there is a world with `ord_∞ = ord_p = 2d`, both halves of `[AS-50]`, `[AS-51]`, `O1_ρ` and a
nonzero point, in which `Sch^Sel_ρ`, both forms of the `ρ`-part of BSD and `h_p(P) ≠ 0` fail. -/
theorem exists_jordan_world (d : ℕ) (hd : 0 < d) :
    ∃ R : RhoData D, R.d = d ∧ R.ordInf = ((2 * d : ℕ) : ℕ∞) ∧
      Conj.IMCRhoUpper R ∧ Conj.IMCRhoLower R ∧ Conj.W2OrdRho R ∧ Conj.ShaRhoFinite R ∧
      (∃ x : R.Pt, x ≠ 0 ∧ ¬ R.HeightNonzero x) ∧
      ¬ Conj.SelmerNoJordanRho R ∧ ¬ R.BSDRank ∧ ¬ R.SelmerRankBSD := by
  let o : ℕ∞ := ((2 * d : ℕ) : ℕ∞)
  have hc := jordanWorld_ordChar D d hd o o
  have hU : Conj.IMCRhoUpper (jordanWorld D d hd o o) := le_of_eq hc
  have hL : Conj.IMCRhoLower (jordanWorld D d hd o o) := le_of_eq (Eq.symm hc)
  have hW : Conj.W2OrdRho (jordanWorld D d hd o o) := rfl
  have hJ := jordanWorld_not_noJordan D d hd o o
  refine ⟨jordanWorld D d hd o o, rfl, rfl, hU, hL, hW, fun y => ⟨y, rfl⟩,
    ⟨jordanPoint D, jordanPoint_ne_zero D, ?_⟩, hJ, ?_, ?_⟩
  · intro hH
    apply hH
    exact LinearMap.mem_range.2 ⟨((0 : D), (1 : D)), Prod.ext rfl rfl⟩
  · intro hB
    exact hJ ((bsdRank_iff _ hU hL hW).1 hB).1
  · intro hB
    exact hJ ((selmerRankBSD_iff_noJordan _ hU hL hW).1 hB)

/-- **`D`-rank one, without the upper half of `[AS-50]`.** The Jordan world with
`ord_∞ = ord_p = d`: `W2-ord_ρ`, `O1_ρ` and a point hold, `ord_∞ = d`, but `ord char = 2d > ord_p`
and `Sch^Sel_ρ` fails. So the Selmer upper bound cannot be dropped from `rankOne`. -/
theorem exists_noUpper_world (d : ℕ) (hd : 0 < d) :
    ∃ R : RhoData D, R.d = d ∧ R.ordInf = (d : ℕ∞) ∧ Conj.W2OrdRho R ∧
      Conj.IMCRhoLower R ∧ Conj.ShaRhoFinite R ∧ (∃ x : R.Pt, x ≠ 0) ∧
      ¬ Conj.IMCRhoUpper R ∧ ¬ Conj.SelmerNoJordanRho R := by
  have hc := jordanWorld_ordChar D d hd (d : ℕ∞) (d : ℕ∞)
  refine ⟨jordanWorld D d hd (d : ℕ∞) (d : ℕ∞), rfl, rfl, rfl, ?_, fun y => ⟨y, rfl⟩,
    ⟨jordanPoint D, jordanPoint_ne_zero D⟩, ?_,
    jordanWorld_not_noJordan D d hd _ _⟩
  · show (d : ℕ∞) ≤ _
    rw [hc]
    exact ENat.natCast_le_natCast.2 (by omega)
  · intro hU
    have h : ((2 * d : ℕ) : ℕ∞) ≤ (d : ℕ∞) := by
      rw [← hc]
      exact hU
    have h' : 2 * d ≤ d := ENat.natCast_le_natCast.1 h
    omega

/-- The `Ш` world: `V = D²`, `T = 0`, `Sel = ker T = D²`, `Pt = D` on the first coordinate
(`V_p Ш^ρ` one-dimensional over `D`), `ord_p = 2d`, `ord_∞ = oInf`. -/
def shaWorld (d : ℕ) (hd : 0 < d) (oInf : ℕ∞) : RhoData D where
  d := d
  d_pos := hd
  V := D × D
  T := 0
  Sel := LinearMap.ker (0 : (D × D) →ₗ[D] (D × D))
  ctrl := LinearEquiv.refl D _
  Pt := D
  kummer := LinearMap.codRestrict (LinearMap.ker (0 : (D × D) →ₗ[D] (D × D)))
    (LinearMap.inl D D D) (fun _ => LinearMap.mem_ker.2 rfl)
  kummer_injective := fun a b h =>
    congrArg (fun z : LinearMap.ker (0 : (D × D) →ₗ[D] (D × D)) => (z : D × D).1) h
  ordInf := oInf
  ordP := ((2 * d : ℕ) : ℕ∞)

theorem shaWorld_ordChar (d : ℕ) (hd : 0 < d) (oInf : ℕ∞) :
    (shaWorld D d hd oInf).ordChar = ((2 * d : ℕ) : ℕ∞) := by
  show ((d * finrank D (primary (0 : (D × D) →ₗ[D] (D × D))) : ℕ) : ℕ∞) = _
  rw [finrank_primary_zero_prod, mul_comm]

theorem shaWorld_noJordan (d : ℕ) (hd : 0 < d) (oInf : ℕ∞) :
    Conj.SelmerNoJordanRho (shaWorld D d hd oInf) := fun v _ => LinearMap.zero_apply v

theorem shaWorld_not_sha (d : ℕ) (hd : 0 < d) (oInf : ℕ∞) :
    ¬ Conj.ShaRhoFinite (shaWorld D d hd oInf) := by
  intro h
  obtain ⟨c, hc⟩ := h (⟨((0 : D), (1 : D)), LinearMap.mem_ker.2 rfl⟩ :
    LinearMap.ker (0 : (D × D) →ₗ[D] (D × D)))
  have h1 : (0 : D) = 1 :=
    congrArg (fun z : LinearMap.ker (0 : (D × D) →ₗ[D] (D × D)) => (z : D × D).2) hc
  exact zero_ne_one h1

theorem shaWorld_height (d : ℕ) (hd : 0 < d) (oInf : ℕ∞) :
    (shaWorld D d hd oInf).HeightNonzero (1 : D) := by
  intro h
  obtain ⟨y, hy⟩ := LinearMap.mem_range.1 h
  have h1 : (0 : D) = 1 := congrArg Prod.fst hy
  exact zero_ne_one h1

/-- **`D`-rank two, `O1_ρ` is an independent residual.** For every `D` and `d` there is a world
with `ord_∞ = ord_p = 2d`, both halves of `[AS-50]`, `[AS-51]`, `Sch^Sel_ρ` and a nonzero point with
`h_p ≠ 0`, in which `O1_ρ` and the rank form of the `ρ`-part of BSD fail (the Selmer form holds). -/
theorem exists_sha_world (d : ℕ) (hd : 0 < d) :
    ∃ R : RhoData D, R.d = d ∧ R.ordInf = ((2 * d : ℕ) : ℕ∞) ∧
      Conj.IMCRhoUpper R ∧ Conj.IMCRhoLower R ∧ Conj.W2OrdRho R ∧ Conj.SelmerNoJordanRho R ∧
      (∃ x : R.Pt, x ≠ 0 ∧ R.HeightNonzero x) ∧ R.SelmerRankBSD ∧
      ¬ Conj.ShaRhoFinite R ∧ ¬ R.BSDRank := by
  let o : ℕ∞ := ((2 * d : ℕ) : ℕ∞)
  have hc := shaWorld_ordChar D d hd o
  have hU : Conj.IMCRhoUpper (shaWorld D d hd o) := le_of_eq hc
  have hL : Conj.IMCRhoLower (shaWorld D d hd o) := le_of_eq (Eq.symm hc)
  have hW : Conj.W2OrdRho (shaWorld D d hd o) := rfl
  have hJ := shaWorld_noJordan D d hd o
  have hS := shaWorld_not_sha D d hd o
  refine ⟨shaWorld D d hd o, rfl, rfl, hU, hL, hW, hJ,
    ⟨(1 : D), one_ne_zero, shaWorld_height D d hd o⟩,
    (selmerRankBSD_iff_noJordan _ hU hL hW).2 hJ, hS, ?_⟩
  intro hB
  exact hS ((bsdRank_iff _ hU hL hW).1 hB).2

/-- **`h_p(P) ≠ 0` alone is not the `p`-adic half.** The `Ш` world with `ord_∞ = d`: both halves
of `[AS-50]`, a nonzero point with `h_p ≠ 0`, but `r_p(ρ) = 2d` and the `(Σ)` half of `[AS-51]`
fails (`ord_p = 2d > d`). So `r_p(ρ) = d` cannot be dropped from `w2OrdRhoLe_iff`. -/
theorem exists_height_not_padicHalf_world (d : ℕ) (hd : 0 < d) :
    ∃ R : RhoData D, R.d = d ∧ R.ordInf = (d : ℕ∞) ∧
      Conj.IMCRhoUpper R ∧ Conj.IMCRhoLower R ∧ (∃ x : R.Pt, x ≠ 0 ∧ R.HeightNonzero x) ∧
      finrank D R.Sel = 2 ∧ ¬ Conj.W2OrdRhoLe R := by
  have hc := shaWorld_ordChar D d hd (d : ℕ∞)
  refine ⟨shaWorld D d hd (d : ℕ∞), rfl, rfl, le_of_eq hc, le_of_eq (Eq.symm hc),
    ⟨(1 : D), one_ne_zero, shaWorld_height D d hd _⟩, ?_, ?_⟩
  · show finrank D (LinearMap.ker (0 : (D × D) →ₗ[D] (D × D))) = 2
    rw [LinearMap.ker_zero, finrank_top, Module.finrank_prod, Module.finrank_self] <;> rfl
  · intro h
    have h' : ((2 * d : ℕ) : ℕ∞) ≤ (d : ℕ∞) := h
    have h'' : 2 * d ≤ d := ENat.natCast_le_natCast.1 h'
    omega

/-- The world without a point: `V = D`, `T = 0`, `Sel = ker T = D`, `Pt = 0` (`Fin 0 → D`),
`ord_∞ = ord_p = d`. -/
def noPointWorld (d : ℕ) (hd : 0 < d) : RhoData D where
  d := d
  d_pos := hd
  V := D
  T := 0
  Sel := LinearMap.ker (0 : D →ₗ[D] D)
  ctrl := LinearEquiv.refl D _
  Pt := Fin 0 → D
  kummer := 0
  kummer_injective := fun a b _ => Subsingleton.elim a b
  ordInf := (d : ℕ∞)
  ordP := (d : ℕ∞)

/-- **`D`-rank one, the point cannot be dropped for `O1_ρ`.** For every `D` and `d` there is a
world with `ord_∞ = ord_p = d`, both halves of `[AS-50]` and `[AS-51]`, in which `Sch^Sel_ρ` and the
Selmer form hold (`noJordan_of_rankOne` needs no point) but `O1_ρ` and the rank form fail. -/
theorem exists_noPoint_world (d : ℕ) (hd : 0 < d) :
    ∃ R : RhoData D, R.d = d ∧ R.ordInf = (d : ℕ∞) ∧
      Conj.IMCRhoUpper R ∧ Conj.IMCRhoLower R ∧ Conj.W2OrdRho R ∧ Conj.SelmerNoJordanRho R ∧
      R.SelmerRankBSD ∧ ¬ Conj.ShaRhoFinite R ∧ ¬ R.BSDRank := by
  have hc : (noPointWorld D d hd).ordChar = (d : ℕ∞) := by
    show ((d * finrank D (primary (0 : D →ₗ[D] D)) : ℕ) : ℕ∞) = _
    rw [finrank_primary_zero_self, mul_one]
  have hU : Conj.IMCRhoUpper (noPointWorld D d hd) := le_of_eq hc
  have hL : Conj.IMCRhoLower (noPointWorld D d hd) := le_of_eq (Eq.symm hc)
  have hW : Conj.W2OrdRho (noPointWorld D d hd) := rfl
  have hJ : Conj.SelmerNoJordanRho (noPointWorld D d hd) := fun v _ => LinearMap.zero_apply v
  have hS : ¬ Conj.ShaRhoFinite (noPointWorld D d hd) := by
    intro h
    obtain ⟨y, hy⟩ := h (⟨(1 : D), LinearMap.mem_ker.2 rfl⟩ : LinearMap.ker (0 : D →ₗ[D] D))
    have h2 : (0 : LinearMap.ker (0 : D →ₗ[D] D)) = ⟨(1 : D), LinearMap.mem_ker.2 rfl⟩ := hy
    have h1 : (0 : D) = 1 := congrArg Subtype.val h2
    exact zero_ne_one h1
  refine ⟨noPointWorld D d hd, rfl, rfl, hU, hL, hW, hJ,
    (selmerRankBSD_iff_noJordan _ hU hL hW).2 hJ, hS, ?_⟩
  intro hB
  exact hS ((bsdRank_iff _ hU hL hW).1 hB).2

end Worlds

/-! ### `ρ = 1`: the specialisation to `E/ℚ` (ticket (iii)) -/

section Curve

open PadicRoute RemainingForm TensorProduct

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℚ}

/-- **The `ρ = 1` instance** (`D = ℚ_p`, `d = 1`) of the abstract data, from L-21's Selmer side,
an Iwasawa module `V` with `T`, the control isomorphism `ι : Sel ≃ ker T`, an order `o` for `L(W,s)`
and the `p`-adic `L`-function `L_p`. -/
noncomputable def ofCurve (S : SelmerSide W p) {V : Type} [AddCommGroup V] [Module ℚ_[p] V]
    [FiniteDimensional ℚ_[p] V] (T : Module.End ℚ_[p] V)
    (ι : S.Sel ≃ₗ[ℚ_[p]] LinearMap.ker T) (o : ℕ∞) (Lp : PowerSeries ℤ_[p]) :
    RhoData ℚ_[p] where
  d := 1
  d_pos := Nat.one_pos
  V := V
  T := T
  Sel := S.Sel
  ctrl := ι
  Pt := ℚ_[p] ⊗[ℤ] W.toAffine.Point
  kummer := S.kummer
  kummer_injective := S.kummer_injective
  ordInf := o
  ordP := Lp.order

variable (S : SelmerSide W p) {V : Type} [AddCommGroup V] [Module ℚ_[p] V]
  [FiniteDimensional ℚ_[p] V] {T : Module.End ℚ_[p] V}

/-- The `ρ`-part rank of the `ρ = 1` instance is `rank W(ℚ)`. -/
theorem ofCurve_mwRank (ι : S.Sel ≃ₗ[ℚ_[p]] LinearMap.ker T) (o : ℕ∞)
    (Lp : PowerSeries ℤ_[p]) : (ofCurve S T ι o Lp).mwRank = BSDTrackA.mwRank W := by
  show 1 * finrank ℚ_[p] (ℚ_[p] ⊗[ℤ] W.toAffine.Point) = _
  rw [one_mul, PadicRoute.finrank_tensor_point]

/-- The abstract `ord char` of the `ρ = 1` instance is `ord_{T=0} char_Λ(X_∞)` of X-08's
`IwasawaInputs` (`order_charSeries` and `finrank (maxGenEigenspace 0) = mult_0 charpoly`). -/
theorem ofCurve_ordChar (ι : S.Sel ≃ₗ[ℚ_[p]] LinearMap.ker T) (o : ℕ∞)
    {charSeries Lp : PowerSeries ℤ_[p]}
    {height : LinearMap.BilinForm ℚ_[p] (ℚ_[p] ⊗[ℤ] W.toAffine.Point)}
    (hI : IwasawaInputs W p T charSeries S.kummer height) :
    (ofCurve S T ι o Lp).ordChar = charSeries.order := by
  show ((1 * finrank ℚ_[p] (primary T) : ℕ) : ℕ∞) = _
  rw [one_mul, PadicRoute.order_charSeries hI, primary_eq_maxGenEigenspace,
    LinearMap.finrank_maxGenEigenspace_eq]

/-- **Ticket (iii): L-21 is the `ρ = 1` case of `bsdRank_iff`.** L-21's
`bsdRank_iff_selmerNoJordan_and_sha` re-derived from the abstract theorem over `D = ℚ_p`. -/
theorem bsdRank_iff_selmerNoJordan_and_sha_of_rho {charSeries Lp : PowerSeries ℤ_[p]}
    {height : LinearMap.BilinForm ℚ_[p] (ℚ_[p] ⊗[ℤ] W.toAffine.Point)}
    (hI : IwasawaInputs W p T charSeries S.kummer height)
    (hIMC : Conj.IMC charSeries Lp) (hW2 : Conj.W2Ord W Lp) :
    BSDTrackA.BSDRank W ↔ Conj.SelmerNoJordan T ∧ Conj.ShaPrimaryFinite W S.kummer := by
  obtain ⟨_, ι, _, _, _⟩ := hI.bockstein
  obtain ⟨f, hf, hL, hord⟩ := hW2
  have hc := ofCurve_ordChar S ι (analyticOrderAt f 1) (Lp := Lp) hI
  have he := PadicRoute.order_eq_of_imc hIMC
  have hEq : (ofCurve S T ι (analyticOrderAt f 1) Lp).ordChar = Lp.order := hc.trans he.symm
  have key := bsdRank_iff (ofCurve S T ι (analyticOrderAt f 1) Lp) (le_of_eq hEq)
    (le_of_eq (Eq.symm hEq)) hord
  have hB : BSDTrackA.BSDRank W ↔ (ofCurve S T ι (analyticOrderAt f 1) Lp).BSDRank := by
    constructor
    · rintro ⟨g, hg, hgL, hgord⟩
      have hfg := PadicRoute.continuation_unique hf hL hg hgL
      show analyticOrderAt f 1 = ((ofCurve S T ι (analyticOrderAt f 1) Lp).mwRank : ℕ∞)
      rw [ofCurve_mwRank, hfg]
      exact hgord
    · intro h
      have h' : analyticOrderAt f 1 =
          ((ofCurve S T ι (analyticOrderAt f 1) Lp).mwRank : ℕ∞) := h
      rw [ofCurve_mwRank] at h'
      exact ⟨f, hf, hL, h'⟩
  exact hB.trans key

/-- **Ticket (iii): the `D`-rank-one theorem at `ρ = 1` is the analytic-rank-one case.** Kato's
divisibility `[AS-11]` (known), the `(Σ)` half `[AS-17]`, `ord_{s=1} L(W,s) = 1` and a nonzero
`x ∈ ℚ_p ⊗ W(ℚ)` give `BSDRank W`, `[AS-14]` and `[AS-28]`. (Within the known range: for analytic
rank one these follow from Gross–Zagier and Kolyvagin; here `[AS-17]` replaces them.) -/
theorem bsdRank_of_rankOne_curve {charSeries Lp : PowerSeries ℤ_[p]}
    {height : LinearMap.BilinForm ℚ_[p] (ℚ_[p] ⊗[ℤ] W.toAffine.Point)}
    (hI : IwasawaInputs W p T charSeries S.kummer height)
    (hK : Conj.KatoDivisibility charSeries Lp) (hLe : Conj.W2OrdLe W Lp) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s)
    (h1 : analyticOrderAt f 1 = 1) {x : ℚ_[p] ⊗[ℤ] W.toAffine.Point} (hx : x ≠ 0) :
    BSDTrackA.BSDRank W ∧ Conj.ShaPrimaryFinite W S.kummer ∧ Conj.SelmerNoJordan T := by
  obtain ⟨_, ι, _, _, _⟩ := hI.bockstein
  have hc := ofCurve_ordChar S ι (analyticOrderAt f 1) (Lp := Lp) hI
  obtain ⟨q, hq⟩ := PadicRoute.order_eq_of_kato hK
  have hU : Conj.IMCRhoUpper (ofCurve S T ι (analyticOrderAt f 1) Lp) := by
    show (ofCurve S T ι (analyticOrderAt f 1) Lp).ordChar ≤ Lp.order
    rw [hc, hq]
    exact le_self_add
  have hLe' : Conj.W2OrdRhoLe (ofCurve S T ι (analyticOrderAt f 1) Lp) :=
    RemainingForm.order_le_of_w2OrdLe hLe hf hL
  have hd : (ofCurve S T ι (analyticOrderAt f 1) Lp).ordInf =
      ((ofCurve S T ι (analyticOrderAt f 1) Lp).d : ℕ∞) := by
    show analyticOrderAt f 1 = ((1 : ℕ) : ℕ∞)
    rw [h1, Nat.cast_one]
  obtain ⟨-, hB, hJ, hS, -, -⟩ :=
    rankOne (ofCurve S T ι (analyticOrderAt f 1) Lp) hU hLe' hd (x := x) hx
  have hB' : analyticOrderAt f 1 =
      ((ofCurve S T ι (analyticOrderAt f 1) Lp).mwRank : ℕ∞) := hB
  rw [ofCurve_mwRank] at hB'
  exact ⟨⟨f, hf, hL, hB'⟩, hS, hJ⟩

end Curve

end BsdExp.RhoPart
