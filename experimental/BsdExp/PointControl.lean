import BsdExp.ConjecturesFine

/-!
# The I-23 worlds T12: point control `[AS-60]` without `Ш` finite or rank parity (L-25)

Campaign L-25 (ticket `bsd-research/review/S-60-tickets.md` §5 (3)), formalising the rational
`Λ`-module model T12 of I-23 (`review/I-23-descent.md` §5, script `trackI/i23/i23_models.py`).

**The model** (I-23 §1–2; `E/ℚ`, `p ≥ 5` good ordinary, `ρ̄` onto, `K` imaginary quadratic with
the Heegner hypothesis, `K_∞/K` anticyclotomic; only the `T`-component, rationally, over a field
`K` standing for `ℚ_p`):
* `M` with nilpotent `TM`: the `T`-part of Howard's torsion module, `X ~ Λ ⊕ M ⊕ M`
  (Howard's structure theorem, recalled from memory);
* `Y` with `TY` and a `Γ`-equivariant surjection `q : M × M → Y`: the `T`-part of the dual of the
  points `E(K_∞) ⊗ ℚ_p/ℤ_p`, `Y = X_tors / Z` with `Z = ker q` the `T`-part of `Ш(E/K_∞)^∨`;
* `s = corank Sel_{p^∞}(E/K) = 1 + 2·#blocks(M)` and `ρ = corank (E(K_∞) ⊗ ℚ_p/ℤ_p)^Γ =
  1 + #blocks(Y)`, where `#blocks = dim coker T` (the `1` is the `Λ` summand, Cornut–Vatsal);
* `r = rank E(K) ≤ ρ`, and `c_n` bounded `⇔ r = ρ` (lemma "point control" of I-23).
`AnticycInputs` bundles these. Its fields are the I-23 lemmas (own work, with the parts recalled
from memory marked there), not formalised theorems about `E`.

Main results:
* `one_le_rank_of_pointControl` — `[AS-60] ⇒ rank E(K) ≥ 1` (I-23: "no world with `c_n` bounded and
  `r = 0`").
* `t12_sha_world` — a world with `[AS-60]` and not `Ш(E/K)[p^∞]` finite: `M = K`, `TM = 0`,
  `Z = M ⊕ M` (square type `(1,1)`), `r = ρ = 1`, `s = 3`.
* `t12_parity_world` — a world with `[AS-60]` and **`rank E(K)` even**: `M` of Jordan type
  `(2,3)`, `Z` of square type `(2,2)` (the shape forced by Cassels–Tate), `Y` of type `(3,2,1)`,
  `r = ρ = 4`, `s = 5`.

**Reading** (S-51 note, F-40 M6): these are *relative non-implications inside the I-23 model*:
the stated inputs, `[AS-60]` and the square type of `Z` hold while the `K`-forms of `[AS-14]` /
`[AS-54]` fail. They do not say that such a curve exists, and the identification of the model with
the true Iwasawa modules is a citation (Howard), as in `BsdExp.Witnesses`.
-/

open Module LinearMap

namespace BsdExp.PointControl

variable {K : Type*} [Field K]

/-- The inputs of the I-23 model (see the module docstring). -/
structure AnticycInputs {M : Type*} [AddCommGroup M] [Module K M] (TM : Module.End K M)
    {Y : Type*} [AddCommGroup Y] [Module K Y] (TY : Module.End K Y)
    (q : M × M →ₗ[K] Y) (r s ρ : ℕ) (c : ℕ → ℕ) : Prop where
  nilpotent : IsNilpotent TM
  q_surj : Function.Surjective q
  q_comm : ∀ x, q (TM.prodMap TM x) = TY (q x)
  sel_corank : s = 1 + 2 * finrank K (M ⧸ range TM)
  point_corank : ρ = 1 + finrank K (Y ⧸ range TY)
  rank_le : r ≤ ρ
  control : Conj.PointControl c ↔ r = ρ

/-- `Z = ker q` is of *square type* `N ⊕ N` (the Cassels–Tate shape of `Ш(E/K_∞)^∨`): it is the
image of an equivariant embedding of `N × N`, `N = K^n` with some endomorphism. -/
def SquareType {M : Type*} [AddCommGroup M] [Module K M] (TM : Module.End K M)
    {Y : Type*} [AddCommGroup Y] [Module K Y] (q : M × M →ₗ[K] Y) : Prop :=
  ∃ (n : ℕ) (TN : Module.End K (Fin n → K)) (j : (Fin n → K) × (Fin n → K) →ₗ[K] M × M),
    Function.Injective j ∧ (∀ x, j (TN.prodMap TN x) = TM.prodMap TM (j x)) ∧
      LinearMap.range j = LinearMap.ker q

/-- **`[AS-60] ⇒ rank E(K) ≥ 1`** in the I-23 model. -/
theorem one_le_rank_of_pointControl {M : Type*} [AddCommGroup M] [Module K M]
    {TM : Module.End K M} {Y : Type*} [AddCommGroup Y] [Module K Y] {TY : Module.End K Y}
    {q : M × M →ₗ[K] Y} {r s ρ : ℕ} {c : ℕ → ℕ} (h : AnticycInputs TM TY q r s ρ c)
    (hc : Conj.PointControl c) : 1 ≤ r := by
  have h1 := h.control.1 hc
  have h2 := h.point_corank
  omega

/-- `dim (X ⧸ range f)` computed by a surjection whose kernel is `range f`. -/
theorem finrank_quot_range_eq {X U : Type*} [AddCommGroup X] [Module K X] [AddCommGroup U]
    [Module K U] (f : Module.End K X) (g : X →ₗ[K] U) (hg : Function.Surjective g)
    (h : LinearMap.ker g = LinearMap.range f) : finrank K (X ⧸ LinearMap.range f) = finrank K U := by
  rw [← h]
  exact (g.quotKerEquivOfSurjective hg).finrank_eq

theorem prodMap_surjective {X U X' U' : Type*} [AddCommGroup X] [Module K X] [AddCommGroup U]
    [Module K U] [AddCommGroup X'] [Module K X'] [AddCommGroup U'] [Module K U']
    {f : X →ₗ[K] U} {g : X' →ₗ[K] U'} (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Function.Surjective (f.prodMap g) := by
  rintro ⟨u, v⟩
  obtain ⟨x, rfl⟩ := hf u
  obtain ⟨y, rfl⟩ := hg v
  exact ⟨(x, y), rfl⟩

/-! ### Jordan blocks of size `2` and `3` -/

/-- The nilpotent Jordan block of size `2`: `e₀ ↦ e₁ ↦ 0`. -/
def sh2 : Module.End K (Fin 2 → K) where
  toFun v := ![0, v 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' a x := by ext i; fin_cases i <;> simp

/-- The nilpotent Jordan block of size `3`: `e₀ ↦ e₁ ↦ e₂ ↦ 0`. -/
def sh3 : Module.End K (Fin 3 → K) where
  toFun v := ![0, v 0, v 1]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' a x := by ext i; fin_cases i <;> simp

theorem sh2_apply (v : Fin 2 → K) : sh2 v = ![0, v 0] := rfl

theorem sh3_apply (v : Fin 3 → K) : sh3 v = ![0, v 0, v 1] := rfl

theorem range_sh2 : LinearMap.range (sh2 : Module.End K (Fin 2 → K)) =
    LinearMap.ker (LinearMap.proj 0 : (Fin 2 → K) →ₗ[K] K) := by
  ext v
  rw [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.proj_apply]
  constructor
  · rintro ⟨w, rfl⟩
    rfl
  · intro h
    refine ⟨![v 1, 0], ?_⟩
    ext i
    fin_cases i
    · exact h.symm
    · rfl

theorem range_sh3 : LinearMap.range (sh3 : Module.End K (Fin 3 → K)) =
    LinearMap.ker (LinearMap.proj 0 : (Fin 3 → K) →ₗ[K] K) := by
  ext v
  rw [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.proj_apply]
  constructor
  · rintro ⟨w, rfl⟩
    rfl
  · intro h
    refine ⟨![v 1, v 2, 0], ?_⟩
    ext i
    fin_cases i
    · exact h.symm
    · rfl
    · rfl

theorem sh2_sq (v : Fin 2 → K) : sh2 (sh2 v) = 0 := by
  ext i; fin_cases i <;> rfl

theorem sh3_cube (v : Fin 3 → K) : sh3 (sh3 (sh3 v)) = 0 := by
  ext i; fin_cases i <;> rfl

/-! ### World A: `[AS-60]` without `Ш(E/K)[p^∞]` finite -/

/-- `M = K`, `TM = 0`, `Y = 0`, `q = 0` (so `Z = M ⊕ M`). -/
theorem t12_sha_inputs :
    AnticycInputs (K := K) (0 : Module.End K K) (0 : Module.End K (Fin 0 → K))
      (0 : K × K →ₗ[K] (Fin 0 → K)) 1 3 1 (fun _ => 0) where
  nilpotent := IsNilpotent.zero
  q_surj y := ⟨0, Subsingleton.elim _ _⟩
  q_comm x := Subsingleton.elim _ _
  sel_corank := by
    rw [LinearMap.range_zero, (Submodule.quotEquivOfEqBot ⊥ rfl).finrank_eq, Module.finrank_self]
  point_corank := by
    have : finrank K ((Fin 0 → K) ⧸ LinearMap.range (0 : Module.End K (Fin 0 → K))) = 0 := by
      have h := Submodule.finrank_quotient_le (LinearMap.range (0 : Module.End K (Fin 0 → K)))
      rw [Module.finrank_fin_fun] at h
      omega
    rw [this]
  rank_le := le_refl 1
  control := ⟨fun _ => rfl, fun _ => ⟨0, fun _ => le_refl 0⟩⟩

theorem t12_sha_square :
    SquareType (0 : Module.End K K) (0 : K × K →ₗ[K] (Fin 0 → K)) := by
  refine ⟨1, 0, (LinearMap.proj 0).prodMap (LinearMap.proj 0), ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [LinearMap.prodMap_apply, LinearMap.proj_apply, Prod.mk.injEq] at h
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · rw [Subsingleton.elim i 0]; exact h.1
    · rw [Subsingleton.elim i 0]; exact h.2
  · intro x
    simp
  · rw [LinearMap.ker_zero, LinearMap.range_eq_top]
    rintro ⟨a, b⟩
    exact ⟨(fun _ => a, fun _ => b), rfl⟩

/-- **World A** (I-23 T12, first line): `[AS-60]` holds, `Z` is of square type, and
`Ш(E/K)[p^∞]` is infinite (`r = 1`, `s = 3`, `t = 2`). -/
theorem t12_sha_world :
    AnticycInputs (K := K) (0 : Module.End K K) (0 : Module.End K (Fin 0 → K))
        (0 : K × K →ₗ[K] (Fin 0 → K)) 1 3 1 (fun _ => 0) ∧
      SquareType (0 : Module.End K K) (0 : K × K →ₗ[K] (Fin 0 → K)) ∧
      Conj.PointControl (fun _ => 0) ∧ ¬ Conj.ShaFiniteK 1 3 :=
  ⟨t12_sha_inputs, t12_sha_square, ⟨0, fun _ => le_refl 0⟩, by
    unfold Conj.ShaFiniteK; omega⟩

/-! ### World B: `[AS-60]` with `rank E(K)` even -/

/-- `M = K² × K³` with Jordan type `(2,3)`. -/
abbrev MB (K : Type*) := (Fin 2 → K) × (Fin 3 → K)

/-- `Y = K³ × K² × K` with Jordan type `(3,2,1)`. -/
abbrev YB (K : Type*) := (Fin 3 → K) × (Fin 2 → K) × K

/-- `TM` of type `(2,3)`. -/
def tmB : Module.End K (MB K) := sh2.prodMap sh3

/-- `TY` of type `(3,2,1)`. -/
def tyB : Module.End K (YB K) := sh3.prodMap (sh2.prodMap 0)

/-- `q((a₁,b₁),(a₂,b₂)) = (b₁, a₂, b₂ 0)`: its kernel is `Z = A₁ ⊕ T·B₂ ≅ (2) ⊕ (2)`. -/
def qB : MB K × MB K →ₗ[K] YB K :=
  ((LinearMap.snd K _ _).comp (LinearMap.fst K _ _)).prod
    (((LinearMap.fst K _ _).comp (LinearMap.snd K _ _)).prod
      ((LinearMap.proj 0).comp ((LinearMap.snd K _ _).comp (LinearMap.snd K _ _))))

theorem qB_apply (x : MB K × MB K) : qB x = (x.1.2, x.2.1, x.2.2 0) := rfl

/-- `#blocks(M) = 2`. -/
theorem finrank_quot_tmB : finrank K (MB K ⧸ LinearMap.range (tmB (K := K))) = 2 := by
  have hr : LinearMap.range (tmB (K := K)) =
      LinearMap.ker ((LinearMap.proj 0 : (Fin 2 → K) →ₗ[K] K).prodMap
        (LinearMap.proj 0 : (Fin 3 → K) →ₗ[K] K)) := by
    rw [tmB, LinearMap.range_prodMap, LinearMap.ker_prodMap, range_sh2, range_sh3]
  rw [finrank_quot_range_eq _ _ (prodMap_surjective
      (LinearMap.proj_surjective 0) (LinearMap.proj_surjective 0)) hr.symm]
  simp

/-- `#blocks(Y) = 3`. -/
theorem finrank_quot_tyB : finrank K (YB K ⧸ LinearMap.range (tyB (K := K))) = 3 := by
  have hr : LinearMap.range (tyB (K := K)) =
      LinearMap.ker ((LinearMap.proj 0 : (Fin 3 → K) →ₗ[K] K).prodMap
        ((LinearMap.proj 0 : (Fin 2 → K) →ₗ[K] K).prodMap LinearMap.id)) := by
    rw [tyB, LinearMap.range_prodMap, LinearMap.range_prodMap, LinearMap.ker_prodMap,
      LinearMap.ker_prodMap, range_sh2, range_sh3, LinearMap.range_zero, LinearMap.ker_id]
  rw [finrank_quot_range_eq _ _ (prodMap_surjective
      (LinearMap.proj_surjective 0) (prodMap_surjective
        (LinearMap.proj_surjective 0) Function.surjective_id)) hr.symm]
  simp

theorem t12_parity_inputs :
    AnticycInputs (tmB (K := K)) tyB qB 4 5 4 (fun _ => 0) where
  nilpotent := by
    refine ⟨3, LinearMap.ext fun x => ?_⟩
    obtain ⟨a, b⟩ := x
    refine Prod.ext ?_ ?_
    · ext i; fin_cases i <;> rfl
    · ext i; fin_cases i <;> rfl
  q_surj y := by
    obtain ⟨b, a, z⟩ := y
    exact ⟨((0, b), (a, ![z, 0, 0])), rfl⟩
  q_comm x := by
    obtain ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ := x
    rfl
  sel_corank := by rw [finrank_quot_tmB]
  point_corank := by rw [finrank_quot_tyB]
  rank_le := le_refl 4
  control := ⟨fun _ => rfl, fun _ => ⟨0, fun _ => le_refl 0⟩⟩

/-- The embedding `N × N → M × M`, `N = K²` of type `(2)`:
`(n₁, n₂) ↦ ((n₁, 0), (0, (0, n₂ 0, n₂ 1)))`. -/
def jB : (Fin 2 → K) × (Fin 2 → K) →ₗ[K] MB K × MB K where
  toFun n := ((n.1, 0), (0, ![0, n.2 0, n.2 1]))
  map_add' x y := by
    refine Prod.ext (Prod.ext rfl ?_) (Prod.ext ?_ ?_)
    · simp
    · simp
    · ext i; fin_cases i <;> simp
  map_smul' a x := by
    refine Prod.ext (Prod.ext rfl ?_) (Prod.ext ?_ ?_)
    · simp
    · simp
    · ext i; fin_cases i <;> simp

theorem t12_parity_square : SquareType (tmB (K := K)) qB := by
  refine ⟨2, sh2, jB, ?_, ?_, ?_⟩
  · rintro ⟨n₁, n₂⟩ ⟨n₁', n₂'⟩ h
    have h1 : n₁ = n₁' := congrArg (fun x : MB K × MB K => x.1.1) h
    have h2 := congrArg (fun x : MB K × MB K => x.2.2) h
    simp only [jB, LinearMap.coe_mk, AddHom.coe_mk] at h2
    refine Prod.ext h1 (funext fun i => ?_)
    fin_cases i
    · exact congrFun h2 1
    · exact congrFun h2 2
  · rintro ⟨n₁, n₂⟩
    refine Prod.ext (Prod.ext rfl ?_) (Prod.ext ?_ ?_)
    · show (0 : Fin 3 → K) = sh3 0
      rw [map_zero]
    · show (0 : Fin 2 → K) = sh2 0
      rw [map_zero]
    · show ![0, sh2 n₂ 0, sh2 n₂ 1] = sh3 ![0, n₂ 0, n₂ 1]
      ext i; fin_cases i <;> rfl
  · ext ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩
    rw [LinearMap.mem_range, LinearMap.mem_ker, qB_apply]
    constructor
    · rintro ⟨⟨n₁, n₂⟩, h⟩
      simp only [jB, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq] at h
      obtain ⟨⟨-, hb₁⟩, ⟨ha₂, hb₂⟩⟩ := h
      rw [← hb₁, ← ha₂, ← hb₂]
      rfl
    · intro h
      simp only [Prod.mk_eq_zero] at h
      obtain ⟨hb₁, ha₂, hb₂⟩ := h
      refine ⟨(a₁, ![b₂ 1, b₂ 2]), ?_⟩
      refine Prod.ext (Prod.ext rfl hb₁.symm) (Prod.ext ha₂.symm ?_)
      show ![0, b₂ 1, b₂ 2] = b₂
      ext i
      fin_cases i
      · exact hb₂.symm
      · rfl
      · rfl

/-- **World B** (I-23 T12, second line): `[AS-60]` holds, `Z` is of square type `(2,2)`, and
`rank E(K) = 4` is even, so the rank parity over `K` fails (`r = ρ = 4`, `s = 5`, `t = 1`; `Ш(E/K)`
is infinite too). -/
theorem t12_parity_world :
    AnticycInputs (tmB (K := K)) tyB qB 4 5 4 (fun _ => 0) ∧ SquareType (tmB (K := K)) qB ∧
      Conj.PointControl (fun _ => 0) ∧ ¬ Conj.RankParityK 4 ∧ ¬ Conj.ShaFiniteK 4 5 :=
  ⟨t12_parity_inputs, t12_parity_square, ⟨0, fun _ => le_refl 0⟩,
    by unfold Conj.RankParityK; decide, by unfold Conj.ShaFiniteK; omega⟩

end BsdExp.PointControl
