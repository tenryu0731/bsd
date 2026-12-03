import Mathlib
import BSDTrackA.HeightLinAlg

/-!
# The four bits as linear algebra, and the finite model of the mediation lemma (L-26)

Assumption-free lemmas from the campaigns A-62 and B-54 (ticket `bsd-research/review/S-63-tickets.md`
§2, log `bsd-research/log/L.md` `L120`–). Everything here is **abstract linear algebra over a
field**; nothing is a statement about a curve, a height or an `L`-function. The dictionary to the
arithmetic objects is on paper (A-62 §1, B-54).

**Dictionary (A-62, X-17, A-36).** `K` stands for `ℚ_p`, `ι` indexes a basis of `W = E(ℚ) ⊗ ℚ_p`
(or of the whole Selmer space `S`), `ℓ = λ` is `loc_p` (the logarithm), `h` the symmetric
cyclotomic height (the first Bockstein), and in `G`-coordinates the height for the splitting `c` is
`h = X - ℓ cᵀ` (`X` the `G_m`-part of `log_G`, `c = κ ℓ` in the ordinary case).
The two ledger bits of the X-17 split (`BsdExp.Conj.LeopoldtG` `[AS-32]`,
`BsdExp.Conj.UnitRootTransverse` `[AS-33]`) become statements about the left radical
`rad h = {b | bᵀ h = 0}` and `ker ℓ`:

1. **`AS-32` type** `rad h ∩ ker ℓ = 0` (`RadInfKer`): `linearIndependent_iff_radInfKer`
   (for every `c`; so the `AS-32` type does not depend on the splitting, `radInfKer_sub_iff`).
2. **`AS-33` type** `rad h ⊆ ker ℓ` (`RadLeKer`): `not_mem_span_iff_radLeKer`; equivalently
   `ℓ ∈ Im h` (`radLeKer_iff_exists_mulVec_eq`).
3. **Both** `⇔ rad h = 0 ⇔ det h ≠ 0` (`radInfKer_and_radLeKer_iff`, `det_ne_zero_iff_radical`);
   this recovers `HeightLinAlg.det_ne_zero_iff`.
4. The same in the `G`-coordinates of A-62 (`X = H + κ ℓℓᵀ`, `u = (1, κ ℓ)`):
   `gcoord_linearIndependent_iff`, `gcoord_not_mem_span_iff`.

A-62 applies 1–3 to the Selmer space (`AS-58 ⇔ AS-32^Sel`, `AS-28 ⇔ AS-32^Sel ∧ AS-33^Sel`); the
identification of `AS-58` with `RadInfKer` on `S` goes through the module model of A-61/A-62 §1
(on paper; the module side of A-61 is `BsdB.FineSelmerCore`).

**Lemma SS (A-62 §4, the supersingular case).** If `X` is symmetric with entries in `K`, `ℓ` has
entries in `K` and `κ ∈ L` is not in (the image of) `K`, then `rad (X - κ ℓℓᵀ) ⊆ ker ℓ` over `L`
(`dotProduct_eq_zero_of_mulVec_eq_zero`, `radLeKer_of_not_mem_range`): the `AS-33` type holds
automatically (`unitRootTransverse_of_not_mem_range`).

**The finite model of B-54 (a).** Over `F = 𝔽₃`, the short exact sequence of nilpotent operators
`0 → (1) → (3,1) → (2,1) → 0` (Jordan types) has dimensions `1, 4, 3` (additive) and numbers of
Jordan blocks `dim ker N = 1, 2, 2` (not additive): `jordanCount_not_additive`. Length is additive
on every short exact sequence (`length_additive`, Mathlib's `Module.length_eq_add_of_exact`); so the
order invariants that are additive in exact sequences do not read the block count `s` (B-54: the
count-type orders need torsion coefficients).

**Lemma NR (B-55 §2, added at the request of S-64).** For a non-reduced coefficient ring
`F[ε]/(ε^m)` and `N_A = N_0 + ε N_1 + …` in the normal form `N_0 = diag(I, 0)`:
`ord_ε det N_A ≥ g = dim ker N_0`, with equality iff the compression `ker N_0 → coker N_0` is
invertible (`lemmaNR`). The `ε`-order is again additive (a determinant), so it reads the block
count only under a transversality condition.
-/

open Matrix Module

namespace BSDTrackA.FourBits

/-! ## 1. The two bits as radical conditions (A-62) -/

section Radical

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

/-- **The `AS-32` type** `rad h ∩ ker ℓ = 0`, with `rad h` the left radical `{b | bᵀ h = 0}`
(for symmetric `h` it is the radical, `vecMul_eq_mulVec_of_symm`). -/
def RadInfKer (h : Matrix ι ι K) (ℓ : ι → K) : Prop :=
  ∀ b : ι → K, b ᵥ* h = 0 → b ⬝ᵥ ℓ = 0 → b = 0

/-- **The `AS-33` type** `rad h ⊆ ker ℓ`. -/
def RadLeKer (h : Matrix ι ι K) (ℓ : ι → K) : Prop :=
  ∀ b : ι → K, b ᵥ* h = 0 → b ⬝ᵥ ℓ = 0

omit [Fintype ι] in
/-- For a symmetric matrix the left and right radicals agree. -/
theorem vecMul_eq_mulVec_of_symm [Fintype ι] {h : Matrix ι ι K} (hh : hᵀ = h) (b : ι → K) :
    b ᵥ* h = h *ᵥ b := by
  conv_lhs => rw [← hh]
  exact vecMul_transpose h b

/-- A linear combination of the vectors `(ℓ_i, X_i)`, in coordinates. -/
theorem sum_smul_pair (g ℓ : ι → K) (X : Matrix ι ι K) :
    ∑ i, g i • (ℓ i, X i) = (g ⬝ᵥ ℓ, g ᵥ* X) := by
  refine Prod.ext ?_ ?_
  · simp [Prod.fst_sum, dotProduct]
  · funext j
    simp [Prod.snd_sum, Finset.sum_apply, vecMul, dotProduct]

theorem vecMul_sub_vecMulVec (b ℓ c : ι → K) (X : Matrix ι ι K) :
    b ᵥ* (X - vecMulVec ℓ c) = b ᵥ* X - (b ⬝ᵥ ℓ) • c := by
  rw [vecMul_sub, vecMul_vecMulVec]

/-- **Leopoldt_G is the `AS-32` type** (any splitting `c`): the `(ℓ_i, X_i)` are independent iff
`rad (X - ℓ cᵀ) ∩ ker ℓ = 0`. -/
theorem linearIndependent_iff_radInfKer (ℓ c : ι → K) (X : Matrix ι ι K) :
    LinearIndependent K (fun i => (ℓ i, X i)) ↔ RadInfKer (X - vecMulVec ℓ c) ℓ := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro H b hb hbl
    have hX : b ᵥ* X = 0 := by
      rw [vecMul_sub_vecMulVec, hbl, zero_smul, sub_zero] at hb
      exact hb
    funext i
    refine H b ?_ i
    rw [sum_smul_pair, hbl, hX]
    rfl
  · intro H g hg i
    rw [sum_smul_pair] at hg
    have h1 : g ⬝ᵥ ℓ = 0 := congrArg Prod.fst hg
    have h2 : g ᵥ* X = 0 := congrArg Prod.snd hg
    have := H g (by rw [vecMul_sub_vecMulVec, h1, h2, zero_smul, sub_zero]) h1
    rw [this]
    rfl

/-- The `AS-32` type does not depend on the splitting: `rad (X - ℓ cᵀ) ∩ ker ℓ = rad X ∩ ker ℓ`. -/
theorem radInfKer_sub_iff (ℓ c : ι → K) (X : Matrix ι ι K) :
    RadInfKer (X - vecMulVec ℓ c) ℓ ↔ RadInfKer X ℓ := by
  rw [← linearIndependent_iff_radInfKer, linearIndependent_iff_radInfKer ℓ 0, vecMulVec_zero,
    sub_zero]

/-- **The unit-root bit is the `AS-33` type**: `(1, c)` is not in the span of the `(ℓ_i, X_i)` iff
`rad (X - ℓ cᵀ) ⊆ ker ℓ`. -/
theorem not_mem_span_iff_radLeKer (ℓ c : ι → K) (X : Matrix ι ι K) :
    ((1 : K), c) ∉ Submodule.span K (Set.range fun i => (ℓ i, X i)) ↔
      RadLeKer (X - vecMulVec ℓ c) ℓ := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · intro H b hb
    by_contra hbl
    apply H
    have hX : b ᵥ* X = (b ⬝ᵥ ℓ) • c := by
      rw [vecMul_sub_vecMulVec, sub_eq_zero] at hb
      exact hb
    refine ⟨(b ⬝ᵥ ℓ)⁻¹ • b, ?_⟩
    rw [sum_smul_pair]
    refine Prod.ext ?_ ?_
    · simp only [smul_dotProduct, smul_eq_mul]
      exact inv_mul_cancel₀ hbl
    · simp only [smul_vecMul, hX, smul_smul, inv_mul_cancel₀ hbl, one_smul]
  · rintro H ⟨g, hg⟩
    rw [sum_smul_pair] at hg
    have h1 : g ⬝ᵥ ℓ = 1 := congrArg Prod.fst hg
    have h2 : g ᵥ* X = c := congrArg Prod.snd hg
    have := H g (by rw [vecMul_sub_vecMulVec, h1, h2, one_smul, sub_self])
    rw [h1] at this
    exact one_ne_zero this

/-- **Both bits `⇔ rad h = 0`.** -/
theorem radInfKer_and_radLeKer_iff (h : Matrix ι ι K) (ℓ : ι → K) :
    RadInfKer h ℓ ∧ RadLeKer h ℓ ↔ ∀ b : ι → K, b ᵥ* h = 0 → b = 0 := by
  constructor
  · rintro ⟨h1, h2⟩ b hb
    exact h1 b hb (h2 b hb)
  · intro H
    refine ⟨fun b hb _ => H b hb, fun b hb => ?_⟩
    rw [H b hb, zero_dotProduct]

/-- `rad h = 0 ⇔ det h ≠ 0`. -/
theorem det_ne_zero_iff_vecMul [DecidableEq ι] (h : Matrix ι ι K) :
    h.det ≠ 0 ↔ ∀ b : ι → K, b ᵥ* h = 0 → b = 0 := by
  rw [Ne, ← exists_vecMul_eq_zero_iff]
  constructor
  · intro H b hb
    by_contra hne
    exact H ⟨b, hne, hb⟩
  · rintro H ⟨b, hne, hb⟩
    exact hne (H b hb)

/-- **Schneider in radical form**: `det (X - ℓ cᵀ) ≠ 0` iff both radical conditions hold. Together
with `HeightLinAlg.det_ne_zero_iff` this is the X-17 split read as `rad h ∩ ker ℓ = 0` and
`rad h ⊆ ker ℓ`. -/
theorem det_ne_zero_iff_radical [DecidableEq ι] (ℓ c : ι → K) (X : Matrix ι ι K) :
    (X - vecMulVec ℓ c).det ≠ 0 ↔
      RadInfKer (X - vecMulVec ℓ c) ℓ ∧ RadLeKer (X - vecMulVec ℓ c) ℓ := by
  rw [BSDTrackA.HeightLinAlg.det_ne_zero_iff, linearIndependent_iff_radInfKer ℓ c,
    not_mem_span_iff_radLeKer]

/-- **The `AS-33` type is `ℓ ∈ Im h`** (no symmetry needed for the left radical; for symmetric `h`
it is `rad h ⊆ ker ℓ ⇔ ℓ ∈ Im h`). -/
theorem radLeKer_iff_exists_mulVec_eq [DecidableEq ι] (h : Matrix ι ι K) (ℓ : ι → K) :
    RadLeKer h ℓ ↔ ∃ w : ι → K, h *ᵥ w = ℓ := by
  constructor
  · intro H
    by_contra hne
    have hmem : ℓ ∉ LinearMap.range h.mulVecLin := by
      rintro ⟨w, hw⟩
      exact hne ⟨w, hw⟩
    obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hmem inferInstance
    set b : ι → K := fun i => f (Pi.single i 1) with hb_def
    have hfb : ∀ y : ι → K, f y = b ⬝ᵥ y := by
      intro y
      have hy : y = ∑ i, y i • Pi.single i (1 : K) := by
        funext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy]
      simp [map_sum, map_smul, dotProduct, hb_def, mul_comm]
    have hzero : ∀ y ∈ LinearMap.range h.mulVecLin, f y = 0 := by
      intro y hy
      have : f y ∈ (LinearMap.range h.mulVecLin).map f := Submodule.mem_map_of_mem hy
      rw [hmap] at this
      exact (Submodule.mem_bot K).1 this
    have hbh : b ᵥ* h = 0 := by
      funext j
      have hcol : h *ᵥ Pi.single j 1 ∈ LinearMap.range h.mulVecLin := ⟨_, rfl⟩
      have := hzero _ hcol
      rw [hfb, dotProduct_mulVec] at this
      simpa [dotProduct_single] using this
    exact hf (by rw [hfb]; exact H b hbh)
  · rintro ⟨w, rfl⟩ b hb
    rw [dotProduct_mulVec, hb, zero_dotProduct]

/-! ### `G`-coordinates (A-62 §1): `X = H + κ ℓℓᵀ`, `u = (1, κ ℓ)` -/

omit [Fintype ι] in
/-- In `G`-coordinates the height of the splitting `κ ℓ` is `H`. -/
theorem gcoord_sub (ℓ : ι → K) (H : Matrix ι ι K) (κ : K) :
    (H + κ • vecMulVec ℓ ℓ) - vecMulVec ℓ (κ • ℓ) = H := by
  rw [BSDTrackA.HeightLinAlg.vecMulVec_smul_right, add_sub_cancel_right]

/-- **`AS-32` in `G`-coordinates**: `rank [ℓ | X] = r ⇔ rad H ∩ ker ℓ = 0` (any `κ`). -/
theorem gcoord_linearIndependent_iff (ℓ : ι → K) (H : Matrix ι ι K) (κ : K) :
    LinearIndependent K (fun i => (ℓ i, (H + κ • vecMulVec ℓ ℓ) i)) ↔ RadInfKer H ℓ := by
  rw [linearIndependent_iff_radInfKer ℓ (κ • ℓ), gcoord_sub]

/-- **`AS-33` in `G`-coordinates**: `u = (1, κ ℓ) ∉` row space `⇔ rad H ⊆ ker ℓ`. -/
theorem gcoord_not_mem_span_iff (ℓ : ι → K) (H : Matrix ι ι K) (κ : K) :
    ((1 : K), κ • ℓ) ∉ Submodule.span K (Set.range fun i => (ℓ i, (H + κ • vecMulVec ℓ ℓ) i)) ↔
      RadLeKer H ℓ := by
  rw [not_mem_span_iff_radLeKer, gcoord_sub]

end Radical

/-! ## 2. Lemma SS: a slope outside the field of definition (A-62 §4) -/

section SS

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {ι : Type*} [Fintype ι]

/-- **Lemma SS.** `X` symmetric over `K`, `ℓ` over `K`, `κ ∈ L` not in `K`: every `w` over `L`
with `(X - κ ℓℓᵀ) w = 0` satisfies `ℓ(w) = 0`. (If `ℓ(w) ≠ 0`, `X y = ℓ` is solvable over `L`,
hence over `K` by `radLeKer_iff_exists_mulVec_eq`; then `ℓ(w) = κ ℓ(w) · ℓ(y)` puts `κ` in `K`.) -/
theorem dotProduct_eq_zero_of_mulVec_eq_zero [DecidableEq ι] (X : Matrix ι ι K) (hX : Xᵀ = X)
    (ℓ : ι → K) {κ : L} (hκ : κ ∉ Set.range (algebraMap K L)) {w : ι → L}
    (hw : (X.map (algebraMap K L) -
      κ • vecMulVec (algebraMap K L ∘ ℓ) (algebraMap K L ∘ ℓ)) *ᵥ w = 0) :
    (algebraMap K L ∘ ℓ) ⬝ᵥ w = 0 := by
  set f := algebraMap K L with hf_def
  set ℓ' : ι → L := f ∘ ℓ with hℓ'
  set X' : Matrix ι ι L := X.map f with hX'
  by_contra ht
  set t := ℓ' ⬝ᵥ w with ht_def
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    exact hκ ⟨0, map_zero f⟩
  -- `X' w = (κ t) ℓ'`
  have hXw : X' *ᵥ w = (κ * t) • ℓ' := by
    have := hw
    rw [sub_mulVec, smul_mulVec, vecMulVec_mulVec, sub_eq_zero] at this
    rw [this]
    funext i
    simp [mul_comm, mul_left_comm, t]
  have hs : κ * t ≠ 0 := mul_ne_zero hκ0 ht
  -- `X y = ℓ` is solvable over `K`
  have hrad : RadLeKer X ℓ := by
    intro b hb
    have hb' : (f ∘ b) ᵥ* X' = 0 := by
      funext j
      have := congrArg f (congrFun hb j)
      rw [RingHom.map_vecMul] at this
      simpa using this
    have : f (b ⬝ᵥ ℓ) = 0 := by
      rw [RingHom.map_dotProduct]
      have e : (f ∘ b) ⬝ᵥ ((κ * t)⁻¹ • (X' *ᵥ w)) = 0 := by
        rw [dotProduct_smul, dotProduct_mulVec, hb', zero_dotProduct, smul_zero]
      rw [hXw, smul_smul, inv_mul_cancel₀ hs, one_smul] at e
      exact e
    exact (map_eq_zero_iff f f.injective).1 this
  obtain ⟨y, hy⟩ := (radLeKer_iff_exists_mulVec_eq X ℓ).1 hrad
  -- `t = κ t · ℓ(y)`
  have hℓ'y : ℓ' = X' *ᵥ (f ∘ y) := by
    funext i
    rw [← RingHom.map_mulVec, hy]
    rfl
  have hX'sym : X'ᵀ = X' := by
    rw [hX', ← transpose_map, hX]
  have key : t = (κ * t) * f (ℓ ⬝ᵥ y) := by
    calc t = ℓ' ⬝ᵥ w := rfl
      _ = (X' *ᵥ (f ∘ y)) ⬝ᵥ w := by rw [← hℓ'y]
      _ = (f ∘ y) ⬝ᵥ (X' *ᵥ w) := by
          rw [dotProduct_comm, dotProduct_mulVec, ← vecMul_eq_mulVec_of_symm hX'sym w]
          exact dotProduct_comm _ _
      _ = (κ * t) * (ℓ' ⬝ᵥ (f ∘ y)) := by
          rw [hXw, dotProduct_smul, smul_eq_mul, dotProduct_comm]
      _ = (κ * t) * f (ℓ ⬝ᵥ y) := by rw [RingHom.map_dotProduct]
  have hone : κ * f (ℓ ⬝ᵥ y) = 1 := by
    have : t * (κ * f (ℓ ⬝ᵥ y)) = t * 1 := by
      rw [mul_one]
      calc t * (κ * f (ℓ ⬝ᵥ y)) = (κ * t) * f (ℓ ⬝ᵥ y) := by ring
        _ = t := key.symm
    exact mul_left_cancel₀ ht this
  apply hκ
  refine ⟨(ℓ ⬝ᵥ y)⁻¹, ?_⟩
  rw [map_inv₀]
  exact (eq_inv_of_mul_eq_one_left hone).symm

/-- **Lemma SS, radical form**: the `AS-33` type holds automatically for `h = X - κ ℓℓᵀ`. -/
theorem radLeKer_of_not_mem_range [DecidableEq ι] (X : Matrix ι ι K) (hX : Xᵀ = X) (ℓ : ι → K)
    {κ : L} (hκ : κ ∉ Set.range (algebraMap K L)) :
    RadLeKer (X.map (algebraMap K L) -
      κ • vecMulVec (algebraMap K L ∘ ℓ) (algebraMap K L ∘ ℓ)) (algebraMap K L ∘ ℓ) := by
  intro b hb
  have hsym : (X.map (algebraMap K L) -
      κ • vecMulVec (algebraMap K L ∘ ℓ) (algebraMap K L ∘ ℓ))ᵀ =
      X.map (algebraMap K L) - κ • vecMulVec (algebraMap K L ∘ ℓ) (algebraMap K L ∘ ℓ) := by
    rw [transpose_sub, transpose_smul, transpose_vecMulVec, ← transpose_map, hX]
  rw [vecMul_eq_mulVec_of_symm hsym] at hb
  rw [dotProduct_comm]
  exact dotProduct_eq_zero_of_mulVec_eq_zero X hX ℓ hκ hb

/-- **The unit-root bit is automatic for a slope outside `K`** (A-62 §4, the supersingular case of
A-40): in `G`-coordinates `X_G = X` (over `K`) and `u = (1, κ ℓ)` with `κ ∉ K`, the vector `u` is
not in the `L`-span of the `(ℓ_i, X_i)`. -/
theorem unitRootTransverse_of_not_mem_range [DecidableEq ι] (X : Matrix ι ι K) (hX : Xᵀ = X)
    (ℓ : ι → K) {κ : L} (hκ : κ ∉ Set.range (algebraMap K L)) :
    ((1 : L), κ • (algebraMap K L ∘ ℓ)) ∉ Submodule.span L
      (Set.range fun i => ((algebraMap K L ∘ ℓ) i, X.map (algebraMap K L) i)) := by
  rw [not_mem_span_iff_radLeKer, BSDTrackA.HeightLinAlg.vecMulVec_smul_right]
  exact radLeKer_of_not_mem_range X hX ℓ hκ

end SS

/-! ## 3. The finite model of B-54 (a): block count is not additive -/

section Jordan

variable {F : Type*} [Field F] {n : Type*} [Fintype n] [DecidableEq n]

/-- The number of Jordan blocks of a nilpotent operator `N` (`dim ker N`). -/
noncomputable def jordanCount (N : Matrix n n F) : ℕ :=
  finrank F (LinearMap.ker N.mulVecLin)

/-- **Length is additive** in short exact sequences (Mathlib's `Module.length_eq_add_of_exact`,
restated). -/
theorem length_additive {R M N P : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [AddCommGroup P] [Module R P] (f : N →ₗ[R] M) (g : M →ₗ[R] P)
    (hf : Function.Injective f) (hg : Function.Surjective g) (H : Function.Exact f g) :
    Module.length R M = Module.length R N + Module.length R P :=
  Module.length_eq_add_of_exact f g hf hg H

/-- Over a finite field the block count is read off the number of solutions of `N v = 0`. -/
theorem card_ker_eq_pow [Fintype F] (N : Matrix n n F) [DecidableEq F] :
    Fintype.card {v : n → F // N *ᵥ v = 0} = Fintype.card F ^ jordanCount N := by
  classical
  rw [jordanCount, ← Module.card_eq_pow_finrank]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun v => by simp [LinearMap.mem_ker])

/-- The Jordan type `(1)`. -/
def NA : Matrix (Fin 1) (Fin 1) (ZMod 3) := 0
/-- The Jordan type `(3,1)`: `e₀ ← e₁ ← e₂`, `e₃`. -/
def NB : Matrix (Fin 4) (Fin 4) (ZMod 3) := !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0]
/-- The Jordan type `(2,1)`: `f₀ ← f₁`, `f₂`. -/
def NC : Matrix (Fin 3) (Fin 3) (ZMod 3) := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
/-- The inclusion of the bottom `e₀` of the long block. -/
def IA : Matrix (Fin 4) (Fin 1) (ZMod 3) := !![1; 0; 0; 0]
/-- The quotient by `⟨e₀⟩`: `e₁, e₂, e₃ ↦ f₀, f₁, f₂`. -/
def QC : Matrix (Fin 3) (Fin 4) (ZMod 3) := !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

theorem card_ker_NA : Fintype.card {v : Fin 1 → ZMod 3 // NA *ᵥ v = 0} = 3 := by decide
theorem card_ker_NB : Fintype.card {v : Fin 4 → ZMod 3 // NB *ᵥ v = 0} = 9 := by decide
theorem card_ker_NC : Fintype.card {v : Fin 3 → ZMod 3 // NC *ᵥ v = 0} = 9 := by decide

theorem jordanCount_of_card {m : ℕ} {k : ℕ} (N : Matrix (Fin m) (Fin m) (ZMod 3))
    (h : Fintype.card {v : Fin m → ZMod 3 // N *ᵥ v = 0} = 3 ^ k) : jordanCount N = k := by
  rw [card_ker_eq_pow, ZMod.card] at h
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) h

theorem jordanCount_NA : jordanCount NA = 1 := jordanCount_of_card NA (by rw [card_ker_NA]; rfl)
theorem jordanCount_NB : jordanCount NB = 2 := jordanCount_of_card NB (by rw [card_ker_NB]; rfl)
theorem jordanCount_NC : jordanCount NC = 2 := jordanCount_of_card NC (by rw [card_ker_NC]; rfl)

/-- **B-54 (a), the finite model.** `0 → (1) → (3,1) → (2,1) → 0` over `𝔽₃`: the maps are
`N`-equivariant, the sequence is exact, the dimensions `1 + 3 = 4` add up, and the block counts
`1 + 2 ≠ 2` do not. -/
theorem jordanCount_not_additive :
    NB * IA = IA * NA ∧ QC * NB = NC * QC ∧
    Function.Injective IA.mulVecLin ∧ Function.Surjective QC.mulVecLin ∧
    Function.Exact IA.mulVecLin QC.mulVecLin ∧
    finrank (ZMod 3) (Fin 4 → ZMod 3) =
      finrank (ZMod 3) (Fin 1 → ZMod 3) + finrank (ZMod 3) (Fin 3 → ZMod 3) ∧
    jordanCount NB ≠ jordanCount NA + jordanCount NC := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, by simp, ?_⟩
  · intro x y hxy
    have := congrFun hxy 0
    funext i
    fin_cases i
    simpa [IA, mulVec, dotProduct] using this
  · intro z
    refine ⟨![0, z 0, z 1, z 2], ?_⟩
    funext i
    fin_cases i <;> simp [QC, mulVec, dotProduct, Fin.sum_univ_four]
  · intro y
    show QC *ᵥ y = 0 ↔ ∃ x, IA *ᵥ x = y
    constructor
    · intro hy
      refine ⟨![y 0], ?_⟩
      have h1 := congrFun hy 0
      have h2 := congrFun hy 1
      have h3 := congrFun hy 2
      simp [QC, mulVec, dotProduct, Fin.sum_univ_four] at h1 h2 h3
      funext i
      fin_cases i <;> simp [IA, mulVec, dotProduct, h1, h2, h3]
    · rintro ⟨x, rfl⟩
      funext i
      fin_cases i <;> simp [QC, IA, mulVec, dotProduct, Fin.sum_univ_four]
  · rw [jordanCount_NA, jordanCount_NB, jordanCount_NC]
    decide

end Jordan

/-! ## 4. Lemma NR: the `ε`-order of a non-reduced determinant (B-55 §2)

`A = F[ε]/(ε^m)`, `N_A = N_0 + ε N_1 + …` with `g = dim ker N_0`. Lifting the coefficients to
`F[ε]` (here `F[X]`, `ε = X`) and bringing `N_0` to `diag(I, 0)` by constant invertible matrices
(which changes `det N_A` by a unit of `F`), `N_A` has the block form
`[[1 + εA, εB], [εC, εD]]`, the compression `ker N_0 → coker N_0` being `D(0)`. Then
`det N_A = ε^g · Q` with `Q(0) = det D(0)` (`det_fromBlocks_eps`, `eval_det_compressed`): so
`ord_ε det N_A ≥ g`, with equality iff the compression is invertible (`lemmaNR`). The order is
multiplicative-additive (determinant), so it equals the block count `g` only under this
transversality. -/

section NR

open Polynomial

variable {F : Type*} [Field F] {k g : Type*} [Fintype k] [DecidableEq k] [Fintype g]
  [DecidableEq g]

/-- Factor `ε` out of the last `g` rows. -/
theorem fromBlocks_eps_eq (A : Matrix k k F[X]) (B : Matrix k g F[X]) (C : Matrix g k F[X])
    (D : Matrix g g F[X]) :
    fromBlocks (1 + (X : F[X]) • A) ((X : F[X]) • B) ((X : F[X]) • C) ((X : F[X]) • D) =
      fromBlocks 1 0 0 ((X : F[X]) • (1 : Matrix g g F[X])) *
        fromBlocks (1 + (X : F[X]) • A) ((X : F[X]) • B) C D := by
  rw [fromBlocks_multiply]
  simp

/-- `det N_A = ε^g · det [[1 + εA, εB], [C, D]]`. -/
theorem det_fromBlocks_eps (A : Matrix k k F[X]) (B : Matrix k g F[X]) (C : Matrix g k F[X])
    (D : Matrix g g F[X]) :
    (fromBlocks (1 + (X : F[X]) • A) ((X : F[X]) • B) ((X : F[X]) • C) ((X : F[X]) • D)).det =
      X ^ Fintype.card g * (fromBlocks (1 + (X : F[X]) • A) ((X : F[X]) • B) C D).det := by
  rw [fromBlocks_eps_eq, det_mul, det_fromBlocks_zero₂₁, det_one, one_mul, det_smul, det_one,
    mul_one]

/-- At `ε = 0` the cofactor is the determinant of the compression `D(0)`. -/
theorem eval_det_compressed (A : Matrix k k F[X]) (B : Matrix k g F[X]) (C : Matrix g k F[X])
    (D : Matrix g g F[X]) :
    ((fromBlocks (1 + (X : F[X]) • A) ((X : F[X]) • B) C D).det).eval 0 =
      (D.map (eval 0)).det := by
  rw [← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply, fromBlocks_map]
  have h1 : (1 + (X : F[X]) • A).map (evalRingHom 0) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  have h2 : ((X : F[X]) • B).map (evalRingHom 0) = 0 := by
    ext i j
    simp
  rw [h1, h2, det_fromBlocks_zero₁₂, det_one, one_mul]

/-- **Lemma NR** (B-55 §2). With `g` the number of Jordan blocks of `N_0` (`dim ker N_0`):
`ε^g ∣ det N_A` (`ord_ε det N_A ≥ g`), and `ε^{g+1} ∤ det N_A` (`ord_ε det N_A = g`) iff the
compression `D(0) : ker N_0 → coker N_0` is invertible. -/
theorem lemmaNR (A : Matrix k k F[X]) (B : Matrix k g F[X]) (C : Matrix g k F[X])
    (D : Matrix g g F[X]) :
    X ^ Fintype.card g ∣
        (fromBlocks (1 + (X : F[X]) • A) ((X : F[X]) • B) ((X : F[X]) • C) ((X : F[X]) • D)).det ∧
      (¬ X ^ (Fintype.card g + 1) ∣
        (fromBlocks (1 + (X : F[X]) • A) ((X : F[X]) • B) ((X : F[X]) • C) ((X : F[X]) • D)).det ↔
        (D.map (eval 0)).det ≠ 0) := by
  rw [det_fromBlocks_eps]
  refine ⟨dvd_mul_right _ _, ?_⟩
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero), X_dvd_iff, coeff_zero_eq_eval_zero,
    eval_det_compressed]

end NR

end BSDTrackA.FourBits
