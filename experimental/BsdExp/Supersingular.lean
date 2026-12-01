import Mathlib
import BSDTrackA.SplittingPencil
import BsdExp.LeopoldtG

/-!
# A-40: at a supersingular prime the unit-root bit disappears

Campaign A-40 (track A; review `bsd-research/review/A-40-supersingular.md`, log `A430`–).

**Setting.** `E/ℚ`, `p` a prime of good *supersingular* reduction, `P_1, …, P_r` a basis of
`E(ℚ) ⊗ ℚ`, `ℓ_i = log_E P_i`. For `ν = aω + bη ∈ D_p = D_cris(V_pE)` the `p`-adic height `h_ν`
is linear in `ν` with `h_ω(P) = log_E(P)²` (Stein–Wuthrich, Math. Comp. 82 (2013), §4), so on the
affine chart `ν = η + tω` the Gram matrices form the rank-one pencil `X + t ℓℓᵀ` with `X = h_η`
(`ℚ_p`-rational and symmetric). This is the setting of `BsdExp.LeopoldtG` with slope `-t`.

* The Bernardi–Perrin-Riou `D_p`-valued regulator is characterised by
  `[Reg_p, ν] = Reg_ν / [ω, ν]^{r-1}` (Stein–Wuthrich Lemma 4.2, Sprung RNT 2015 eq. (1)), and
  `Reg_{tω+η} = det X + t · c₁` is the pencil polynomial. So `Reg_p ≠ 0` iff the pencil polynomial
  is nonzero, which is Leopoldt_G `[AS-32]` (`leopoldtG_iff_pencilPoly_ne_zero`): **no extra bit**.
* The Frobenius eigenlines `N_α, N_β` have slopes `κ_α, κ_β` in `L = ℚ_p(α)`, conjugate under the
  nontrivial automorphism `σ` (`X² - a_p X + p` is irreducible over `ℚ_p` at a supersingular
  prime). Given Leopoldt_G the unique bad slope is a root of a nonzero polynomial over `ℚ_p` of
  degree `≤ 1`, hence `ℚ_p`-rational; the statement proved here avoids the degree bound: a bad slope
  `κ` with `σ κ ≠ κ` would give the second bad slope `σ κ`, contradicting
  `bad_slope_subsingleton`. So **both** eigen-heights are nondegenerate
  (`det_ne_zero_of_conj`), and conversely either one is (`leopoldtG_iff_det_ne_zero_of_conj`).
* The fine regulator of Perrin-Riou (height on the kernel of `log`, Stein–Wuthrich Conj. 4.4) is
  `c₁ = det (X + ℓℓᵀ) - det X` up to `ℓ_1²`; `c₁ ≠ 0` implies Leopoldt_G (`leopoldtG_of_fine`).

These are statements about matrices; the identification with heights is on paper (review §2).
-/

open Matrix

namespace BsdExp.Supersingular

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Leopoldt_G is stable under extension of scalars (for symmetric `X`). -/
theorem leopoldtG_map {L : Type*} [Field L] [Algebra F L] (ℓ : ι → F) (X : Matrix ι ι F)
    (hX : Xᵀ = X) (hG : Conj.LeopoldtG ℓ X) :
    Conj.LeopoldtG (fun i => algebraMap F L (ℓ i)) (X.map (algebraMap F L)) := by
  obtain ⟨t, ht⟩ := (LeopoldtG.leopoldtG_iff_exists_slope ℓ X hX).1 hG
  have hXL : (X.map (algebraMap F L))ᵀ = X.map (algebraMap F L) := by
    rw [← Matrix.transpose_map, hX]
  refine (LeopoldtG.leopoldtG_iff_exists_slope _ _ hXL).2 ⟨algebraMap F L t, ?_⟩
  have key : X.map (algebraMap F L) - algebraMap F L t •
      vecMulVec (fun i => algebraMap F L (ℓ i)) (fun i => algebraMap F L (ℓ i)) =
      (algebraMap F L).mapMatrix (X - t • vecMulVec ℓ ℓ) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
      RingHom.mapMatrix_apply, Matrix.map_apply, map_sub, map_mul]
  rw [key, ← RingHom.map_det]
  exact (map_ne_zero_iff _ (algebraMap F L).injective).2 ht

/-- **Conjugate slopes are never bad.** If `X` is symmetric with Leopoldt_G over `F`, and the slope
`κ ∈ L` is moved by some `F`-automorphism `σ` of `L` (the Frobenius eigen-slopes at a supersingular
prime, with `L = ℚ_p(α)`), then the height `X - κ ℓℓᵀ` is nondegenerate. Both eigen-heights are
then nondegenerate (apply it to `κ_α` and to `κ_β = σ κ_α`). -/
theorem det_ne_zero_of_conj {L : Type*} [Field L] [Algebra F L] (ℓ : ι → F) (X : Matrix ι ι F)
    (hX : Xᵀ = X) (hG : Conj.LeopoldtG ℓ X) (σ : L ≃ₐ[F] L) {κ : L} (hκ : σ κ ≠ κ) :
    (X.map (algebraMap F L) - κ •
      vecMulVec (fun i => algebraMap F L (ℓ i)) (fun i => algebraMap F L (ℓ i))).det ≠ 0 := by
  have hXL : (X.map (algebraMap F L))ᵀ = X.map (algebraMap F L) := by
    rw [← Matrix.transpose_map, hX]
  have hGL := leopoldtG_map (L := L) ℓ X hX hG
  have hconj : (X.map (algebraMap F L) - σ κ •
      vecMulVec (fun i => algebraMap F L (ℓ i)) (fun i => algebraMap F L (ℓ i))).det =
      σ.toAlgHom ((X.map (algebraMap F L) - κ •
        vecMulVec (fun i => algebraMap F L (ℓ i)) (fun i => algebraMap F L (ℓ i))).det) := by
    rw [AlgHom.map_det]
    congr 1
    ext i j
    rw [AlgHom.mapMatrix_apply]
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply,
      smul_eq_mul]
    change _ = σ _
    simp [map_sub, map_mul]
  rcases LeopoldtG.det_ne_zero_of_ne_badSlope _ _ hXL hGL hκ.symm with h | h
  · exact h
  · intro h0
    apply h
    rw [hconj, h0, map_zero]

/-- The matrix `X - κ ℓℓᵀ` over `L` is the pencil `X + κ • (-ℓℓᵀ)` of `SplittingPencil`. -/
theorem det_eq_aeval_pencilPoly {L : Type*} [Field L] [Algebra F L] (ℓ : ι → F)
    (X : Matrix ι ι F) (κ : L) :
    (X.map (algebraMap F L) - κ •
      vecMulVec (fun i => algebraMap F L (ℓ i)) (fun i => algebraMap F L (ℓ i))).det =
      Polynomial.aeval κ (BSDTrackA.SplittingPencil.pencilPoly X (-vecMulVec ℓ ℓ)) := by
  rw [← BSDTrackA.SplittingPencil.det_pencil_eq_aeval]
  congr 1
  ext i j
  simp [vecMulVec_apply, sub_eq_add_neg, map_mul]

/-- **`Reg_p ≠ 0` is Leopoldt_G.** Over an infinite field, Leopoldt_G holds iff the pencil
polynomial `t ↦ det (X - t ℓℓᵀ)` is nonzero; at a supersingular prime this polynomial is
`Reg_{-tω+η}`, so its nonvanishing is the nonvanishing of the Bernardi–Perrin-Riou `D_p`-valued
regulator. -/
theorem leopoldtG_iff_pencilPoly_ne_zero [Infinite F] (ℓ : ι → F) (X : Matrix ι ι F)
    (hX : Xᵀ = X) :
    Conj.LeopoldtG ℓ X ↔ BSDTrackA.SplittingPencil.pencilPoly X (-vecMulVec ℓ ℓ) ≠ 0 := by
  rw [LeopoldtG.leopoldtG_iff_exists_slope ℓ X hX,
    BSDTrackA.SplittingPencil.pencilPoly_ne_zero_iff]
  have hform : ∀ t : F, X + t • -vecMulVec ℓ ℓ = X - t • vecMulVec ℓ ℓ := by
    intro t
    rw [smul_neg, ← sub_eq_add_neg]
  simp only [hform]

/-- Converse: nondegeneracy of the height at any slope `κ` of any extension `L` gives
Leopoldt_G over `F`. -/
theorem leopoldtG_of_det_ne_zero_ext [Infinite F] {L : Type*} [Field L] [Algebra F L]
    (ℓ : ι → F) (X : Matrix ι ι F) (hX : Xᵀ = X) (κ : L)
    (h : (X.map (algebraMap F L) - κ •
      vecMulVec (fun i => algebraMap F L (ℓ i)) (fun i => algebraMap F L (ℓ i))).det ≠ 0) :
    Conj.LeopoldtG ℓ X := by
  rw [leopoldtG_iff_pencilPoly_ne_zero ℓ X hX]
  intro hp
  apply h
  rw [det_eq_aeval_pencilPoly, hp, map_zero]

/-- **At a supersingular prime, Schneider for an eigen-splitting is exactly Leopoldt_G.** For
symmetric `X` over an infinite field `F` and a slope `κ` moved by an `F`-automorphism of `L`:
`det (X - κ ℓℓᵀ) ≠ 0 ↔ Leopoldt_G`. No unit-root bit: the one exceptional slope is `F`-rational. -/
theorem leopoldtG_iff_det_ne_zero_of_conj [Infinite F] {L : Type*} [Field L] [Algebra F L]
    (ℓ : ι → F) (X : Matrix ι ι F) (hX : Xᵀ = X) (σ : L ≃ₐ[F] L) {κ : L} (hκ : σ κ ≠ κ) :
    Conj.LeopoldtG ℓ X ↔ (X.map (algebraMap F L) - κ •
      vecMulVec (fun i => algebraMap F L (ℓ i)) (fun i => algebraMap F L (ℓ i))).det ≠ 0 :=
  ⟨fun hG => det_ne_zero_of_conj ℓ X hX hG σ hκ,
    fun h => leopoldtG_of_det_ne_zero_ext ℓ X hX κ h⟩

/-- **Perrin-Riou's fine regulator implies Leopoldt_G.** The coefficient
`c₁ = det (X + ℓℓᵀ) - det X` of the pencil is (up to `ℓ_1²`) the regulator of the height on
`ker log` (Stein–Wuthrich Lemma 4.3, Conj. 4.4). If `c₁ ≠ 0`, Leopoldt_G holds. The converse
fails: Leopoldt_G with the exceptional point at `ω` (constant pencil) has `c₁ = 0`. -/
theorem leopoldtG_of_fine (ℓ : ι → F) (X : Matrix ι ι F)
    (h : (X + vecMulVec ℓ ℓ).det ≠ X.det) : Conj.LeopoldtG ℓ X := by
  by_cases h0 : X.det = 0
  · have h1 : (X - vecMulVec ℓ ((-1 : F) • ℓ)).det ≠ 0 := by
      rw [LeopoldtG.vecMulVec_smul_right, neg_one_smul, sub_neg_eq_add]
      rw [h0] at h
      exact h
    exact ((LeopoldtG.det_ne_zero_iff ℓ _ X).1 h1).1
  · exact LeopoldtG.leopoldtG_of_det_ne_zero ℓ X h0

end BsdExp.Supersingular
