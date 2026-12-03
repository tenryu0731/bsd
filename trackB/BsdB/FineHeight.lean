import Mathlib

/-!
# X-30: the fine Bockstein, the fine regulator and the full regulator

Campaign X-30 (track X; review `bsd-research/review/X-30-fine-selmer-conjectures.md`,
log `X370`–).

**Setting (on paper).** `V = E(ℚ) ⊗ ℚ_p` with a basis `P_1, …, P_r`, `H` the Gram matrix of the
cyclotomic `p`-adic height (symmetric), `ℓ = (log_ω P_i)` the vector of `p`-adic logarithms, so
that `R = ker ℓ` is the fine Mordell–Weil space (`= Sel_0(ℚ, V_p E)` when `Ш(E/ℚ)[p^∞]` is finite
and `r ≥ 1`). Three conditions on `(H, ℓ)`:

* `FineReg ℓ H` — the height restricted to `R × R` is nondegenerate: Perrin-Riou's conjecture
  (Ann. Inst. Fourier 43 (1993), 3.3.7 B(i)), Wuthrich's Conj. 5.2 (J. Algebraic Geom. 16 (2007)),
  Stein–Wuthrich Conj. 4.4. Ledger `[AS-61]`. (S-64 A-63; S-65 F-54 M3, on paper) For `ℓ ≠ 0`
  `FineReg ℓ H ↔ Reg_0 ≠ 0` with `Reg_0 = ℓᵀ adj(H) ℓ = log_ω(u*)` (bordered determinant
  `det [[H, ℓ], [ℓᵀ, 0]] = -Reg_0`, not formalised here), where `u* = adj(H) ℓ` is BKS's
  Bockstein regulator element `R^Boc_ω` (arXiv:1910.07404, Thm 5.6 and Lemma 5.9, original; an
  identity, not a conjecture). `u* ≠ 0` is the weaker `[AS-32]` type
  (`BSDTrackA.AdjWidthNR.adjugate_mulVec_ne_zero_iff_radInfKer`).
* `FineBock ℓ H` — the pairing `R × V → ℚ_p` has trivial left kernel (`rad H ∩ ker ℓ = 0`): the
  fine Bockstein, i.e. `[AS-58]` under the identifications of I-24 (§1 there, on paper).
* `SelReg H` — `H` is nondegenerate: `[AS-28]` when `Ш(E/ℚ)[p^∞]` is finite.

**Main statement** (`fineBock_iff`): for symmetric `H` and any `ℓ`,
`FineBock ℓ H ↔ FineReg ℓ H ∨ SelReg H`. The nontrivial direction: if `H` is degenerate and its
radical meets the hyperplane `ker ℓ` trivially, the radical is a line `L` complementary to `ker ℓ`,
and `H|_{ker ℓ}` is the (nondegenerate) induced form on `V / L`.

So on the paper dictionary: `AS-58 ⇔ AS-61 ∨ AS-28`. Witnesses (`Fin 2`, `ℓ = (0, 1)`) show that
the three conditions are otherwise independent: hyperbolic plane (`SelReg`, not `FineReg`),
`diag(1, 0)` (`FineReg`, not `SelReg`), `diag(0, 1)` (none). These are statements about matrices;
the identification with heights and Selmer groups is on paper (review §2).
-/

open Matrix

namespace BsdB.FineHeight

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- The pairing `(x, y) ↦ xᵀ H y`. -/
def pair (H : Matrix n n K) (x y : n → K) : K := x ⬝ᵥ (H *ᵥ y)

/-- The height restricted to `ker ℓ × ker ℓ` is nondegenerate (Perrin-Riou's fine regulator). -/
def FineReg (ℓ : n → K) (H : Matrix n n K) : Prop :=
  ∀ x, ℓ ⬝ᵥ x = 0 → (∀ y, ℓ ⬝ᵥ y = 0 → pair H x y = 0) → x = 0

/-- The pairing `ker ℓ × V → K` has trivial left kernel (`rad H ∩ ker ℓ = 0`). -/
def FineBock (ℓ : n → K) (H : Matrix n n K) : Prop :=
  ∀ x, ℓ ⬝ᵥ x = 0 → (∀ y, pair H x y = 0) → x = 0

/-- The height is nondegenerate on all of `V`. -/
def SelReg (H : Matrix n n K) : Prop :=
  ∀ x, (∀ y, pair H x y = 0) → x = 0

theorem fineBock_of_fineReg {ℓ : n → K} {H : Matrix n n K} (h : FineReg ℓ H) :
    FineBock ℓ H :=
  fun x hx hy => h x hx fun y _ => hy y

theorem fineBock_of_selReg (ℓ : n → K) {H : Matrix n n K} (h : SelReg H) : FineBock ℓ H :=
  fun x _ hy => h x hy

theorem selReg_iff_det_ne_zero (H : Matrix n n K) : SelReg H ↔ H.det ≠ 0 := by
  rw [Ne, ← Matrix.exists_vecMul_eq_zero_iff]
  constructor
  · rintro h ⟨v, hv, hvH⟩
    exact hv (h v fun y => by rw [pair, Matrix.dotProduct_mulVec, hvH, zero_dotProduct])
  · intro h x hx
    by_contra hne
    refine h ⟨x, hne, funext fun i => ?_⟩
    have := hx (Pi.single i 1)
    rw [pair, Matrix.dotProduct_mulVec, dotProduct_single, mul_one] at this
    simpa using this

theorem pair_comm {H : Matrix n n K} (hsym : Hᵀ = H) (x y : n → K) :
    pair H x y = pair H y x := by
  rw [pair, pair, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, dotProduct_comm]

theorem pair_sub_smul (H : Matrix n n K) (x y w : n → K) (c : K) :
    pair H x (y - c • w) = pair H x y - c * pair H x w := by
  simp only [pair, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul,
    smul_eq_mul]

/-- **Main lemma.** For a symmetric `H`, the fine Bockstein is nondegenerate iff the fine
regulator or the full regulator is nonzero. -/
theorem fineBock_iff {H : Matrix n n K} (hsym : Hᵀ = H) (ℓ : n → K) :
    FineBock ℓ H ↔ FineReg ℓ H ∨ SelReg H := by
  refine ⟨fun hB => ?_, fun h => h.elim fineBock_of_fineReg (fineBock_of_selReg ℓ)⟩
  by_cases hS : SelReg H
  · exact Or.inr hS
  left
  -- a nonzero vector `w` in the radical of `H`
  obtain ⟨w, hw⟩ : ∃ w, (∀ y, pair H w y = 0) ∧ w ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hS hc
  -- `w ∉ ker ℓ`, otherwise the fine Bockstein would kill it
  have hlw : ℓ ⬝ᵥ w ≠ 0 := fun h0 => hw.2 (hB w h0 hw.1)
  intro x hx hxy
  refine hB x hx fun y => ?_
  have hy' : ℓ ⬝ᵥ (y - ((ℓ ⬝ᵥ y) / (ℓ ⬝ᵥ w)) • w) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hlw, sub_self]
  have h1 := hxy _ hy'
  rw [pair_sub_smul] at h1
  have h2 : pair H x w = 0 := by rw [pair_comm hsym]; exact hw.1 x
  rw [h2, mul_zero, sub_zero] at h1
  exact h1

/-! ### Rank two, `ℓ = (0, 1)` -/

section Two

variable (H : Matrix (Fin 2) (Fin 2) K)

theorem pair_two (x y : Fin 2 → K) :
    pair H x y = x 0 * (H 0 0 * y 0 + H 0 1 * y 1) + x 1 * (H 1 0 * y 0 + H 1 1 * y 1) := by
  simp only [pair, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem ell_dot (x : Fin 2 → K) : (![0, 1] : Fin 2 → K) ⬝ᵥ x = x 1 := by
  simp [dotProduct, Fin.sum_univ_two]

private theorem eq_zero_of_two {x : Fin 2 → K} (h0 : x 0 = 0) (h1 : x 1 = 0) : x = 0 := by
  funext i
  fin_cases i
  · simpa using h0
  · simpa using h1

theorem fineReg_two : FineReg ![0, 1] H ↔ H 0 0 ≠ 0 := by
  constructor
  · intro h h00
    have hx := h ![1, 0] (by simp [ell_dot]) fun y hy => by
      rw [ell_dot] at hy
      rw [pair_two]
      simp [h00, hy]
    have := congrFun hx 0
    simp at this
  · intro h00 x hx hy
    rw [ell_dot] at hx
    have e : x 0 * H 0 0 = 0 := by
      have := hy ![1, 0] (by simp [ell_dot])
      rw [pair_two] at this
      simpa [hx] using this
    exact eq_zero_of_two ((mul_eq_zero.1 e).resolve_right h00) hx

theorem fineBock_two : FineBock ![0, 1] H ↔ H 0 0 ≠ 0 ∨ H 0 1 ≠ 0 := by
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have hx := h ![1, 0] (by simp [ell_dot]) fun y => by
      rw [pair_two]
      simp [hc.1, hc.2]
    have := congrFun hx 0
    simp at this
  · intro hne x hx hy
    rw [ell_dot] at hx
    have e1 : x 0 * H 0 0 = 0 := by
      have := hy ![1, 0]
      rw [pair_two] at this
      simpa [hx] using this
    have e2 : x 0 * H 0 1 = 0 := by
      have := hy ![0, 1]
      rw [pair_two] at this
      simpa [hx] using this
    have h0 : x 0 = 0 := by
      rcases hne with h | h
      · exact (mul_eq_zero.1 e1).resolve_right h
      · exact (mul_eq_zero.1 e2).resolve_right h
    exact eq_zero_of_two h0 hx

theorem selReg_two : SelReg H ↔ H 0 0 * H 1 1 - H 0 1 * H 1 0 ≠ 0 := by
  rw [selReg_iff_det_ne_zero, Matrix.det_fin_two]

end Two

/-! ### Witnesses over `ℚ` (rank two, `ℓ = (0, 1)`, `ker ℓ = ℚ·e₁`) -/

/-- Hyperbolic plane with `e₁` isotropic: full regulator nonzero, fine regulator zero. -/
theorem hyperbolic_world :
    SelReg !![(0 : ℚ), 1; 1, 0] ∧ FineBock ![0, 1] !![(0 : ℚ), 1; 1, 0] ∧
      ¬ FineReg ![0, 1] !![(0 : ℚ), 1; 1, 0] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [selReg_two]; simp
  · rw [fineBock_two]; simp
  · rw [fineReg_two]; simp

/-- `diag(1, 0)`: fine regulator nonzero, full regulator zero. -/
theorem fine_only_world :
    FineReg ![0, 1] !![(1 : ℚ), 0; 0, 0] ∧ ¬ SelReg !![(1 : ℚ), 0; 0, 0] := by
  refine ⟨?_, ?_⟩
  · rw [fineReg_two]; simp
  · rw [selReg_two]; simp

/-- `diag(0, 1)`: the fine line is in the radical; all three conditions fail. -/
theorem radical_world :
    ¬ FineBock ![0, 1] !![(0 : ℚ), 0; 0, 1] ∧ ¬ FineReg ![0, 1] !![(0 : ℚ), 0; 0, 1] ∧
      ¬ SelReg !![(0 : ℚ), 0; 0, 1] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [fineBock_two]; simp
  · rw [fineReg_two]; simp
  · rw [selReg_two]; simp

end BsdB.FineHeight
