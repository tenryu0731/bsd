import Mathlib

/-!
# Multiplicity spaces of a functorial central realization (X-25)

Campaign X-25 (ticket `bsd-research/review/S-53-tickets.md` §2, project files; report
`bsd-research/review/X-25-functor.md`). Deninger (arXiv:2504.15767, Thm. 2.15, 2.17, Prop. 3.1)
shows that, for Artin `L`-functions and under Serre's vanishing conjecture, a functor
`K ↦ (V_K, ∪, ∗)` with `dim Hom_G(π, V_K) = ord_{s=1/2} L(π,s)` exists abstractly, is unique up to
isomorphism, and has automorphism group `Map(Π, μ₂)`. X-25 asks the same question for an elliptic
curve `E/ℚ` with the data `m(ρ) = ord_{s=1} L(E ⊗ ρ, s)` over all Artin representations `ρ`.

The whole question reduces to **multiplicity spaces**. Let `G` be a finite group, `ρ` an
irreducible complex representation with Frobenius–Schur indicator `fs ρ ∈ {1, 0, -1}` (real,
complex, quaternionic type), and `V` a complex `G`-representation with a `G`-equivariant antilinear
`τ`, `τ² = ε` (`ε = 1`: a real structure, the case of `E(K) ⊗ ℝ` with the Néron–Tate height;
`ε = -1`: Deninger's quaternionic `∗` of `K_ℝ`, degree 1). For self-dual `ρ` with its own
antilinear `j`, `j² = fs ρ`, the multiplicity space `M = Hom_G(ρ, V)` (dimension `m(ρ)`) carries the
antilinear map `f ↦ τ ∘ f ∘ j⁻¹`, whose square is `ε · fs ρ`. For complex-type `ρ`, `τ` swaps the
`ρ`- and `ρ̄`-isotypic parts, so `m(ρ) = m(ρ̄)`. (These representation-theoretic translations are
standard and are not formalised here; Mathlib has no Frobenius–Schur theory.)

In a basis, an antilinear map on `ℂⁿ` is `x ↦ A x̄` and its square is `A Ā`. This file proves:

* `even_card_of_mul_conj_eq_neg_one`: `A * Ā = -1` forces the size to be even
  (`|det A|² = (-1)ⁿ`).
* `exists_mul_conj_eq_neg_one_iff`: such an `A` exists **iff** the size is even
  (explicit block matrix `[[0, -1], [1, 0]]`); `exists_mul_conj_eq_one`: `A Ā = 1` always exists.
* `hasModel_iff` (**the trivial model, functorial version**): given multiplicities `m` on the
  irreducibles, the multiplicity spaces of a functor with an antilinear structure of sign `ε`
  exist iff `m(ρ̄) = m(ρ)` for complex-type `ρ` and `m(ρ)` is even whenever `ε · fs ρ = -1`.
  Nothing else is required: the accidental part of `m` is unconstrained.
* `rationalModel_iff`: with a `ℚ`-structure instead (a rational representation), the multiplicities
  must be constant on Galois orbits and divisible by the Schur index `s`; again nothing else.
* `orthogonal_fin_one`, `orthogonalGroup_fin_two_infinite`: the automorphism group of a real
  multiplicity space is `O(m)`; it is `{±1}` for `m = 1` (Deninger's `μ₂` per `π`) and infinite
  for `m = 2` (an accidental double zero, such as `389a1` with trivial `ρ`, is not rigid).

For `E/ℚ` the input `ε · fs ρ = -1` with `ε = 1` means `ρ` quaternionic; there `m(ρ)` is even
because the global root number `W(E ⊗ ρ) = +1` for symplectic `ρ` (Rohrlich, Compositio Math. 100
(1996), Prop. 8 (iii), local at every place), given the functional equation. So no parity
obstruction occurs and a real functor exists for any choice of the accidental orders. This is a
statement about finite matrices; it does not mention `L(E ⊗ ρ, s)` and moves no wall.
-/

namespace BsdB.FunctorialModel

open Matrix

/-- **Quaternionic multiplicity spaces have even dimension.** If a complex square matrix satisfies
`A * conj(A) = -1` (an antilinear `J x = A x̄` with `J² = -1`), the size is even. -/
theorem even_card_of_mul_conj_eq_neg_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (h : A * A.map (starRingEnd ℂ) = -1) : Even (Fintype.card ι) := by
  by_contra hodd
  have hodd' : Odd (Fintype.card ι) := Nat.not_even_iff_odd.mp hodd
  have hdet := congrArg Matrix.det h
  have hmap : (A.map (starRingEnd ℂ)).det = starRingEnd ℂ A.det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
  rw [Matrix.det_mul, hmap, Matrix.det_neg, Matrix.det_one, mul_one, hodd'.neg_one_pow] at hdet
  have h2 := congrArg Complex.re hdet
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.neg_re,
    Complex.one_re] at h2
  nlinarith [mul_self_nonneg A.det.re, mul_self_nonneg A.det.im]

/-- The standard quaternionic structure on `ℂ^{k ⊕ k}`: `J (x, y) = (-ȳ, x̄)`. -/
def quatMatrix (k : Type*) [Fintype k] [DecidableEq k] : Matrix (k ⊕ k) (k ⊕ k) ℂ :=
  Matrix.fromBlocks 0 (-1) 1 0

theorem quatMatrix_map_conj (k : Type*) [Fintype k] [DecidableEq k] :
    (quatMatrix k).map (starRingEnd ℂ) = quatMatrix k := by
  unfold quatMatrix
  rw [Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _), Matrix.map_neg _ (map_neg _),
    Matrix.map_one _ (map_zero _) (map_one _)]

theorem quatMatrix_mul_self (k : Type*) [Fintype k] [DecidableEq k] :
    quatMatrix k * quatMatrix k = -1 := by
  rw [quatMatrix, Matrix.fromBlocks_multiply]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

theorem quatMatrix_mul_conj (k : Type*) [Fintype k] [DecidableEq k] :
    quatMatrix k * (quatMatrix k).map (starRingEnd ℂ) = -1 := by
  rw [quatMatrix_map_conj, quatMatrix_mul_self]

/-- **A quaternionic structure on a complex space of given dimension exists iff the dimension is
even.** -/
theorem exists_mul_conj_eq_neg_one_iff (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (∃ A : Matrix ι ι ℂ, A * A.map (starRingEnd ℂ) = -1) ↔ Even (Fintype.card ι) := by
  constructor
  · rintro ⟨A, hA⟩
    exact even_card_of_mul_conj_eq_neg_one A hA
  · rintro ⟨k, hk⟩
    have hcard : Fintype.card ι = Fintype.card (Fin k ⊕ Fin k) := by
      rw [Fintype.card_sum, Fintype.card_fin, hk]
    let e : ι ≃ Fin k ⊕ Fin k := Fintype.equivOfCardEq hcard
    refine ⟨(quatMatrix (Fin k)).submatrix e e, ?_⟩
    rw [← Matrix.submatrix_map, quatMatrix_map_conj, Matrix.submatrix_mul_equiv,
      quatMatrix_mul_self, Matrix.submatrix_neg, Matrix.submatrix_one_equiv]

/-- A real structure (`A * conj(A) = 1`) exists in every dimension. -/
theorem exists_mul_conj_eq_one (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ A : Matrix ι ι ℂ, A * A.map (starRingEnd ℂ) = 1 :=
  ⟨1, by rw [Matrix.map_one _ (map_zero _) (map_one _), one_mul]⟩

/-- Isotypic data of a group: for each irreducible `i`, its Frobenius–Schur indicator `fs i`
(`1` real type, `0` complex type, `-1` quaternionic type) and its complex conjugate `bar i`. -/
structure IsotypicData (I : Type*) where
  /-- Frobenius–Schur indicator. -/
  fs : I → ℤ
  /-- Complex conjugate (contragredient) of an irreducible. -/
  bar : I → I
  fs_mem : ∀ i, fs i = 1 ∨ fs i = 0 ∨ fs i = -1

/-- The multiplicity spaces of a model with an antilinear structure of sign `ε`: for complex-type
`i` the `i`- and `bar i`-parts are swapped (equal multiplicities); for self-dual `i` the
multiplicity space `ℂ^{m i}` carries an antilinear map of square `ε · fs i`. -/
def HasModel {I : Type*} (D : IsotypicData I) (ε : ℤ) (m : I → ℕ) : Prop :=
  (∀ i, D.fs i = 0 → m (D.bar i) = m i) ∧
    ∀ i, D.fs i ≠ 0 → ∃ A : Matrix (Fin (m i)) (Fin (m i)) ℂ,
      A * A.map (starRingEnd ℂ) = ((D.fs i * ε : ℤ) : ℂ) • (1 : Matrix (Fin (m i)) (Fin (m i)) ℂ)

/-- **Trivial model, functorial version (X-25).** Multiplicity spaces with an antilinear
structure of sign `ε = ±1` exist for the multiplicities `m` iff `m (bar i) = m i` for complex-type
`i` and `m i` is even whenever `ε · fs i = -1`. No other condition on `m` appears. -/
theorem hasModel_iff {I : Type*} (D : IsotypicData I) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (m : I → ℕ) :
    HasModel D ε m ↔
      (∀ i, D.fs i = 0 → m (D.bar i) = m i) ∧ ∀ i, D.fs i * ε = -1 → Even (m i) := by
  constructor
  · rintro ⟨hc, hs⟩
    refine ⟨hc, fun i hi => ?_⟩
    have hne : D.fs i ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hi
      exact absurd hi (by decide)
    obtain ⟨A, hA⟩ := hs i hne
    rw [hi] at hA
    have hA' : A * A.map (starRingEnd ℂ) = -1 := by
      rw [hA]; simp
    simpa using even_card_of_mul_conj_eq_neg_one A hA'
  · rintro ⟨hc, he⟩
    refine ⟨hc, fun i hne => ?_⟩
    have key : D.fs i * ε = 1 ∨ D.fs i * ε = -1 := by
      rcases D.fs_mem i with h | h | h
      · rcases hε with h' | h' <;> rw [h, h'] <;> decide
      · exact absurd h hne
      · rcases hε with h' | h' <;> rw [h, h'] <;> decide
    rcases key with h1 | h1
    · obtain ⟨A, hA⟩ := exists_mul_conj_eq_one (Fin (m i))
      exact ⟨A, by rw [hA, h1]; simp⟩
    · have hev : Even (Fintype.card (Fin (m i))) := by
        rw [Fintype.card_fin]; exact he i h1
      obtain ⟨A, hA⟩ := (exists_mul_conj_eq_neg_one_iff (Fin (m i))).mpr hev
      exact ⟨A, by rw [hA, h1]; simp⟩

/-- **Rational version.** A rational representation has, for each Galois orbit `o` of complex
irreducibles, multiplicity `s o * n o` on every member (`s o` the Schur index). Multiplicities `m`
arise this way iff they are constant on orbits and divisible by the Schur index. -/
theorem rationalModel_iff {I O : Type*} (orb : I → O) (s : O → ℕ) (m : I → ℕ) :
    (∃ n : O → ℕ, ∀ i, m i = s (orb i) * n (orb i)) ↔
      (∀ i j, orb i = orb j → m i = m j) ∧ ∀ i, s (orb i) ∣ m i := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨fun i j h => ?_, fun i => ⟨n (orb i), hn i⟩⟩
    rw [hn i, hn j, h]
  · rintro ⟨h1, h2⟩
    classical
    refine ⟨fun o => if h : ∃ j, orb j = o then m h.choose / s o else 0, fun i => ?_⟩
    have hex : ∃ j, orb j = orb i := ⟨i, rfl⟩
    dsimp only
    rw [dif_pos hex, h1 _ _ hex.choose_spec]
    exact (Nat.mul_div_cancel' (h2 i)).symm

/-- `O(1) = {±1}`: a simple real multiplicity space is rigid up to sign (Deninger's `μ₂`). -/
theorem orthogonal_fin_one (A : Matrix (Fin 1) (Fin 1) ℝ)
    (h : A ∈ Matrix.orthogonalGroup (Fin 1) ℝ) : A = 1 ∨ A = -1 := by
  rw [Matrix.mem_orthogonalGroup_iff] at h
  have h00 := congrFun (congrFun h 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.star_apply, star_trivial,
    Matrix.one_apply_eq] at h00
  rcases mul_self_eq_one_iff.mp h00 with h1 | h1
  · left
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h1, Matrix.one_apply_eq]
  · right
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h1, Matrix.neg_apply, Matrix.one_apply_eq]

/-- The rotation-type matrix with `(0,0)` entry `c`. -/
noncomputable def rot (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![c, -Real.sqrt (1 - c ^ 2); Real.sqrt (1 - c ^ 2), c]

theorem rot_mem (c : ℝ) (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    rot c ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  have h0 : 0 ≤ 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  have hs : Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - c ^ 2) = 1 - c ^ 2 :=
    Real.mul_self_sqrt h0
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;> nlinarith [hs]

/-- `O(2)` is infinite: a double accidental zero gives a non-rigid multiplicity space. -/
theorem orthogonalGroup_fin_two_infinite :
    ((Matrix.orthogonalGroup (Fin 2) ℝ : Submonoid (Matrix (Fin 2) (Fin 2) ℝ)) :
      Set (Matrix (Fin 2) (Fin 2) ℝ)).Infinite := by
  have hinj : Set.InjOn rot (Set.Icc (-1 : ℝ) 1) := by
    intro a _ b _ hab
    have := congrFun (congrFun hab 0) 0
    simpa [rot] using this
  have himg : (rot '' Set.Icc (-1 : ℝ) 1).Infinite :=
    (Set.infinite_image_iff hinj).mpr (Set.Icc_infinite (by norm_num))
  refine himg.mono ?_
  rintro _ ⟨c, hc, rfl⟩
  exact rot_mem c hc

end BsdB.FunctorialModel
