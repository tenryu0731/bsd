import Mathlib

/-!
# The two-flag witness: no additive function equals `g` on `S` (L-28, F-55 W1)

Assumption-free linear algebra asked for by S-67 (ticket `bsd-research/review/S-67-tickets.md` §5
item 1, log `bsd-research/log/L.md` `L140`–). Nothing here is a statement about a curve or an
`L`-function; the dictionary to B-55/B-56 (the count `g` of Jordan blocks along a non-reduced
coefficient ring) is on paper (F-55 §1).

**Setting.** `A` is a commutative ring with an element `ε`, `ε * ε = 0` (for instance
`A₁ = F[ε]/ε² = DualNumber F`). An object of the exact category `Nil(A)` is a free module `Aⁿ`
with a nilpotent endomorphism `T`, written as a matrix. Every short exact sequence of free
`A`-modules splits as a sequence of modules, so after choosing a basis adapted to the sub-object
a short exact sequence `0 → (Aⁿ, T₁) → (Aⁿ⁺ᵐ, T) → (Aᵐ, T₂) → 0` is exactly a block upper
triangular matrix `T = [[T₁, C], [0, T₂]]` (`blk`). An *additive function* with values in an
additive monoid `M` (`NilAdditive`) is a function on such matrices which

* depends only on the isomorphism class: `f (Q T P) = f T` for `P Q = Q P = 1` (`conj`), and
* is additive on short exact sequences: `f [[T₁, C], [0, T₂]] = f T₁ + f T₂` (`add`),

both required only for nilpotent matrices. (Over a local ring such as `A₁` every finitely generated
projective is free, so this is the whole exact category.)

**The witness (F-55 §1).** `X(c) = [[0, c ε], [1, 0]]` is `A²` with `N₀ = J₂` (`f₁ ↦ f₂`) and
`N₁ f₂ = c f₁` (`T = N₀ + ε N₁`); for a unit `c` it is transversal (in `S`, `g = 1`). `L₀ = (A, 0)`
has `N₀ = 0` (in `S`, `g = 1`). On `Z = A⁴` let `N₀` be one Jordan block `e₃ ↦ e₄ ↦ e₁ ↦ e₂ ↦ 0`
and `N₁ e₂ = d e₁`, `N₁ e₄ = d' e₃`.

* Flag 1: `⟨e₁, e₂⟩` is `T`-stable, `Z = [[X(d), C], [0, X(d')]]` (`Z_eq_blk`, by definition):
  `g`-sum `1 + 1 = 2`.
* Flag 2: `L₁ = A(e₂ - d ε e₄) ⊂ L₂ = L₁ + A(e₁ - d ε e₃) ⊂ Z`. In the basis
  `e₂ - d ε e₄, e₁ - d ε e₃, e₃, e₄` (`P`, inverse `Q`, `P_mul_Q`, `Q_mul_P`) the matrix of `T` is
  `[[L₀, *], [0, [[L₀, *], [0, X(d + d')]]]]` (`Q_mul_Z_mul_P`, uses `ε * ε = 0`): `g`-sum
  `1 + 1 + 1 = 3`.

So an additive `f` with `f = u` on `X(d)`, `X(d')`, `X(d + d')` and `L₀` has `2u = 3u`, i.e. `u = 0`
in any additive cancellative monoid (`two_flags`). Over `A₁ = DualNumber F` with `d, d', d + d'`
nonzero (possible iff `F ≠ 𝔽₂`; e.g. `d = d' = 1` if `2 ≠ 0`) there is therefore no additive
function equal to `g` on `S` with values in any such monoid (`no_additive_eq_g`), in particular
over `ℚ` with `ℤ`-values (`no_additive_eq_g_rat`). The base change `ε ↦ x` to
`F[x, y]/𝔪²` (F-55 §1, the two-variable case of B-56 §5) is exact and keeps `g` and the
transversality; it is on paper, not formalised here. The value `g(X(c)) = g(L₀) = 1` is the
dimension of the kernel of the reduction of `T` mod `ε` (`kerRed_X`, `kerRed_L0`).
-/

namespace BSDTrackA.TwoFlags

open Matrix

section Blocks

variable {R : Type*} [CommRing R] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
  [DecidableEq n]

/-- Powers of a block upper triangular matrix are block upper triangular. -/
theorem fromBlocks_zero₂₁_pow (A : Matrix m m R) (B : Matrix m n R) (D : Matrix n n R) (k : ℕ) :
    ∃ B' : Matrix m n R, (fromBlocks A B 0 D) ^ k = fromBlocks (A ^ k) B' 0 (D ^ k) := by
  induction k with
  | zero => exact ⟨0, by simp [fromBlocks_one]⟩
  | succ k ih =>
    obtain ⟨B', h⟩ := ih
    refine ⟨A ^ k * B + B' * D, ?_⟩
    rw [pow_succ, h, fromBlocks_multiply]
    simp [pow_succ]

/-- A block upper triangular matrix with nilpotent diagonal blocks is nilpotent. -/
theorem isNilpotent_fromBlocks {A : Matrix m m R} (B : Matrix m n R) {D : Matrix n n R}
    (hA : IsNilpotent A) (hD : IsNilpotent D) : IsNilpotent (fromBlocks A B 0 D) := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hD
  obtain ⟨B₁, h₁⟩ := fromBlocks_zero₂₁_pow A B D a
  obtain ⟨B₂, h₂⟩ := fromBlocks_zero₂₁_pow A B D b
  refine ⟨a + b, ?_⟩
  rw [pow_add, h₁, h₂, ha, hb, fromBlocks_multiply]
  simp

/-- Relabelling the basis keeps nilpotency. -/
theorem isNilpotent_submatrix_equiv {M : Matrix m m R} (e : n ≃ m) (h : IsNilpotent M) :
    IsNilpotent (M.submatrix e e) := by
  obtain ⟨k, hk⟩ := h
  have hpow : ∀ j : ℕ, (M.submatrix e e) ^ j = (M ^ j).submatrix e e := by
    intro j
    induction j with
    | zero => simp [submatrix_one_equiv]
    | succ j ih => rw [pow_succ, ih, pow_succ, submatrix_mul_equiv]
  exact ⟨k, by rw [hpow, hk, submatrix_zero]; rfl⟩

end Blocks

variable {A : Type*} [CommRing A]

/-- The block upper triangular matrix `[[T₁, C], [0, T₂]]` on `Fin (n + m)`: the matrix of the
middle term of a short exact sequence in an adapted basis. -/
def blk {n m : ℕ} (T₁ : Matrix (Fin n) (Fin n) A) (C : Matrix (Fin n) (Fin m) A)
    (T₂ : Matrix (Fin m) (Fin m) A) : Matrix (Fin (n + m)) (Fin (n + m)) A :=
  (fromBlocks T₁ C 0 T₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem isNilpotent_blk {n m : ℕ} {T₁ : Matrix (Fin n) (Fin n) A} (C : Matrix (Fin n) (Fin m) A)
    {T₂ : Matrix (Fin m) (Fin m) A} (h₁ : IsNilpotent T₁) (h₂ : IsNilpotent T₂) :
    IsNilpotent (blk T₁ C T₂) :=
  isNilpotent_submatrix_equiv _ (isNilpotent_fromBlocks C h₁ h₂)

/-- An additive function on the exact category `Nil(A)` (free modules with a nilpotent
endomorphism), written in bases: invariant under change of basis and additive on short exact
sequences (block upper triangular matrices). Both conditions are required only for nilpotent
matrices. -/
structure NilAdditive (A M : Type*) [CommRing A] [AddCommMonoid M] where
  /-- The value on `(Aⁿ, T)`. -/
  toFun : ∀ n : ℕ, Matrix (Fin n) (Fin n) A → M
  /-- Isomorphism invariance. -/
  conj : ∀ (n : ℕ) (T P Q : Matrix (Fin n) (Fin n) A), P * Q = 1 → Q * P = 1 →
    IsNilpotent T → toFun n (Q * T * P) = toFun n T
  /-- Additivity on short exact sequences. -/
  add : ∀ (n m : ℕ) (T₁ : Matrix (Fin n) (Fin n) A) (C : Matrix (Fin n) (Fin m) A)
    (T₂ : Matrix (Fin m) (Fin m) A), IsNilpotent T₁ → IsNilpotent T₂ →
    toFun (n + m) (blk T₁ C T₂) = toFun n T₁ + toFun m T₂

/-- `X(c)`: `A²` with `N₀ = J₂` (`f₁ ↦ f₂`) and `N₁ f₂ = c f₁`, `T = N₀ + ε N₁`. -/
def X (ε c : A) : Matrix (Fin 2) (Fin 2) A := !![0, c * ε; 1, 0]

/-- `L₀ = (A, 0)`. -/
def L0 : Matrix (Fin 1) (Fin 1) A := 0

/-- The extension class of flag 1 (`e₄ ↦ e₁`). -/
def Cz : Matrix (Fin 2) (Fin 2) A := !![0, 1; 0, 0]

/-- The witness `Z = A⁴`: one Jordan block `e₃ ↦ e₄ ↦ e₁ ↦ e₂ ↦ 0` plus `ε N₁`,
`N₁ e₂ = d e₁`, `N₁ e₄ = d' e₃`. Flag 1 is built in: `Z = [[X(d), C], [0, X(d')]]`. -/
def Z (ε d d' : A) : Matrix (Fin 4) (Fin 4) A := blk (X ε d) Cz (X ε d')

/-- Extension classes of flag 2. -/
def C1 : Matrix (Fin 1) (Fin 3) A := !![1, 0, 0]

/-- Extension classes of flag 2. -/
def C2 : Matrix (Fin 1) (Fin 2) A := !![0, 1]

/-- `L₂ / L₁ ⊂ Z / L₁`: `[[L₀, *], [0, X(c)]]`. -/
def R3 (ε c : A) : Matrix (Fin 3) (Fin 3) A := blk L0 C2 (X ε c)

/-- The matrix of `T` in the basis adapted to flag 2. -/
def TB (ε d d' : A) : Matrix (Fin 4) (Fin 4) A := blk L0 C1 (R3 ε (d + d'))

/-- The basis `e₂ - d ε e₄, e₁ - d ε e₃, e₃, e₄` (columns). -/
def P (ε d : A) : Matrix (Fin 4) (Fin 4) A :=
  !![0, 1, 0, 0; 1, 0, 0, 0; 0, -(d * ε), 1, 0; -(d * ε), 0, 0, 1]

/-- The inverse of `P`. -/
def Q (ε d : A) : Matrix (Fin 4) (Fin 4) A :=
  !![0, 1, 0, 0; 1, 0, 0, 0; d * ε, 0, 1, 0; 0, d * ε, 0, 1]

theorem Z_eq (ε d d' : A) :
    Z ε d d' = !![0, d * ε, 0, 1; 1, 0, 0, 0; 0, 0, 0, d' * ε; 0, 0, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem TB_eq (ε d d' : A) :
    TB ε d d' = !![0, 1, 0, 0; 0, 0, 0, 1; 0, 0, 0, (d + d') * ε; 0, 0, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem P_mul_Q (ε d : A) : P ε d * Q ε d = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply, Fin.sum_univ_four]

theorem Q_mul_P (ε d : A) : Q ε d * P ε d = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply, Fin.sum_univ_four]

/-- Flag 2: in the adapted basis `T` is `[[L₀, *], [0, [[L₀, *], [0, X(d + d')]]]]`
(this is where `ε * ε = 0` is used: the `(3, 1)` entry is `-d d' ε²`). -/
theorem Q_mul_Z_mul_P {ε : A} (hε : ε * ε = 0) (d d' : A) :
    Q ε d * Z ε d d' * P ε d = TB ε d d' := by
  rw [Z_eq, TB_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply, Fin.sum_univ_four] <;>
    first | ring1 | linear_combination (-(d * d')) * hε

theorem isNilpotent_X {ε : A} (hε : ε * ε = 0) (c : A) : IsNilpotent (X ε c) := by
  refine ⟨4, ?_⟩
  have h2 : X ε c * X ε c = (c * ε) • (1 : Matrix (Fin 2) (Fin 2) A) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_two]
  have h4 : X ε c ^ 4 = (X ε c * X ε c) * (X ε c * X ε c) := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq]
  rw [h4, h2, smul_mul_smul_comm, Matrix.one_mul]
  have : c * ε * (c * ε) = c * c * (ε * ε) := by ring
  rw [this, hε, mul_zero, zero_smul]

theorem isNilpotent_L0 : IsNilpotent (L0 : Matrix (Fin 1) (Fin 1) A) := ⟨1, by simp [L0]⟩

theorem isNilpotent_Z {ε : A} (hε : ε * ε = 0) (d d' : A) : IsNilpotent (Z ε d d') :=
  isNilpotent_blk _ (isNilpotent_X hε d) (isNilpotent_X hε d')

theorem isNilpotent_R3 {ε : A} (hε : ε * ε = 0) (c : A) : IsNilpotent (R3 ε c) :=
  isNilpotent_blk _ isNilpotent_L0 (isNilpotent_X hε c)

/-- **The two flags.** An additive function with the same value `u` on `X(d)`, `X(d')`,
`X(d + d')` and `L₀` has `u + u = u + (u + u)` (flag 1 against flag 2 on `Z`). -/
theorem two_flags_sum {M : Type*} [AddCommMonoid M] (f : NilAdditive A M) {ε : A}
    (hε : ε * ε = 0) (d d' : A) (u : M) (hd : f.toFun 2 (X ε d) = u)
    (hd' : f.toFun 2 (X ε d') = u) (hdd : f.toFun 2 (X ε (d + d')) = u)
    (hL : f.toFun 1 L0 = u) : u + u = u + (u + u) := by
  have flag1 : f.toFun 4 (Z ε d d') = u + u := by
    have h := f.add 2 2 (X ε d) Cz (X ε d') (isNilpotent_X hε d) (isNilpotent_X hε d')
    rw [hd, hd'] at h
    exact h
  have hR : f.toFun 3 (R3 ε (d + d')) = u + u := by
    have h := f.add 1 2 L0 C2 (X ε (d + d')) isNilpotent_L0 (isNilpotent_X hε (d + d'))
    rw [hdd, hL] at h
    exact h
  have flag2 : f.toFun 4 (TB ε d d') = u + (u + u) := by
    have h := f.add 1 3 L0 C1 (R3 ε (d + d')) isNilpotent_L0 (isNilpotent_R3 hε (d + d'))
    rw [hR, hL] at h
    exact h
  have hc := f.conj 4 (Z ε d d') (P ε d) (Q ε d) (P_mul_Q ε d) (Q_mul_P ε d)
    (isNilpotent_Z hε d d')
  rw [Q_mul_Z_mul_P hε d d', flag2, flag1] at hc
  exact hc.symm

/-- **The two flags, cancellative form.** In a cancellative monoid the common value is `0`. -/
theorem two_flags {M : Type*} [AddCancelCommMonoid M] (f : NilAdditive A M) {ε : A}
    (hε : ε * ε = 0) (d d' : A) (u : M) (hd : f.toFun 2 (X ε d) = u)
    (hd' : f.toFun 2 (X ε d') = u) (hdd : f.toFun 2 (X ε (d + d')) = u)
    (hL : f.toFun 1 L0 = u) : u = 0 := by
  have h := two_flags_sum f hε d d' u hd hd' hdd hL
  have h' : u + u + 0 = u + u + u := by
    rw [add_zero, add_assoc u u u]
    exact h
  exact (add_left_cancel h').symm

section DualNumber

open TrivSqZeroExt

variable {F : Type*} [Field F]

/-- **F-55 W1 (one variable).** Over `A₁ = F[ε]/ε²` with `d, d', d + d'` nonzero in `F`, there is
no additive function on `Nil(A₁)`, with values in a cancellative monoid, equal to `g` on `S`:
it would take the value `u = g = 1 ≠ 0` on the transversal `X(c)` (`c ≠ 0`) and on `L₀`. -/
theorem no_additive_eq_g {M : Type*} [AddCancelCommMonoid M] (u : M) (hu : u ≠ 0) {d d' : F}
    (hd : d ≠ 0) (hd' : d' ≠ 0) (hdd : d + d' ≠ 0) :
    ¬ ∃ f : NilAdditive (DualNumber F) M,
      (∀ c : F, c ≠ 0 → f.toFun 2 (X DualNumber.eps (inl c)) = u) ∧ f.toFun 1 L0 = u := by
  rintro ⟨f, hX, hL⟩
  refine hu (two_flags f DualNumber.eps_mul_eps (inl d) (inl d') u (hX d hd) (hX d' hd') ?_ hL)
  rw [← inl_add]
  exact hX _ hdd

/-- **F-55 W1 over `ℚ`, `d = d' = 1`, `ℤ`-valued.** -/
theorem no_additive_eq_g_rat :
    ¬ ∃ f : NilAdditive (DualNumber ℚ) ℤ,
      (∀ c : ℚ, c ≠ 0 → f.toFun 2 (X DualNumber.eps (inl c)) = 1) ∧ f.toFun 1 L0 = 1 :=
  no_additive_eq_g (1 : ℤ) one_ne_zero one_ne_zero one_ne_zero (by norm_num)

/-- The reduction of `X(c)` mod `ε` is `J₂`: its kernel is the line of `f₂` (`g(X(c)) = 1`). -/
theorem kerRed_X (c : F) (v : Fin 2 → F) :
    (X (DualNumber.eps : DualNumber F) (inl c)).map fst *ᵥ v = 0 ↔ v 0 = 0 := by
  constructor
  · intro h
    have := congrFun h 1
    simpa [X, mulVec, dotProduct, Fin.sum_univ_two] using this
  · intro h
    ext i
    fin_cases i <;> simp [X, mulVec, dotProduct, Fin.sum_univ_two, h]

/-- The reduction of `L₀` is `0` (`g(L₀) = 1`). -/
theorem kerRed_L0 (v : Fin 1 → F) : (L0 : Matrix (Fin 1) (Fin 1) (DualNumber F)).map fst *ᵥ v = 0 := by
  ext i
  simp [L0, mulVec, dotProduct, Matrix.map_apply]

end DualNumber

end BSDTrackA.TwoFlags
