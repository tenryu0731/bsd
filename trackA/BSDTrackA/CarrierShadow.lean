import Mathlib

/-!
# The finite shadow of principle 38 (1) and lemma Y (L-31, from Y-01)

Campaign Y-01 (bsd-research/review/Y-01-machine-search.md §3) enumerated, over `𝔽₃` and `𝔽₅` in
dimension `≤ 4`, the sets of 16 linear-algebra axioms on `(V, N, β, A, U)` (`N` nilpotent, `β` a
non-degenerate bilinear form, `A` invertible, `U` a subspace) that **force** `N = 0`, and found
that the surviving minimal forcing sets are trivial contradictions or of type `D` (distinct
eigenvalues), `A` (algebraic / semisimple operator) or `P` (anisotropy, or non-degeneracy on
`ker N`, i.e. the claim itself).  Machine search proves nothing in general; this file proves the
surviving forcing sets **over every field (and every dimension) where they are true**, records the
exact hypotheses each proof needs, and gives a characteristic-2 counterexample to one of the
"trivial contradictions".

Axiom names (Y-01): `sym, alt, adjm, adjp, aniso, comm, twist, Areg, Ass, Aisom, Asplit, Uker,
Unondeg, Ufix, Upos, Npoly`.

* **Lemma Y** (`lemmaY`): if `A` is an isometry of `β` (with two-sided inverse `A'`), `N = p(A)`
  is nilpotent and `β` is left non-degenerate, then `β|ker N` non-degenerate forces `N = 0`.
  No field, no finite dimension and no symmetry of `β` are needed (`R` any commutative ring).
  This is the set `{Aisom, Uker, Unondeg, Npoly}` and generalises B-35
  (`BsdB.BaseDimension.nondeg_on_ker_iff`, the sets `{adjm/adjp, Uker, Unondeg}`).
* `{aniso, Aisom, Npoly}`: `eq_zero_of_aniso_isometry` (from lemma Y).
* `{adjm, aniso}`, `{adjp, aniso}`: `BsdB.BaseDimension.eq_zero_of_anisotropic` (B-35).
* `{Ass, Npoly}`: `eq_zero_of_semisimple_poly` (any field, finite dimension; no perfectness).
* `{Areg, Npoly}`: `eq_zero_of_squarefree_charpoly_poly` (`Areg` read as "charpoly squarefree
  over `F`", as in Y-01's script).
* `{comm, Areg}`: proved here only with `Asplit` (A diagonalisable over `F` with distinct
  eigenvalues): `eq_zero_of_commute_diagonal`.  The non-split case is not formalised.
* `{comm, twist}`, `{twist, Npoly}`: `eq_zero_of_comm_twist`, `eq_zero_of_twist_poly`.
* `{adjm, adjp}`: `eq_zero_of_adjm_adjp` needs `(2 : F) ≠ 0`.
* `{adjp, Aisom, Uker, Ufix, Npoly}` (listed by Y-01 as a trivial contradiction, proved there by
  hand only for unipotent `A`): **false in characteristic 2** (`Char2.witness`); Y-01 searched
  only `q = 3, 5, 7`.  The first step of the general proof, "Uker ∧ Ufix ∧ N nilpotent and
  commuting with A ⇒ A unipotent", is `unipotent_of_ker_fix`.

What is *not* formalised: the exhaustiveness claim ("no other minimal forcing set") — it is a
statement about a finite search range, not a theorem.  Linear algebra only; obstructions to
strategies, not progress on BSD.
-/

namespace BSDTrackA.CarrierShadow

open Polynomial

section Commute

variable {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]

/-- Polynomials in two commuting elements commute. -/
theorem commute_aeval {a b : S} (h : Commute a b) (p q : R[X]) :
    Commute (aeval a p) (aeval b q) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => rw [map_add]; exact h₁.add_left h₂
  | monomial n c =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ => rw [map_add]; exact h₁.add_right h₂
    | monomial m d =>
      rw [aeval_monomial, aeval_monomial]
      exact Commute.mul_left (Algebra.commute_algebraMap_left (R := R) c _)
        (Commute.mul_right (Algebra.commute_algebraMap_right (R := R) d _) (h.pow_pow n m))

end Commute

section LemmaY

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- For an isometry `A` of `β` with inverse `A'`: `β (A x) y = β x (A' y)`. -/
theorem isometry_adjoint (β : LinearMap.BilinForm R V) (A A' : Module.End R V)
    (hAA' : A * A' = 1) (hiso : ∀ x y, β (A x) (A y) = β x y) (x y : V) :
    β (A x) y = β x (A' y) := by
  have : A (A' y) = y := by rw [← mul_apply_eq_comp, hAA', one_apply_eq_self]
  rw [← hiso x (A' y), this]

/-- The adjoint of `p(A)` is `p(A⁻¹)`: `β (p(A) x) y = β x (p(A') y)`. -/
theorem aeval_adjoint (β : LinearMap.BilinForm R V) (A A' : Module.End R V)
    (hAA' : A * A' = 1) (hiso : ∀ x y, β (A x) (A y) = β x y) (p : R[X]) (x y : V) :
    β (aeval A p x) y = β x (aeval A' p y) := by
  have hpow : ∀ (n : ℕ) (x y : V), β ((A ^ n) x) y = β x ((A' ^ n) y) := by
    intro n
    induction n with
    | zero => intro x y; simp
    | succ n ih =>
      intro x y
      rw [pow_succ, pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih,
        isometry_adjoint β A A' hAA' hiso]
  induction p using Polynomial.induction_on' generalizing x y with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n c =>
    simp only [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply,
      LinearMap.map_smul, LinearMap.smul_apply, hpow]

/-- **Lemma Y** (Y-01 §3, generalising B-35): let `A` be an isometry of `β` with two-sided
inverse `A'`, and `N = p(A)` nilpotent.  If `β` is left non-degenerate and `β` restricted to
`ker N` is (left) non-degenerate, then `N = 0`.  Equivalently: a non-zero nilpotent polynomial in
an isometry has a degenerate restriction to its kernel. -/
theorem lemmaY (β : LinearMap.BilinForm R V) (A A' : Module.End R V)
    (hAA' : A * A' = 1) (hA'A : A' * A = 1) (hiso : ∀ x y, β (A x) (A y) = β x y)
    (p : R[X]) (hnil : IsNilpotent (aeval A p))
    (hβ : ∀ x, (∀ y, β x y = 0) → x = 0)
    (hker : ∀ w, aeval A p w = 0 → (∀ v, aeval A p v = 0 → β w v = 0) → w = 0) :
    aeval A p = 0 := by
  set N := aeval A p with hNdef
  set N' := aeval A' p with hN'def
  have hiso' : ∀ x y, β (A' x) (A' y) = β x y := by
    intro x y
    rw [← hiso (A' x) (A' y), ← mul_apply_eq_comp, ← mul_apply_eq_comp, hAA',
      one_apply_eq_self, one_apply_eq_self]
  -- `β (N' z) v = β z (N v)`
  have hadj' : ∀ z v, β (N' z) v = β z (N v) := aeval_adjoint β A' A hA'A hiso' p
  have hcomm : N * N' = N' * N :=
    (commute_aeval (R := R) (Commute.symm (by rw [Commute, SemiconjBy, hAA', hA'A])) p p).eq
  -- `ker N ∩ im N' = 0`
  have hinj : ∀ z, N (N' z) = 0 → N' z = 0 := by
    intro z hz
    refine hker _ hz fun v hv => ?_
    rw [hadj', hv, map_zero]
  have hk : ∀ (k : ℕ) (z : V), (N ^ k) (N' z) = 0 → N' z = 0 := by
    intro k
    induction k with
    | zero => intro z hz; simpa using hz
    | succ k ih =>
      intro z hz
      have h1 : (N ^ k) (N' (N z)) = 0 := by
        rw [← mul_apply_eq_comp N' N, ← hcomm, mul_apply_eq_comp, ← mul_apply_eq_comp,
          ← pow_succ]
        exact hz
      exact hinj z (by rw [← mul_apply_eq_comp, hcomm, mul_apply_eq_comp]; exact ih _ h1)
  obtain ⟨m, hm⟩ := hnil
  have hN' : ∀ z, N' z = 0 := fun z => hk m z (by rw [hm, LinearMap.zero_apply])
  ext x
  rw [LinearMap.zero_apply]
  apply hβ
  intro y
  rw [aeval_adjoint β A A' hAA' hiso p, hN' y, map_zero]

/-- `{aniso, Aisom, Npoly}` forces `N = 0`: an anisotropic form admits no non-zero nilpotent
polynomial in an isometry. -/
theorem eq_zero_of_aniso_isometry (β : LinearMap.BilinForm R V) (A A' : Module.End R V)
    (hAA' : A * A' = 1) (hA'A : A' * A = 1) (hiso : ∀ x y, β (A x) (A y) = β x y)
    (p : R[X]) (hnil : IsNilpotent (aeval A p)) (haniso : ∀ x, β x x = 0 → x = 0) :
    aeval A p = 0 :=
  lemmaY β A A' hAA' hA'A hiso p hnil (fun x hx => haniso x (hx x))
    (fun w hw hwv => haniso w (hwv w hw))

end LemmaY

section Field

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- `{comm, twist}`: `AN = NA` and `AN = c·NA` with `c ≠ 1`, `A` invertible, force `N = 0`. -/
theorem eq_zero_of_comm_twist (A A' N : Module.End F V) (hA'A : A * A' = 1) (c : F) (hc : c ≠ 1)
    (hcomm : A * N = N * A) (htw : A * N = c • (N * A)) : N = 0 := by
  have h1 : (1 - c) • (N * A) = 0 := by rw [sub_smul, one_smul, ← htw, hcomm, sub_self]
  have h2 : N * A = 0 := (smul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hc.symm)
  calc N = N * A * A' := by rw [mul_assoc, hA'A, mul_one]
    _ = 0 := by rw [h2, zero_mul]

/-- `{twist, Npoly}`: a polynomial in `A` commutes with `A`, so the twist relation forces 0. -/
theorem eq_zero_of_twist_poly (A A' : Module.End F V) (hA'A : A * A' = 1) (c : F) (hc : c ≠ 1)
    (p : F[X]) (htw : A * aeval A p = c • (aeval A p * A)) : aeval A p = 0 := by
  have hcomm : A * aeval A p = aeval A p * A := by
    have := (commute_aeval (R := F) (Commute.refl A) X p).eq
    simpa using this
  exact eq_zero_of_comm_twist A A' _ hA'A c hc hcomm htw

/-- `{adjm, adjp}` forces `N = 0` when `2 ≠ 0` and `β` is right non-degenerate (no nilpotency
needed).  In characteristic 2 the two axioms coincide and the set does not force anything
(`Char2.adj_witness`). -/
theorem eq_zero_of_adjm_adjp (β : LinearMap.BilinForm F V) (N : Module.End F V)
    (h2 : (2 : F) ≠ 0) (hβ : ∀ y, (∀ x, β x y = 0) → y = 0)
    (hm : ∀ x y, β (N x) y = -β x (N y)) (hp : ∀ x y, β (N x) y = β x (N y)) : N = 0 := by
  ext y
  rw [LinearMap.zero_apply]
  apply hβ
  intro x
  have h := (hm x y).symm.trans (hp x y)
  have h' : (2 : F) * β x (N y) = 0 := by linear_combination -h
  exact (mul_eq_zero.mp h').resolve_left h2

/-- `{Ass, Npoly}`: a nilpotent polynomial in a semisimple endomorphism is 0.  Any field (no
perfectness), finite dimension. -/
theorem eq_zero_of_semisimple_poly [FiniteDimensional F V] (A : Module.End F V)
    (hA : A.IsSemisimple) (p : F[X]) (hnil : IsNilpotent (aeval A p)) : aeval A p = 0 :=
  Module.End.eq_zero_of_isNilpotent_isSemisimple hnil (hA.aeval p)

/-- `{Areg, Npoly}` (`Areg` = characteristic polynomial squarefree over `F`). -/
theorem eq_zero_of_squarefree_charpoly_poly [FiniteDimensional F V] (A : Module.End F V)
    (hA : Squarefree (LinearMap.charpoly A)) (p : F[X]) (hnil : IsNilpotent (aeval A p)) :
    aeval A p = 0 :=
  eq_zero_of_semisimple_poly A
    (Module.End.isSemisimple_of_squarefree_aeval_eq_zero hA (LinearMap.aeval_self_charpoly A))
    p hnil

/-- First step for `{adjp, Aisom, Uker, Ufix, Npoly}` (closing the gap "hand proof only for
unipotent `A`" of Y-01 §3): if `N` is nilpotent, commutes with `A`, and `A` fixes `ker N`, then
`A` is unipotent. -/
theorem unipotent_of_ker_fix (A N : Module.End F V) (hcomm : A * N = N * A)
    (hfix : ∀ v, N v = 0 → A v = v) (m : ℕ) (hm : N ^ m = 0) : (A - 1) ^ m = 0 := by
  have hc : Commute (A - 1) N := (Commute.sub_left hcomm (Commute.one_left N))
  have key : ∀ (k : ℕ) (v : V), (N ^ k) v = 0 → ((A - 1) ^ k) v = 0 := by
    intro k
    induction k with
    | zero => intro v hv; simpa using hv
    | succ k ih =>
      intro v hv
      have h1 : ((A - 1) ^ k) (N v) = 0 := ih _ (by rw [← mul_apply_eq_comp, ← pow_succ]; exact hv)
      have h2 : N (((A - 1) ^ k) v) = 0 := by
        rw [← mul_apply_eq_comp, ← (hc.pow_left k).eq, mul_apply_eq_comp, h1]
      have h3 : (A - 1) (((A - 1) ^ k) v) = 0 := by
        rw [LinearMap.sub_apply, hfix _ h2, one_apply_eq_self, sub_self]
      rw [pow_succ', mul_apply_eq_comp, h3]
  ext v
  exact key m v (by rw [hm, LinearMap.zero_apply])

end Field

/-- `{comm, Areg, Asplit}` (type `D`, split case): a nilpotent matrix commuting with a diagonal
matrix with pairwise distinct entries is 0. -/
theorem eq_zero_of_commute_diagonal {F n : Type*} [Field F] [Fintype n]
    [DecidableEq n] (d : n → F) (hd : Function.Injective d) (N : Matrix n n F)
    (hc : Matrix.diagonal d * N = N * Matrix.diagonal d) (hnil : IsNilpotent N) : N = 0 := by
  have hoff : ∀ i j, i ≠ j → N i j = 0 := by
    intro i j hij
    have h := congrFun (congrFun hc i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    have : (d i - d j) * N i j = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr fun h' => hij (hd h'))
  have hdiag : N = Matrix.diagonal fun i => N i i := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [hoff i j hij, Matrix.diagonal_apply_ne _ hij]
  obtain ⟨m, hm⟩ := hnil
  rw [hdiag, Matrix.diagonal_pow] at hm
  rw [hdiag]
  ext i j
  have : N i i ^ m = 0 := by simpa using congrFun (congrFun hm i) i
  by_cases hij : i = j
  · subst hij; simp [pow_eq_zero_iff'.mp this |>.1]
  · simp [Matrix.diagonal_apply_ne _ hij]

/-- The same for a diagonalisable `A = P · diag(d) · Q` (`PQ = QP = 1`). -/
theorem eq_zero_of_commute_diagonalizable {F n : Type*} [Field F] [Fintype n]
    [DecidableEq n] (d : n → F) (hd : Function.Injective d) (P Q N : Matrix n n F)
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hc : (P * Matrix.diagonal d * Q) * N = N * (P * Matrix.diagonal d * Q))
    (hnil : IsNilpotent N) : N = 0 := by
  have hc' : Matrix.diagonal d * (Q * N * P) = (Q * N * P) * Matrix.diagonal d := by
    calc Matrix.diagonal d * (Q * N * P)
        = Q * ((P * Matrix.diagonal d * Q) * N) * P := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Q P, hQP, Matrix.one_mul]
      _ = Q * (N * (P * Matrix.diagonal d * Q)) * P := by rw [hc]
      _ = (Q * N * P) * Matrix.diagonal d := by
          simp only [Matrix.mul_assoc]; rw [hQP, Matrix.mul_one]
  have hnil' : IsNilpotent (Q * N * P) := by
    obtain ⟨m, hm⟩ := hnil
    refine ⟨m, ?_⟩
    have : ∀ k : ℕ, (Q * N * P) ^ (k + 1) = Q * N ^ (k + 1) * P := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih, pow_succ N (k + 1)]
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P Q, hPQ, Matrix.one_mul]
    rcases m with _ | m
    · simp only [pow_zero] at hm ⊢
      have : (1 : Matrix n n F) = Q * 1 * P := by rw [Matrix.mul_one, hQP]
      rw [this, hm]; simp
    · rw [this, hm]; simp
  have h0 := eq_zero_of_commute_diagonal d hd _ hc' hnil'
  calc N = P * (Q * N * P) * Q := by
        simp only [Matrix.mul_assoc]; rw [hPQ, Matrix.mul_one, ← Matrix.mul_assoc, hPQ,
          Matrix.one_mul]
    _ = 0 := by rw [h0]; simp

/-! ### Characteristic 2: two of Y-01's "trivial contradictions" need `char ≠ 2`

Y-01 searched `q = 3, 5, 7` only.  Over `𝔽₂`, with `β(x, y) = xᵀ J y`, `J = [[0,1],[1,0]]`: -/

namespace Char2

/-- The hyperbolic form (also the swap isometry). -/
def J : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 0]

/-- `N = A + 1` for the swap `A = J`. -/
def N : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 1; 1, 1]

/-- **Counterexample to `{adjp, Aisom, Uker, Ufix, Npoly}` forcing `N = 0` in characteristic 2.**
`β` non-degenerate (`J² = 1`), `A = J` an isometry with `A² = 1`, `N = A + 1 ∈ 𝔽₂[A]` non-zero
nilpotent and self-adjoint, and `A` fixes `U = ker N`. -/
theorem witness :
    J * J = 1 ∧ J.transpose * J * J = J ∧ N = J + 1 ∧ N ≠ 0 ∧ N * N = 0 ∧
      N.transpose * J = J * N ∧ ∀ v : Fin 2 → ZMod 2, N.mulVec v = 0 → J.mulVec v = v := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- `{adjm, adjp}` does not force `N = 0` in characteristic 2: `N = [[0,1],[0,0]]`. -/
theorem adj_witness :
    (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)).transpose * J =
        J * !![0, 1; 0, 0] ∧
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)).transpose * J =
        -(J * !![0, 1; 0, 0]) ∧
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)) ≠ 0 ∧
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)) * !![0, 1; 0, 0] = 0 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

end Char2
