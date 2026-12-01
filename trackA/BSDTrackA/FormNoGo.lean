import Mathlib

/-!
# Form-comparison no-go: isotropic Jordan chains (L-04, generalizing X-04)

Campaign X-04 (log `X112`) showed in the experimental zone that a comparison of the two sides of
BSD through *bilinear forms* fails when `rank = ord ≥ 2`: the point side carries the positive
definite Néron–Tate form on `E(ℚ) ⊗ ℝ`, while on the `L` side every invariant form on the
commutative germ `ℝ{u}/(Λ)` is a trace form `φ (a * b)`, which vanishes on a square-zero ideal.
Campaign S-10 (note 1 of `review/S-10-tickets.md`) observed that commutativity is not needed: what
kills the comparison is a nilpotent operator `N` with a Jordan chain of length `r`, together with
any form for which `N` is self-adjoint or skew-adjoint (more generally `β (N x) y = ε β x (N y)`
for some scalar `ε`). Then `⟨N^a v, N^b v⟩ = ε^a ⟨v, N^(a+b) v⟩ = 0` for `a + b ≥ r`, so the
`⌊r/2⌋`-dimensional span of the second half of the chain is totally isotropic.

This file is the main-line (assumption-free) version, promoted from
`experimental/BsdExp/FormComparison.lean` (PR #109):

* `finrank_add_finrank_le_of_isotropic` — core bound. If a positive definite `(W, h)` maps into
  `V` with `q (f x) = h x` and `q` vanishes on a subspace `U`, then `dim W + dim U ≤ dim V`.
  Here `q` is any function (no bilinearity, symmetry or nondegeneracy is used).
* `linearIndependent_jordan_chain` — `w, N w, …, N^(m-1) w` are independent when
  `N^m w = 0 ≠ N^(m-1) w`.
* `finrank_add_half_le_of_jordan_chain` — **general no-go.** For any bilinear form `β` on `V` with
  `β (N x) y = ε * β x (N y)` and any Jordan chain of `N` of length `r`,
  `dim W + ⌊r/2⌋ ≤ dim V`. No commutativity: `N` may be the action of one element of a
  non-commutative algebra.
* `no_isometry_of_jordan_chain` — with `dim W = dim V` (i.e. `rank = ord`) and `r ≥ 2`, no such
  comparison exists.
* `finrank_le_ceil_half_of_jordan_block` — if the `L` side is one Jordan block (`dim V = r = ord`,
  the source `M1` of `walls-map.md`), then `rank ≤ ⌈ord/2⌉`.
* Commutative case (the X-04 statements): `finrank_add_finrank_le_of_isometry`,
  `no_isometry_of_sq_zero`, `no_isometry_truncated`, and the sharp
  `finrank_add_half_le_truncated` (`rank ≤ ⌈ord/2⌉` for every trace form on `ℝ[X]/(X^n)`),
  which X-04 had only on paper.

None of these statements uses a conjecture; they are obstructions to a strategy, not progress on
BSD itself.
-/

namespace BSDTrackA.FormNoGo

open Module

section Core

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Core bound.** Let `h` be positive definite on `W` (the Néron–Tate height on `E(ℚ) ⊗ ℝ`),
`f : W → V` linear and `q : V → ℝ` any function with `q (f x) = h x`. If `q` vanishes on a
subspace `U`, then `dim W + dim U ≤ dim V`. -/
theorem finrank_add_finrank_le_of_isotropic
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] [FiniteDimensional ℝ V]
    (h : W → ℝ) (hpos : ∀ x, x ≠ 0 → 0 < h x)
    (q : V → ℝ) (f : W →ₗ[ℝ] V) (hf : ∀ x, q (f x) = h x)
    (U : Submodule ℝ V) (hU : ∀ u ∈ U, q u = 0) :
    finrank ℝ W + finrank ℝ U ≤ finrank ℝ V := by
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    by_contra hx0
    have h1 := hpos x hx0
    rw [← hf x, LinearMap.mem_ker.1 hx, hU 0 U.zero_mem] at h1
    exact lt_irrefl _ h1
  have hPJ : LinearMap.range f ⊓ U = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    rw [Submodule.mem_inf] at hy
    obtain ⟨hyP, hyU⟩ := hy
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.1 hyP
    have h0 : h x = 0 := by
      rw [← hf x]
      exact hU _ hyU
    by_contra hne
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hne (map_zero f)
    have h1 := hpos x hx0
    rw [h0] at h1
    exact lt_irrefl _ h1
  have hP : finrank ℝ (LinearMap.range f) = finrank ℝ W := LinearMap.finrank_range_of_inj hinj
  have key := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) U
  have hbot : finrank ℝ (⊥ : Submodule ℝ V) = 0 := by simp
  rw [hPJ, hbot, add_zero] at key
  have hle : finrank ℝ (↥(LinearMap.range f ⊔ U)) ≤ finrank ℝ V := Submodule.finrank_le _
  omega

end Core

section Chain

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A Jordan chain `w, N w, …, N^(m-1) w` with `N^m w = 0 ≠ N^(m-1) w` is linearly independent. -/
theorem linearIndependent_jordan_chain (N : Module.End K V) (w : V) (m : ℕ)
    (hm : (N ^ m) w = 0) (hne : 0 < m → (N ^ (m - 1)) w ≠ 0) :
    LinearIndependent K (fun i : Fin m => (N ^ (i : ℕ)) w) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hcon
  push_neg at hcon
  obtain ⟨i, hi, hmin⟩ : ∃ i, g i ≠ 0 ∧ ∀ j, g j ≠ 0 → (i : ℕ) ≤ j := by
    let s := Finset.univ.filter (fun j => g j ≠ 0)
    have hs : s.Nonempty := by
      obtain ⟨j, hj⟩ := hcon
      exact ⟨j, by simp [s, hj]⟩
    refine ⟨s.min' hs, (Finset.mem_filter.1 (s.min'_mem hs)).2, fun j hj => ?_⟩
    have := s.min'_le j (by simp [s, hj])
    exact this
  have him : (i : ℕ) < m := i.isLt
  have key := congrArg (N ^ (m - 1 - (i : ℕ))) hg
  rw [map_sum, map_zero] at key
  have hterm : ∀ j : Fin m, (N ^ (m - 1 - (i : ℕ))) (g j • (N ^ (j : ℕ)) w) =
      if j = i then g i • (N ^ (m - 1)) w else 0 := by
    intro j
    rw [map_smul, ← Module.End.mul_apply, ← pow_add]
    split_ifs with hji
    · rw [hji, show m - 1 - (i : ℕ) + (i : ℕ) = m - 1 by omega]
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hlt | hgt
      · have hgj : g j = 0 := by
          by_contra hgj
          have := hmin j hgj
          omega
        rw [hgj, zero_smul]
      · have hz : (N ^ (m - 1 - (i : ℕ) + (j : ℕ))) w = 0 := by
          have he : m - 1 - (i : ℕ) + (j : ℕ) = (m - 1 - (i : ℕ) + (j : ℕ) - m) + m := by omega
          rw [he, pow_add, Module.End.mul_apply, hm, map_zero]
        rw [hz, smul_zero]
  rw [Finset.sum_eq_single i (fun j _ hji => by rw [hterm j, if_neg hji])
    (fun h => absurd (Finset.mem_univ i) h), hterm i, if_pos rfl] at key
  exact hi ((smul_eq_zero.1 key).resolve_right (hne (by omega)))

/-- `β (N^a x) y = ε^a β x (N^a y)` when `β (N x) y = ε β x (N y)`. -/
theorem bilin_pow_apply (β : LinearMap.BilinForm K V) (N : Module.End K V) (ε : K)
    (hN : ∀ x y, β (N x) y = ε * β x (N y)) (a : ℕ) (x y : V) :
    β ((N ^ a) x) y = ε ^ a * β x ((N ^ a) y) := by
  induction a generalizing x y with
  | zero => simp
  | succ a ih =>
    have h1 : (N ^ (a + 1)) x = (N ^ a) (N x) := by rw [pow_succ, Module.End.mul_apply]
    have h2 : (N ^ (a + 1)) y = N ((N ^ a) y) := by rw [pow_succ', Module.End.mul_apply]
    rw [h1, h2, ih, hN]
    ring

/-- A bilinear form vanishing on pairs of generators vanishes on their span. -/
theorem bilin_eq_zero_of_mem_span (β : LinearMap.BilinForm K V) {S : Set V}
    (hS : ∀ s ∈ S, ∀ t ∈ S, β s t = 0) {x y : V}
    (hx : x ∈ Submodule.span K S) (hy : y ∈ Submodule.span K S) : β x y = 0 := by
  have h1 : ∀ s ∈ S, Submodule.span K S ≤ LinearMap.ker (β s) := fun s hs =>
    Submodule.span_le.2 fun t ht => by
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      exact hS s hs t ht
  have h2 : Submodule.span K S ≤ LinearMap.ker (β.flip y) :=
    Submodule.span_le.2 fun s hs => by
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.flip_apply]
      exact LinearMap.mem_ker.1 (h1 s hs hy)
  have := h2 hx
  rwa [LinearMap.mem_ker, LinearMap.flip_apply] at this

/-- **The second half of a Jordan chain is totally isotropic.** If `N^r v = 0`,
`β (N x) y = ε β x (N y)` and `w = N^k v` with `2 k ≥ r`, then `β` vanishes on the span of
`w, N w, …, N^(m-1) w` (for every `m`). -/
theorem isotropic_span_jordan_chain (β : LinearMap.BilinForm K V) (N : Module.End K V) (ε : K)
    (hN : ∀ x y, β (N x) y = ε * β x (N y)) (v : V) (r k m : ℕ) (hr : (N ^ r) v = 0)
    (hk : r ≤ 2 * k) {x y : V}
    (hx : x ∈ Submodule.span K (Set.range fun i : Fin m => (N ^ (i : ℕ)) ((N ^ k) v)))
    (hy : y ∈ Submodule.span K (Set.range fun i : Fin m => (N ^ (i : ℕ)) ((N ^ k) v))) :
    β x y = 0 := by
  refine bilin_eq_zero_of_mem_span β ?_ hx hy
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  show β ((N ^ (i : ℕ)) ((N ^ k) v)) ((N ^ (j : ℕ)) ((N ^ k) v)) = 0
  rw [← Module.End.mul_apply, ← pow_add, ← Module.End.mul_apply, ← pow_add,
    bilin_pow_apply β N ε hN, ← Module.End.mul_apply, ← pow_add]
  have hz : (N ^ ((i : ℕ) + k + ((j : ℕ) + k))) v = 0 := by
    have he : (i : ℕ) + k + ((j : ℕ) + k) = ((i : ℕ) + k + ((j : ℕ) + k) - r) + r := by omega
    rw [he, pow_add, Module.End.mul_apply, hr, map_zero]
  rw [hz, map_zero, mul_zero]

end Chain

section JordanNoGo

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- **General form-comparison no-go (no commutativity).** Let `(W, h)` be positive definite
(`E(ℚ) ⊗ ℝ` with the Néron–Tate height) and let the `L` side be a real space `V` with an
operator `N` and a bilinear form `β` such that `β (N x) y = ε * β x (N y)` (`N` self-adjoint for
`ε = 1`, skew-adjoint for `ε = -1`; `N` may be the action of an element of a non-commutative
algebra). If `N` has a Jordan chain of length `r` (`N^r v = 0`, `N^(r-1) v ≠ 0`) and
`f : W → V` satisfies `β (f x) (f x) = h x`, then `dim W + ⌊r/2⌋ ≤ dim V`. -/
theorem finrank_add_half_le_of_jordan_chain
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (h : W → ℝ) (hpos : ∀ x, x ≠ 0 → 0 < h x)
    (β : LinearMap.BilinForm ℝ V) (N : Module.End ℝ V) (ε : ℝ)
    (hN : ∀ x y, β (N x) y = ε * β x (N y))
    (f : W →ₗ[ℝ] V) (hf : ∀ x, β (f x) (f x) = h x)
    (v : V) (r : ℕ) (hr : (N ^ r) v = 0) (hr' : (N ^ (r - 1)) v ≠ 0) :
    finrank ℝ W + r / 2 ≤ finrank ℝ V := by
  set k := r - r / 2 with hkdef
  set m := r / 2 with hmdef
  set w := (N ^ k) v with hw
  have hwm : (N ^ m) w = 0 := by
    rw [hw, ← Module.End.mul_apply, ← pow_add]
    have : m + k = r := by omega
    rw [this, hr]
  have hwne : 0 < m → (N ^ (m - 1)) w ≠ 0 := by
    intro hm0
    rw [hw, ← Module.End.mul_apply, ← pow_add]
    have : m - 1 + k = r - 1 := by omega
    rw [this]
    exact hr'
  have hli := linearIndependent_jordan_chain N w m hwm hwne
  set U := Submodule.span ℝ (Set.range fun i : Fin m => (N ^ (i : ℕ)) w) with hU
  have hUdim : finrank ℝ U = m := by
    rw [hU, finrank_span_eq_card hli, Fintype.card_fin]
  have hiso : ∀ u ∈ U, β u u = 0 := fun u hu =>
    isotropic_span_jordan_chain β N ε hN v r k m hr (by omega) hu hu
  have := finrank_add_finrank_le_of_isotropic h hpos (fun y => β y y) f hf U hiso
  omega

/-- **No form comparison when `rank = ord` and `N` has a Jordan chain of length `≥ 2`.** -/
theorem no_isometry_of_jordan_chain
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (hdim : finrank ℝ W = finrank ℝ V)
    (h : W → ℝ) (hpos : ∀ x, x ≠ 0 → 0 < h x)
    (β : LinearMap.BilinForm ℝ V) (N : Module.End ℝ V) (ε : ℝ)
    (hN : ∀ x y, β (N x) y = ε * β x (N y))
    (f : W →ₗ[ℝ] V) (hf : ∀ x, β (f x) (f x) = h x)
    (v : V) (r : ℕ) (hr2 : 2 ≤ r) (hr : (N ^ r) v = 0) (hr' : (N ^ (r - 1)) v ≠ 0) : False := by
  have := finrank_add_half_le_of_jordan_chain h hpos β N ε hN f hf v r hr hr'
  omega

/-- **One Jordan block (`M1`): `rank ≤ ⌈ord/2⌉`.** If the `L` side `V` of dimension `ord` carries
an `N` with a Jordan chain of length `ord` (a single Jordan block), then a form-preserving
comparison from a positive definite `W` forces `dim W ≤ ord - ⌊ord/2⌋ = ⌈ord/2⌉`. -/
theorem finrank_le_ceil_half_of_jordan_block
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (h : W → ℝ) (hpos : ∀ x, x ≠ 0 → 0 < h x)
    (β : LinearMap.BilinForm ℝ V) (N : Module.End ℝ V) (ε : ℝ)
    (hN : ∀ x y, β (N x) y = ε * β x (N y))
    (f : W →ₗ[ℝ] V) (hf : ∀ x, β (f x) (f x) = h x)
    (v : V) (hr : (N ^ finrank ℝ V) v = 0) (hr' : (N ^ (finrank ℝ V - 1)) v ≠ 0) :
    finrank ℝ W ≤ finrank ℝ V - finrank ℝ V / 2 := by
  have := finrank_add_half_le_of_jordan_chain h hpos β N ε hN f hf v (finrank ℝ V) hr hr'
  omega

end JordanNoGo

section Commutative

variable {B : Type*} [CommRing B] [Algebra ℝ B]

/-- A trace form `φ (a * b)` vanishes on a square-zero ideal. -/
theorem trace_form_eq_zero_of_mem {I : Ideal B} (hI : I * I = ⊥) (φ : B →ₗ[ℝ] ℝ)
    {a b : B} (ha : a ∈ I) (hb : b ∈ I) : φ (a * b) = 0 := by
  have h : a * b ∈ I * I := Ideal.mul_mem_mul ha hb
  rw [hI, Ideal.mem_bot] at h
  rw [h, map_zero]

/-- **Commutative case (X-04).** For a trace form on a finite-dimensional commutative algebra and a
square-zero ideal `I`, `dim W + dim I ≤ dim B`. -/
theorem finrank_add_finrank_le_of_isometry
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] [FiniteDimensional ℝ B]
    (h : W → ℝ) (hpos : ∀ x, x ≠ 0 → 0 < h x)
    (φ : B →ₗ[ℝ] ℝ) (f : W →ₗ[ℝ] B) (hf : ∀ x, φ (f x * f x) = h x)
    (I : Ideal B) (hI : I * I = ⊥) :
    finrank ℝ W + finrank ℝ (I.restrictScalars ℝ) ≤ finrank ℝ B :=
  finrank_add_finrank_le_of_isotropic h hpos (fun b => φ (b * b)) f hf (I.restrictScalars ℝ)
    (fun _ hu => trace_form_eq_zero_of_mem hI φ hu hu)

/-- A nonzero ideal has positive real dimension. -/
theorem one_le_finrank_of_ne_bot [FiniteDimensional ℝ B] {I : Ideal B} (hne : I ≠ ⊥) :
    1 ≤ finrank ℝ (I.restrictScalars ℝ) := by
  obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have haJ : a ∈ I.restrictScalars ℝ := haI
  have hspan : (ℝ ∙ a) ≤ I.restrictScalars ℝ :=
    (Submodule.span_singleton_le_iff_mem a _).2 haJ
  have h1 : finrank ℝ (ℝ ∙ a) = 1 := finrank_span_singleton ha0
  have h2 := Submodule.finrank_mono hspan
  omega

/-- No form comparison when `rank = ord` and the germ has a nonzero square-zero ideal. -/
theorem no_isometry_of_sq_zero
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] [FiniteDimensional ℝ B]
    (hdim : finrank ℝ W = finrank ℝ B)
    (h : W → ℝ) (hpos : ∀ x, x ≠ 0 → 0 < h x)
    (φ : B →ₗ[ℝ] ℝ) (f : W →ₗ[ℝ] B) (hf : ∀ x, φ (f x * f x) = h x)
    (I : Ideal B) (hI : I * I = ⊥) (hne : I ≠ ⊥) : False := by
  have h1 := finrank_add_finrank_le_of_isometry h hpos φ f hf I hI
  have h2 := one_le_finrank_of_ne_bot hne
  omega

end Commutative

section Germ

open Polynomial

/-- The truncated germ `ℝ[X]/(X^n)` (model of `ℝ{u}/(Λ)` with `ord = n`) has real dimension `n`. -/
theorem finrank_truncated (n : ℕ) :
    finrank ℝ (AdjoinRoot (X ^ n : ℝ[X])) = n := by
  rw [(AdjoinRoot.powerBasis' (monic_X_pow n)).finrank, AdjoinRoot.powerBasis'_dim,
    natDegree_X_pow]

instance finiteDimensional_truncated (n : ℕ) :
    FiniteDimensional ℝ (AdjoinRoot (X ^ n : ℝ[X])) :=
  (AdjoinRoot.powerBasis' (monic_X_pow n)).finite

/-- The ideal `(X^(n-1))` of `ℝ[X]/(X^n)`. -/
noncomputable def germIdeal (n : ℕ) : Ideal (AdjoinRoot (X ^ n : ℝ[X])) :=
  Ideal.span {AdjoinRoot.mk (X ^ n) (X ^ (n - 1))}

/-- For `n ≥ 2` the ideal `(X^(n-1))` of `ℝ[X]/(X^n)` is square-zero. -/
theorem germIdeal_mul_self (n : ℕ) (hn : 2 ≤ n) : germIdeal n * germIdeal n = ⊥ := by
  have hsq : (AdjoinRoot.mk (X ^ n) (X ^ (n - 1)) : AdjoinRoot (X ^ n : ℝ[X])) *
      AdjoinRoot.mk (X ^ n) (X ^ (n - 1)) = 0 := by
    rw [← map_mul, AdjoinRoot.mk_eq_zero, ← pow_add]
    exact pow_dvd_pow X (by omega)
  rw [germIdeal, Ideal.span_singleton_mul_span_singleton, hsq, Ideal.span_singleton_eq_bot]

/-- `X^k ≠ 0` in `ℝ[X]/(X^n)` for `k < n`. -/
theorem mk_X_pow_ne_zero (n k : ℕ) (hk : k < n) :
    (AdjoinRoot.mk (X ^ n) (X ^ k) : AdjoinRoot (X ^ n : ℝ[X])) ≠ 0 := by
  rw [Ne, AdjoinRoot.mk_eq_zero]
  intro hdvd
  have hne : (X ^ k : ℝ[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  have hdeg := natDegree_le_of_dvd hdvd hne
  rw [natDegree_X_pow, natDegree_X_pow] at hdeg
  omega

/-- For `n ≥ 1` the ideal `(X^(n-1))` of `ℝ[X]/(X^n)` is nonzero. -/
theorem germIdeal_ne_bot (n : ℕ) (hn : 1 ≤ n) : germIdeal n ≠ ⊥ := by
  rw [germIdeal, Ne, Ideal.span_singleton_eq_bot]
  exact mk_X_pow_ne_zero n (n - 1) (by omega)

/-- **BSD form (X-04): no form-preserving comparison for `rank = ord ≥ 2`** on the germ model
`ℝ[X]/(X^n)`, for any trace form `φ` (in particular the residue form). -/
theorem no_isometry_truncated (n : ℕ) (hn : 2 ≤ n)
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] (hdim : finrank ℝ W = n)
    (h : W → ℝ) (hpos : ∀ x, x ≠ 0 → 0 < h x)
    (φ : AdjoinRoot (X ^ n : ℝ[X]) →ₗ[ℝ] ℝ) (f : W →ₗ[ℝ] AdjoinRoot (X ^ n : ℝ[X]))
    (hf : ∀ x, φ (f x * f x) = h x) : False := by
  exact no_isometry_of_sq_zero (by rw [hdim, finrank_truncated]) h hpos φ f hf (germIdeal n)
    (germIdeal_mul_self n hn) (germIdeal_ne_bot n (by omega))

/-- **Sharp germ bound: `rank ≤ ⌈ord/2⌉`.** For every trace form `φ` on `ℝ[X]/(X^n)` and every
form-preserving `f` from a positive definite `W`, `dim W + ⌊n/2⌋ ≤ n`. This is the Jordan-chain
no-go with `N` = multiplication by `X` (self-adjoint for the trace form) and `v = 1`. -/
theorem finrank_add_half_le_truncated (n : ℕ)
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (h : W → ℝ) (hpos : ∀ x, x ≠ 0 → 0 < h x)
    (φ : AdjoinRoot (X ^ n : ℝ[X]) →ₗ[ℝ] ℝ) (f : W →ₗ[ℝ] AdjoinRoot (X ^ n : ℝ[X]))
    (hf : ∀ x, φ (f x * f x) = h x) : finrank ℝ W + n / 2 ≤ n := by
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · have h0 := finrank_add_finrank_le_of_isotropic h hpos (fun b => φ (b * b)) f hf ⊥
      (fun u hu => by rw [Submodule.mem_bot] at hu; simp [hu])
    rw [finrank_truncated] at h0
    omega
  have hβ : ∀ a b : AdjoinRoot (X ^ n : ℝ[X]),
      (LinearMap.mul ℝ (AdjoinRoot (X ^ n : ℝ[X]))).compr₂ φ a b = φ (a * b) := fun _ _ => rfl
  have hNpow : ∀ k : ℕ,
      (LinearMap.mulLeft ℝ (AdjoinRoot.mk (X ^ n) X : AdjoinRoot (X ^ n : ℝ[X])) ^ k) 1 =
        AdjoinRoot.mk (X ^ n) (X ^ k) := by
    intro k
    rw [LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, mul_one, ← map_pow]
  have hN : ∀ a b : AdjoinRoot (X ^ n : ℝ[X]),
      (LinearMap.mul ℝ (AdjoinRoot (X ^ n : ℝ[X]))).compr₂ φ
        (LinearMap.mulLeft ℝ (AdjoinRoot.mk (X ^ n) X : AdjoinRoot (X ^ n : ℝ[X])) a) b =
      1 * (LinearMap.mul ℝ (AdjoinRoot (X ^ n : ℝ[X]))).compr₂ φ a
        (LinearMap.mulLeft ℝ (AdjoinRoot.mk (X ^ n) X : AdjoinRoot (X ^ n : ℝ[X])) b) := by
    intro a b
    rw [hβ, hβ, one_mul, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply]
    congr 1
    ring
  have h1 := finrank_add_half_le_of_jordan_chain h hpos
    ((LinearMap.mul ℝ (AdjoinRoot (X ^ n : ℝ[X]))).compr₂ φ)
    (LinearMap.mulLeft ℝ (AdjoinRoot.mk (X ^ n) X : AdjoinRoot (X ^ n : ℝ[X]))) 1 hN f
    (fun x => by rw [hβ]; exact hf x) 1 n (by rw [hNpow, AdjoinRoot.mk_self])
    (by rw [hNpow]; exact mk_X_pow_ne_zero n (n - 1) (by omega))
  rwa [finrank_truncated] at h1

end Germ

end BSDTrackA.FormNoGo
