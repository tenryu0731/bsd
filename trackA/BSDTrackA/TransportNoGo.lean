import Mathlib

/-!
# Transport no-go: indirect ("transport" / Frey-type) arguments cannot reach the known region

Promoted to the main line by L-04 from `experimental/BsdExp/Transport.lean` (X-03, PR #108);
statements and proofs unchanged, namespace `BSDTrackA.TransportNoGo`.

All principles 1–28 of `walls-map.md` obstruct *direct* constructions (an object attached to `E`
that carries both `ord` and `rank`). Campaign X-03 breaks that premise and studies *indirect*
arguments: assume a counterexample `E` with `δ(E) = ord − rank ≠ 0` and try to transport it to the
region where BSD is known (`ord ≤ 1`, Gross–Zagier–Kolyvagin) or to an impossible object.

This file records the two abstract no-go statements behind the verdict (log `X107`–`X110`).

* `exists_coeff_pos_ord_le` / `not_linear_transport`: **linear transport fails.** In a semisimple
  setting (motives, Artin formalism, Brauer relations) classes live in the free abelian group on
  the simple objects. If the class of a simple object `e` is a `ℤ`-combination
  `[e] = Σ cᵢ [Nᵢ]` of effective objects `Nᵢ`, some `Nᵢ` with `cᵢ > 0` contains `e`, so its
  (additive) order is `≥ ord e`. Hence a simple `e` with `ord e ≥ 2` is never a combination of
  objects of order `≤ 1`: additivity cannot move BSD for `e` into the known region.
* `eq_zero_of_residual_criterion`: **residual blindness, abstract form.** If every object shares
  its residual datum `ρ x` with some object `y` with `δ y = 0` (for elliptic curves: an Artin
  twist `E ⊗ χ` with `χ` of `p`-power order and `L(E, χ, 1) ≠ 0`, Rohrlich + Kato; for `p = 2` a
  quadratic twist with `L(E^D, 1) ≠ 0`, Kolyvagin — literature recalled, see the log), then a
  criterion on residual data that exactly detects `δ ≠ 0` exists only when there is no
  counterexample at all. So a Frey-type argument ("counterexample ⇒ exotic residual
  representation ⇒ contradiction") has no residual input.

Both statements are assumption-free abstract lemmas (no conjecture of the ledger is used).
-/

namespace BSDTrackA.TransportNoGo

open Finsupp

/-- The order of an effective object `N = Σ nₛ [s]` (a finitely supported multiset of simple
objects), extended additively from the orders of the simple objects. -/
def ordEff {S : Type*} (ord : S → ℕ) (N : S →₀ ℕ) : ℕ :=
  N.sum fun s n => n * ord s

/-- An effective object that contains the simple object `e` has order at least `ord e`. -/
theorem ord_le_ordEff {S : Type*} (ord : S → ℕ) (N : S →₀ ℕ) (e : S) (he : N e ≠ 0) :
    ord e ≤ ordEff ord N := by
  unfold ordEff Finsupp.sum
  have hmem : e ∈ N.support := Finsupp.mem_support_iff.2 he
  have h1 : N e * ord e ≤ ∑ s ∈ N.support, N s * ord s :=
    Finset.single_le_sum (f := fun s => N s * ord s) (fun _ _ => Nat.zero_le _) hmem
  have h2 : ord e ≤ N e * ord e := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero he)
  exact h2.trans h1

/-- **Linear transport, coefficient form.** If the coefficient of the simple object `e` in
`Σ cᵢ Nᵢ` is `1` (which is what `[e] = Σ cᵢ [Nᵢ]` in the free abelian group gives at `e`), then
some `Nᵢ` with `cᵢ > 0` has order at least `ord e`. -/
theorem exists_coeff_pos_ord_le {S ι : Type*} (ord : S → ℕ) (e : S) (s : Finset ι)
    (c : ι → ℤ) (N : ι → S →₀ ℕ) (h : ∑ i ∈ s, c i * (N i e : ℤ) = 1) :
    ∃ i ∈ s, 0 < c i ∧ ord e ≤ ordEff ord (N i) := by
  by_contra hne
  push_neg at hne
  have hle : ∑ i ∈ s, c i * (N i e : ℤ) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    by_cases hc : 0 < c i
    · have hlt := hne i hi hc
      have h0 : N i e = 0 := by
        by_contra h0
        exact absurd (ord_le_ordEff ord (N i) e h0) (not_le.2 hlt)
      simp [h0]
    · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (Int.natCast_nonneg _)
  omega

/-- **Linear transport fails (free abelian group form).** A simple object `e` of order `≥ 2` is
not a `ℤ`-combination of effective objects of order `≤ 1`. In motivic terms: Artin formalism,
Brauer relations, direct sums and restrictions of scalars cannot express `h¹(E)` with
`ord_{s=1} L(E, s) ≥ 2` through pieces where BSD is known. -/
theorem not_linear_transport {S ι : Type*} (ord : S → ℕ) (e : S)
    (he : 2 ≤ ord e) (s : Finset ι) (c : ι → ℤ) (N : ι → S →₀ ℕ)
    (hN : ∀ i ∈ s, ordEff ord (N i) ≤ 1) :
    (Finsupp.single e 1 : S →₀ ℤ) ≠
      ∑ i ∈ s, c i • (N i).mapRange (fun n : ℕ => (n : ℤ)) Nat.cast_zero := by
  intro heq
  have hcoef : ∑ i ∈ s, c i * (N i e : ℤ) = 1 := by
    have h1 := congrArg (Finsupp.applyAddHom e : (S →₀ ℤ) →+ ℤ) heq
    rw [map_sum] at h1
    simpa [Finsupp.applyAddHom_apply, Finsupp.smul_apply, Finsupp.mapRange_apply] using h1.symm
  obtain ⟨i, hi, -, hle⟩ := exists_coeff_pos_ord_le ord e s c N hcoef
  have := hN i hi
  omega

/-- **Residual blindness, abstract form.** Let `δ x` be the defect `ord − rank` of an object and
`ρ x` its residual datum. If every object shares its residual datum with an object of defect
`0`, then a criterion `C` on residual data that holds for every counterexample (`δ x ≠ 0`) and only
for counterexamples exists only if there are no counterexamples. A Frey-type contradiction must
therefore come from characteristic-zero data, not from the residual representation. -/
theorem eq_zero_of_residual_criterion {X R : Type*} (δ : X → ℤ) (ρ : X → R)
    (partner : ∀ x, ∃ y, ρ y = ρ x ∧ δ y = 0) (C : R → Prop)
    (hcomplete : ∀ x, δ x ≠ 0 → C (ρ x)) (hsound : ∀ x, C (ρ x) → δ x ≠ 0) :
    ∀ x, δ x = 0 := by
  intro x
  by_contra hx
  obtain ⟨y, hy, hy0⟩ := partner x
  have hCy : C (ρ y) := by rw [hy]; exact hcomplete x hx
  exact hsound y hCy hy0

end BSDTrackA.TransportNoGo
