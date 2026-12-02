import Mathlib

/-!
# Transverse non-discreteness of reducible parameters (B-41)

Campaign B-41 (review `bsd-research/review/B-41-transverse.md`, log `B520`–). Elementary
combinatorics behind "the cyclotomic relative direction breaks the Arthur `S_2` pair".
No hypotheses; no number theory is formalised here.

**Setting (not formalised).** A discrete global Arthur parameter `ψ = ⊞ πᵢ[dᵢ]` has unitary,
(χ-)self-dual cuspidal `πᵢ` and pairwise distinct pairs `(πᵢ, dᵢ)` (Gee–Taïbi, arXiv 1807.03988,
§2.5, Def. 2.5.2; Arthur). Hence, for a *fixed* cuspidal `μ`, the `μ`-isotypic exponents of
`Std ∘ ψ` (in units of the cyclotomic twist, doubled so that they are integers) form a union of
centered strings `S_b = {b-1, b-3, …, -(b-1)}` (`strExp`, `paramExp`, `IsStringUnion`) with
distinct `b` (`IsDiscreteStrings`). At a non-pure point the cyclotomic relative direction
(A-50, Lemma PC′) moves a piece with doubled exponent `m` to `m + 2t` and its polarization
partner (a *different* piece, exponent `-m`) to `-(m + 2t)`.

**Results.**
* `bound_of_isStringUnion`: every exponent of a union of strings of total size `n` has
  `|m| ≤ n - 1`.
* `transverse_bound`, `transverse_natAbs`: a moved pair stays inside a string union only for
  `|t| ≤ |m| + #rest + 1`; `transverse_finite`: the set of such `t ∈ ℤ` is finite.
* `pair_only`: in the minimal case (the pair is one `S_2` alone: Saito–Kurokawa
  `χ^a ⊕ χ^{a+1}`, Bellaïche–Chenevier `1 ⊕ χ`, `π_E ⊠ S_2`) only `t = 0` and the swap `t = -1`
  survive (`pair_isStringUnion_zero`: `t = 0` does).
* `not_isStringUnion_padic`: for `t = P·k`, `k ≠ 0`, `P > |m| + #rest + 1` (e.g. `P = p^N`,
  i.e. `t` in a small `p`-adic neighbourhood of `0`) the reducible point is never discrete.

`IsStringUnion` (no distinctness, no parity) is only a necessary condition, so the negative
statements are stronger than needed. Non-trivial recombinations do occur for small archimedean
`t` in large groups (e.g. `S_4 ⊞ S_2 → S_6` at `t = 2`, `trackB/b41/b41_strings.py`), never
`p`-adically near `0`.

What this does *not* say: it concerns the reducible locus (the Eisenstein-type family
`χ^{a+t} ⊕ ρ_E ⊕ χ^{a+1-t}`), not the eigenvariety's transverse slice, whose points have
irreducible Galois representations and may be classical in higher coherent degree
(review §2; Boxer–Pilloni, Higher Coleman theory, Thm. 1.3.2).
-/

namespace BsdB.TransverseStrings

/-- Doubled exponents of the centered string `S_b`: `b-1-2j`, `j = 0, …, b-1`. -/
def strExp (b : Nat) : List Int :=
  (List.range b).map (fun j : Nat => (b : Int) - 1 - 2 * (j : Int))

/-- Doubled exponents of a union of centered strings of lengths `bs`. -/
def paramExp : List Nat → List Int
  | [] => []
  | b :: bs => strExp b ++ paramExp bs

/-- `l` is (a permutation of) a union of centered strings. -/
def IsStringUnion (l : List Int) : Prop := ∃ bs : List Nat, l.Perm (paramExp bs)

/-- Union of centered strings of pairwise distinct lengths (Arthur's distinctness). -/
def IsDiscreteStrings (l : List Int) : Prop := ∃ bs : List Nat, bs.Nodup ∧ l.Perm (paramExp bs)

theorem IsDiscreteStrings.isStringUnion {l : List Int} (h : IsDiscreteStrings l) :
    IsStringUnion l := by
  obtain ⟨bs, -, hp⟩ := h
  exact ⟨bs, hp⟩

theorem length_strExp (b : Nat) : (strExp b).length = b := by
  simp [strExp]

theorem length_paramExp (bs : List Nat) : (paramExp bs).length = bs.sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [paramExp, length_strExp, ih, List.sum_cons]

theorem mem_strExp_bound {b : Nat} {m : Int} (h : m ∈ strExp b) :
    -((b : Int) - 1) ≤ m ∧ m ≤ (b : Int) - 1 := by
  unfold strExp at h
  rw [List.mem_map] at h
  obtain ⟨j, hj, rfl⟩ := h
  rw [List.mem_range] at hj
  omega

theorem mem_paramExp_bound {bs : List Nat} {m : Int} (h : m ∈ paramExp bs) :
    -((bs.sum : Int) - 1) ≤ m ∧ m ≤ (bs.sum : Int) - 1 := by
  induction bs with
  | nil => simp [paramExp] at h
  | cons b bs ih =>
    simp only [paramExp, List.mem_append] at h
    rw [List.sum_cons]
    rcases h with h | h
    · have := mem_strExp_bound h
      omega
    · have := ih h
      omega

theorem bound_of_isStringUnion {l : List Int} (h : IsStringUnion l) {m : Int} (hm : m ∈ l) :
    -((l.length : Int) - 1) ≤ m ∧ m ≤ (l.length : Int) - 1 := by
  obtain ⟨bs, hp⟩ := h
  have hl : l.length = bs.sum := by rw [hp.length_eq, length_paramExp]
  rw [hl]
  exact mem_paramExp_bound (hp.mem_iff.mp hm)

theorem transverse_bound {m t : Int} {rest : List Int}
    (h : IsStringUnion ((m + 2 * t) :: (-(m + 2 * t)) :: rest)) :
    -((rest.length : Int) + 1) ≤ m + 2 * t ∧ m + 2 * t ≤ (rest.length : Int) + 1 := by
  have := bound_of_isStringUnion h (m := m + 2 * t) (by simp)
  simp only [List.length_cons] at this
  omega

theorem pair_only {t : Int} (h : IsStringUnion [1 + 2 * t, -(1 + 2 * t)]) :
    t = 0 ∨ t = -1 := by
  have := transverse_bound (rest := []) (m := 1) (t := t) h
  simp only [List.length_nil] at this
  omega

theorem pair_isStringUnion_zero : IsDiscreteStrings [1 + 2 * 0, -(1 + 2 * 0)] :=
  ⟨[2], by simp, List.Perm.of_eq (by decide)⟩

theorem transverse_natAbs {m t : Int} {rest : List Int}
    (h : IsStringUnion ((m + 2 * t) :: (-(m + 2 * t)) :: rest)) :
    t.natAbs ≤ m.natAbs + rest.length + 1 := by
  have := transverse_bound h
  omega


theorem not_isStringUnion_of_large {m t : Int} {rest : List Int}
    (ht : m.natAbs + rest.length + 1 < t.natAbs) :
    ¬ IsStringUnion ((m + 2 * t) :: (-(m + 2 * t)) :: rest) := fun h => by
  have := transverse_natAbs h
  omega

theorem not_isStringUnion_padic {m k : Int} {P : Nat} {rest : List Int}
    (hP : m.natAbs + rest.length + 1 < P) (hk : k ≠ 0) :
    ¬ IsStringUnion ((m + 2 * ((P : Int) * k)) :: (-(m + 2 * ((P : Int) * k))) :: rest) := by
  apply not_isStringUnion_of_large
  have h1 : ((P : Int) * k).natAbs = P * k.natAbs := by
    rw [Int.natAbs_mul] <;> rfl
  have h2 : 0 < k.natAbs := Int.natAbs_pos.mpr hk
  have h3 : P ≤ P * k.natAbs := Nat.le_mul_of_pos_right P h2
  omega


theorem transverse_finite (m : ℤ) (rest : List ℤ) :
    {t : ℤ | IsStringUnion ((m + 2 * t) :: (-(m + 2 * t)) :: rest)}.Finite := by
  refine (Set.finite_Icc (-((m.natAbs + rest.length + 1 : ℕ) : ℤ))
    ((m.natAbs + rest.length + 1 : ℕ) : ℤ)).subset ?_
  intro t ht
  have := transverse_natAbs ht
  rw [Set.mem_Icc]
  omega

end BsdB.TransverseStrings
