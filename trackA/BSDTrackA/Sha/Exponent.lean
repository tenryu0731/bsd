import BSDTrackA.Sha.Defs

/-!
# O1 for the genuine `Ш` is "`Ш` has finite exponent" (T-01)

Original to this repository. Given that `Ш(E/ℚ)[p]` is finite for every prime `p` (hypothesis
`hp` below: a **known theorem**, Silverman X.4.2; a sorry-free Lean proof exists in Left to Solve /
open-math-agents, proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R2.H1.lean, at
Lean 4.33.1 / Mathlib 0df444a, and its port to our pin is left to an L thread), every `Ш[n]`
(`n ≠ 0`) is finite, so the wall O1 (`Ш(E/ℚ)` finite) is equivalent to the existence of one
nonzero integer killing `Ш(E/ℚ)`. The statement is about the group of `BSDTrackA.Sha.Defs`, i.e. the
`formal-conjectures` `Ш` used in `StrongBSD`. This does not prove anything new about O1; it fixes
the exact Lean form of the remaining gap: a uniform exponent (equivalently: each `Ш[p^∞]` has
bounded exponent and `Ш[p] = 0` for all but finitely many `p`).
-/

namespace BSDTrackA.Sha

/-- In an abelian group whose `p`-torsion is finite for every prime `p`, the `n`-torsion is
finite for every `n ≠ 0`. -/
theorem finite_nsmul_eq_zero_of_prime {G : Type*} [AddCommGroup G]
    (h : ∀ p : ℕ, p.Prime → Finite {x : G // p • x = 0}) :
    ∀ n : ℕ, n ≠ 0 → Finite {x : G // n • x = 0} := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 2 with hlt | hge
    · have h1 : n = 1 := by omega
      subst h1
      refine Finite.of_injective (fun _ => ()) ?_
      intro a b _
      apply Subtype.ext
      have ha : (1 : ℕ) • a.1 = 0 := a.2
      have hb : (1 : ℕ) • b.1 = 0 := b.2
      rw [one_smul] at ha hb
      rw [ha, hb]
    · have hpp : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
      obtain ⟨m, hm⟩ := Nat.minFac_dvd n
      have hm0 : m ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hm
        exact hn hm
      have hmlt : m < n := by
        have h2 := hpp.two_le
        have hmpos := Nat.pos_of_ne_zero hm0
        rw [hm]
        nlinarith
      haveI := ih m hmlt hm0
      haveI := h _ hpp
      let p := Nat.minFac n
      let g : {x : G // n • x = 0} → {y : G // m • y = 0} := fun x =>
        ⟨p • x.1, by rw [smul_smul, mul_comm, ← hm]; exact x.2⟩
      haveI : Nonempty {x : G // n • x = 0} := ⟨⟨0, smul_zero n⟩⟩
      let s : {y : G // m • y = 0} → {x : G // n • x = 0} := Function.invFun g
      have hs : ∀ x, g (s (g x)) = g x := fun x => Function.invFun_eq ⟨x, rfl⟩
      let F : {x : G // n • x = 0} → {y : G // m • y = 0} × {z : G // p • z = 0} := fun x =>
        (g x, ⟨x.1 - (s (g x)).1, by
          have h' : p • (s (g x)).1 = p • x.1 := congrArg Subtype.val (hs x)
          rw [smul_sub, h', sub_self]⟩)
      refine Finite.of_injective F ?_
      intro x x' hxx
      have h1 : g x = g x' := congrArg Prod.fst hxx
      have h2 : x.1 - (s (g x)).1 = x'.1 - (s (g x')).1 :=
        congrArg (fun q => q.2.1) hxx
      rw [h1] at h2
      exact Subtype.ext (sub_left_injective h2)

/-- **`Ш(E/K)[n]` is finite for every `n ≠ 0`**, given the prime case. -/
theorem finite_tateShafarevich_torsion {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve.Affine K)
    (hp : ∀ p : ℕ, p.Prime → Finite {x : E.tateShafarevich // p • x = 0})
    (n : ℕ) (hn : n ≠ 0) : Finite {x : E.tateShafarevich // n • x = 0} :=
  finite_nsmul_eq_zero_of_prime hp n hn

/-- **O1 in the genuine `Ш`: given the prime case, `Ш(E/K)` is finite iff some `n ≠ 0` kills
it.** -/
theorem finite_tateShafarevich_iff_exponent {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve.Affine K)
    (hp : ∀ p : ℕ, p.Prime → Finite {x : E.tateShafarevich // p • x = 0}) :
    Finite E.tateShafarevich ↔ ∃ n : ℕ, n ≠ 0 ∧ ∀ x : E.tateShafarevich, n • x = 0 := by
  constructor
  · intro hfin
    haveI := hfin
    refine ⟨Nat.card E.tateShafarevich, Nat.card_pos.ne', fun x => card_nsmul_eq_zero⟩
  · rintro ⟨n, hn, hx⟩
    haveI := finite_tateShafarevich_torsion E hp n hn
    exact Finite.of_injective (fun x => (⟨x, hx x⟩ : {x : E.tateShafarevich // n • x = 0}))
      (fun a b hab => congrArg Subtype.val hab)

end BSDTrackA.Sha
