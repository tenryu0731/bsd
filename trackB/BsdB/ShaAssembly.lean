import Mathlib.GroupTheory.Torsion
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Nat.Factorization.Basic

/-!
# K-01: assembling the finiteness of a torsion abelian group from its primary components

Campaign K-01 (track K, `bsd-research/review/R1-round-tickets.md`) writes a premise-carrying
skeleton for "`Ш(E/ℚ)` is finite" (ladder rungs L1 = 389a1 and L1′ = Banwait's CM rank-2
curves). Mathlib has no Shafarevich–Tate group, so the skeleton
(`experimental/BsdExp/ShaSkeleton.lean`) treats `Ш` as an abstract torsion abelian group whose
`p`-primary component stands for `Ш[p^∞]`. The only step of the skeleton that is pure group
theory, and needs no premise, is the assembly over all primes proved here:

> a torsion abelian group `A` is finite iff every `p`-primary component is finite and all but
> finitely many of them are zero.

The point for BSD: per-prime results (Kato, Skinner–Urban, Perrin-Riou, Stein–Wuthrich, Banwait)
give `Ш[p^∞]` one prime at a time; finiteness of `Ш` needs the second clause, a statement about
*all but finitely many* primes at once (the "uniform" half of `O1`).

Main results (no hypotheses beyond the group structure):
* `finite_of_primaryComponent`: torsion, every primary component outside a finite set `S` of
  primes is zero, and the components at `S` are finite ⇒ `A` finite.
* `primaryComponent_finite_of_finite`, `primaryComponent_eq_bot_of_not_dvd_card`: the converse
  direction (`A` finite ⇒ each component finite, and zero at every prime not dividing `#A`).
* `finite_iff_primaryComponent`: the equivalence, with the exceptional set existentially
  quantified.
-/

namespace BsdB.ShaAssembly

open AddCommGroup

variable {A : Type*} [AddCommGroup A]

/-- A `p`-primary element is killed by `p ^ Nat.card (A[p^∞])` when that component is finite. -/
theorem pow_card_nsmul_eq_zero {p : ℕ} (hp : p.Prime) [Finite (primaryComponent A p)]
    {x : A} (hx : x ∈ primaryComponent A p) :
    (p ^ Nat.card (primaryComponent A p)) • x = 0 := by
  obtain ⟨k, hk⟩ := (mem_primaryComponent).1 hx
  have hdvd : addOrderOf x ∣ p ^ k := addOrderOf_dvd_of_nsmul_eq_zero hk
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 hdvd
  have hcard : addOrderOf x ∣ Nat.card (primaryComponent A p) := by
    have := addOrderOf_dvd_natCard (⟨x, hx⟩ : primaryComponent A p)
    rwa [AddSubgroup.addOrderOf_mk] at this
  have hpos : 0 < Nat.card (primaryComponent A p) := Nat.card_pos
  have hle : p ^ j ≤ Nat.card (primaryComponent A p) := by
    rw [← hj]; exact Nat.le_of_dvd hpos hcard
  have hjle : j ≤ Nat.card (primaryComponent A p) :=
    le_trans (Nat.lt_pow_self hp.one_lt).le hle
  apply addOrderOf_dvd_iff_nsmul_eq_zero.1
  rw [hj]
  exact Nat.pow_dvd_pow p hjle

/-- In a torsion group whose primary components all vanish, every element is zero. -/
theorem eq_zero_of_primaryComponent_eq_zero (hT : IsAddTorsion A)
    (h : ∀ q : ℕ, q.Prime → ∀ a ∈ primaryComponent A q, a = 0) (a : A) : a = 0 := by
  by_contra ha
  have hn0 : 0 < addOrderOf a := (hT a).addOrderOf_pos
  have hn1 : addOrderOf a ≠ 1 := fun h1 => ha (AddMonoid.addOrderOf_eq_one_iff.1 h1)
  obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd hn1
  have hdiv : addOrderOf a / q ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn0 hqn) hq.pos).ne'
  have hord : addOrderOf ((addOrderOf a / q) • a) = q := by
    rw [addOrderOf_nsmul_of_dvd hdiv (Nat.div_dvd_of_dvd hqn), Nat.div_div_self hqn hn0.ne']
  have hmem : (addOrderOf a / q) • a ∈ primaryComponent A q :=
    (mem_primaryComponent).2 ⟨1, by
      have h1 := addOrderOf_nsmul_eq_zero ((addOrderOf a / q) • a)
      rw [hord] at h1
      rwa [pow_one]⟩
  have h0 := h q hq _ hmem
  rw [h0, addOrderOf_zero] at hord
  exact hq.one_lt.ne hord

/-- A group with a finite subgroup `K` and finite quotient `A ⧸ K` is finite. -/
theorem finite_of_finite_addSubgroup_quotient (K : AddSubgroup A) [Finite K] [Finite (A ⧸ K)] :
    Finite A := by
  apply Nat.finite_of_card_ne_zero
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K]
  exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'

/-- **Assembly over the primes.** A torsion abelian group whose `q`-primary components vanish for
every prime `q ∉ S` (a finite set) and are finite for `q ∈ S` is finite. -/
theorem finite_of_primaryComponent (S : Finset ℕ) :
    ∀ (A : Type*) [AddCommGroup A], IsAddTorsion A →
      (∀ q : ℕ, q.Prime → q ∉ S → ∀ a ∈ primaryComponent A q, a = 0) →
      (∀ q ∈ S, Finite (primaryComponent A q)) → Finite A := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro A _ hT hzero _
    have : Subsingleton A := ⟨fun a b => by
      rw [eq_zero_of_primaryComponent_eq_zero hT (fun q hq => hzero q hq (Finset.notMem_empty q))
        a, eq_zero_of_primaryComponent_eq_zero hT
          (fun q hq => hzero q hq (Finset.notMem_empty q)) b]⟩
    infer_instance
  | @insert p S hpS ih =>
    intro A _ hT hzero hfin
    by_cases hp : p.Prime
    swap
    · -- `p` is not prime: its slot in `S` is irrelevant.
      apply ih A hT
      · intro q hq hqS
        refine hzero q hq ?_
        rw [Finset.mem_insert, not_or]
        exact ⟨fun h => hp (h ▸ hq), hqS⟩
      · exact fun q hq => hfin q (Finset.mem_insert_of_mem hq)
    have hfinp : Finite (primaryComponent A p) := hfin p (Finset.mem_insert_self p S)
    set K := Nat.card (primaryComponent A p)
    let f : A →+ A := nsmulAddMonoidHom (p ^ K)
    -- the kernel of `f` lies in the `p`-primary component, hence is finite
    have hker : (f.ker : Set A) ⊆ primaryComponent A p := fun a ha =>
      (mem_primaryComponent).2 ⟨K, ha⟩
    have : Finite f.ker := Set.Finite.subset (Set.toFinite _) hker
    -- the range of `f` satisfies the hypotheses with `S`
    have hrange : Finite f.range := by
      apply ih f.range
      · intro b
        obtain ⟨n, hn, h⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 (hT (b : A))
        exact (isOfFinAddOrder_iff_nsmul_eq_zero).2
          ⟨n, hn, Subtype.ext (by rw [AddSubgroup.coe_nsmul, h, AddSubgroup.coe_zero])⟩
      · intro q hq hqS b hb
        obtain ⟨k, hk⟩ := (mem_primaryComponent).1 hb
        have hbA : (b : A) ∈ primaryComponent A q :=
          (mem_primaryComponent).2 ⟨k, by rw [← AddSubgroup.coe_nsmul, hk, AddSubgroup.coe_zero]⟩
        apply Subtype.ext
        rw [AddSubgroup.coe_zero]
        by_cases hqp : q = p
        · subst hqp
          obtain ⟨a, ha⟩ := (AddMonoidHom.mem_range).1 b.2
          have haf : f a = q ^ K • a := rfl
          rw [← ha, haf] at hbA ⊢
          obtain ⟨k', hk'⟩ := (mem_primaryComponent).1 hbA
          have hamem : a ∈ primaryComponent A q :=
            (mem_primaryComponent).2 ⟨k' + K, by rw [pow_add, mul_nsmul', hk']⟩
          exact pow_card_nsmul_eq_zero hp hamem
        · refine hzero q hq ?_ _ hbA
          rw [Finset.mem_insert, not_or]
          exact ⟨hqp, hqS⟩
      · intro q hq
        have : Finite (primaryComponent A q) := hfin q (Finset.mem_insert_of_mem hq)
        let g : primaryComponent f.range q → primaryComponent A q := fun b =>
          ⟨((b : f.range) : A), by
            obtain ⟨k, hk⟩ := (mem_primaryComponent).1 b.2
            exact (mem_primaryComponent).2
              ⟨k, by rw [← AddSubgroup.coe_nsmul, hk, AddSubgroup.coe_zero]⟩⟩
        refine Finite.of_injective g ?_
        intro b b' h
        have h' : ((g b : primaryComponent A q) : A) = ((g b' : primaryComponent A q) : A) :=
          congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext h')
    have : Finite (A ⧸ f.ker) := Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange f).symm.toEquiv
    exact finite_of_finite_addSubgroup_quotient f.ker

/-- Converse, first half: a finite group has finite primary components. -/
theorem primaryComponent_finite_of_finite [Finite A] (p : ℕ) : Finite (primaryComponent A p) :=
  inferInstance

/-- Converse, second half: in a finite group the `p`-primary component is zero for every prime `p`
not dividing `#A`. -/
theorem primaryComponent_eq_zero_of_not_dvd_card [Finite A] {p : ℕ} (hp : p.Prime)
    (h : ¬ p ∣ Nat.card A) : ∀ a ∈ primaryComponent A p, a = 0 := by
  intro a ha
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨j, hj⟩ := (mem_primaryComponent_iff_addOrderOf).1 ha
  have hdvd : addOrderOf a ∣ Nat.card A := addOrderOf_dvd_natCard a
  rcases j with _ | j
  · exact AddMonoid.addOrderOf_eq_one_iff.1 (by rw [hj, pow_zero])
  · exact absurd (dvd_trans (dvd_pow_self p (Nat.succ_ne_zero j)) (hj ▸ hdvd)) h

/-- **The equivalence.** An abelian group is finite iff it is torsion, its
primary components are finite, and all but finitely many of them vanish. -/
theorem finite_iff_primaryComponent :
    Finite A ↔ IsAddTorsion A ∧ ∃ S : Finset ℕ,
      (∀ q : ℕ, q.Prime → q ∉ S → ∀ a ∈ primaryComponent A q, a = 0) ∧
        ∀ q ∈ S, Finite (primaryComponent A q) := by
  constructor
  · intro hA
    refine ⟨isAddTorsion_of_finite, (Nat.card A).primeFactors, ?_, fun q _ => inferInstance⟩
    intro q hq hqS
    apply primaryComponent_eq_zero_of_not_dvd_card hq
    intro hdvd
    exact hqS (Nat.mem_primeFactors.2 ⟨hq, hdvd, Nat.card_pos.ne'⟩)
  · rintro ⟨hT, S, hzero, hfin⟩
    exact finite_of_primaryComponent S A hT hzero hfin

end BsdB.ShaAssembly
