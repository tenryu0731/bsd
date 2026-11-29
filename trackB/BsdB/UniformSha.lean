import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.Fintype.BigOperators

/-!
# Uniform bounds on primary parts give finiteness (the bridge "uniform source ⇒ O1")

Track B, B98.  The finiteness of `Ш` (obstruction O1) is known prime by prime for many
curves of analytic rank `≥ 2`, but never for all primes at once.  This file records the purely
group-theoretic bridge from a *uniform* source to finiteness: if a single nonzero integer `c`
controls every primary part of a torsion abelian group `G` (for instance `c` the leading
coefficient of a global integral pencil, `BsdB.PencilInt`), then `G` is finite, and its order
divides `c` when the primary parts are bounded in size as well.

Nothing about elliptic curves is assumed here; the content is that "`Ш[p^∞]` is killed by
`p ^ v_p(c)` for every prime `p`" (in particular `Ш[p] = 0` for `p ∤ c`) is exactly the shape
of statement a uniform source has to deliver.
-/

namespace BsdB.UniformSha

open Submodule

variable {G : Type*} [AddCommGroup G]

/-- Every `p`-primary element of `G` is killed by `p ^ v_p(c)`.  For `p ∤ c` this says
that `G` has no nonzero `p`-primary elements. -/
def PrimaryExponentBound (G : Type*) [AddCommGroup G] (c : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ x : G, (∃ n : ℕ, p ^ n • x = 0) → p ^ c.factorization p • x = 0

/-- A torsion group whose primary parts are uniformly bounded by `c` is killed by `c`. -/
theorem nsmul_eq_zero_of_bound {c : ℕ} (hc : c ≠ 0) (hT : IsAddTorsion G)
    (h : PrimaryExponentBound G c) (x : G) : c • x = 0 := by
  have hnpos : 0 < addOrderOf x := (hT x).addOrderOf_pos
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero, ← Nat.factorization_le_iff_dvd hnpos.ne' hc]
  intro p
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  obtain ⟨m, hm⟩ := Nat.ordProj_dvd (addOrderOf x) p
  have hm0 : m ≠ 0 := by rintro rfl; rw [mul_zero] at hm; omega
  have hmdvd : m ∣ addOrderOf x := ⟨_, hm.trans (mul_comm _ _)⟩
  have hy : addOrderOf (m • x) = p ^ (addOrderOf x).factorization p := by
    rw [addOrderOf_nsmul_of_dvd hm0 hmdvd]
    conv_lhs => rw [hm]
    rw [Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hm0)]
  have hkill : p ^ c.factorization p • (m • x) = 0 :=
    h p hp (m • x) ⟨_, hy ▸ addOrderOf_nsmul_eq_zero _⟩
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hy] at hkill
  exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 hkill

/-- The `p`-power torsion pieces of the decomposition. -/
abbrev piece (G : Type*) [AddCommGroup G] (c : ℕ) (p : ℕ) : Submodule ℤ G :=
  torsionBy ℤ G ((p : ℤ) ^ c.factorization p)

theorem isInternal_pieces {c : ℕ} (hc : c ≠ 0) (hT : IsAddTorsion G)
    (h : PrimaryExponentBound G c) :
    DirectSum.IsInternal fun p : c.primeFactors => piece G c p := by
  classical
  refine torsionBy_isInternal (S := c.primeFactors) (q := fun p : ℕ => (p : ℤ) ^ c.factorization p)
    ?_ ?_
  · intro p hp q hq hpq
    change IsCoprime ((p : ℤ) ^ c.factorization p) ((q : ℤ) ^ c.factorization q)
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hq' := Nat.prime_of_mem_primeFactors hq
    have : Nat.Coprime (p ^ c.factorization p) (q ^ c.factorization q) :=
      Nat.Coprime.pow _ _ ((Nat.coprime_primes hp' hq').2 hpq)
    rw [← Nat.cast_pow, ← Nat.cast_pow, Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact this
  · intro x
    have hprod : (∏ p ∈ c.primeFactors, ((p : ℤ) ^ c.factorization p)) = (c : ℤ) := by
      conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hc]
      push_cast; rfl
    rw [hprod, natCast_zsmul]
    exact nsmul_eq_zero_of_bound hc hT h x

/-- **Uniform source ⇒ O1.**  If every primary part of a torsion abelian group is killed by
`p ^ v_p(c)` for one nonzero `c`, and the finitely many pieces for `p ∣ c` are finite,
then the group is finite. -/
theorem finite_of_bound {c : ℕ} (hc : c ≠ 0) (hT : IsAddTorsion G)
    (h : PrimaryExponentBound G c) (hfin : ∀ p ∈ c.primeFactors, Finite (piece G c p)) :
    Finite G := by
  classical
  have hI := isInternal_pieces hc hT h
  have : ∀ p : c.primeFactors, Finite (piece G c p) := fun p => hfin p p.2
  let e : (DirectSum c.primeFactors fun p => piece G c p) ≃ G := Equiv.ofBijective _ hI
  have : Finite (∀ p : c.primeFactors, piece G c p) := inferInstance
  exact Finite.of_equiv _ ((DirectSum.linearEquivFunOnFintype ℤ _ _).toEquiv.symm.trans e)

/-- With size bounds on the pieces, the order of the group divides `c`. -/
theorem card_dvd_of_bound {c : ℕ} (hc : c ≠ 0) (hT : IsAddTorsion G)
    (h : PrimaryExponentBound G c) (hfin : ∀ p ∈ c.primeFactors, Finite (piece G c p))
    (hcard : ∀ p ∈ c.primeFactors, Nat.card (piece G c p) ∣ p ^ c.factorization p) :
    Nat.card G ∣ c := by
  classical
  have hI := isInternal_pieces hc hT h
  have : ∀ p : c.primeFactors, Finite (piece G c p) := fun p => hfin p p.2
  let e : (DirectSum c.primeFactors fun p => piece G c p) ≃ G := Equiv.ofBijective _ hI
  rw [← Nat.card_congr ((DirectSum.linearEquivFunOnFintype ℤ _ _).toEquiv.symm.trans e),
    Nat.card_pi]
  conv_rhs => rw [Nat.prod_primeFactors_coe_pow_factorization hc]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ => hcard p p.2

end BsdB.UniformSha
