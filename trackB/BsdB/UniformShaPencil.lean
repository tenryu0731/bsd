import BsdB.UniformSha
import BsdB.PencilInt
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Torsion

/-!
# A global integral pencil controlling every `Ш[p^∞]` forces `Ш` finite

Track B, B102.  This joins `BsdB.UniformSha` (uniform primary bounds ⇒ finiteness) with
`BsdB.PencilInt` (the leading coefficient of a `ℤ`-pencil is `index × #torsion(coker A₀)`).

* `finite_card_dvd_of_embeddings`: if every `p`-primary component of a torsion abelian group
  `G` embeds into one fixed finite group `T`, then `G` is finite and `#G ∣ #T`.
* `finite_card_dvd_of_pencil`: if every `p`-primary component of `G` embeds into the torsion of
  `coker A₀` for one integral pencil `A₀ + X A₁` with nondegenerate integral Bockstein and
  leading coefficient `c_m`, then `G` is finite and `#G ∣ |c_m|` (informative when `c_m ≠ 0`).

The hypothesis is the precise form of a *uniform source*: a single global integral object whose
`p`-parts receive all the `Ш[p^∞]` at once.  The prime-by-prime results in the literature give
such embeddings with a target depending on `p`; the theorem shows that removing that dependence is
all that is needed for O1.
-/

namespace BsdB.UniformSha

open Submodule

variable {G : Type*} [AddCommGroup G]

/-- A finite group killed by `p ^ v` whose order divides `N ≠ 0` has order dividing
`p ^ v_p(N)`. -/
theorem card_dvd_prime_pow_of_nsmul {H : Type*} [AddCommGroup H] [Finite H] {p v N : ℕ}
    (hp : p.Prime) (hN : N ≠ 0) (hkill : ∀ x : H, p ^ v • x = 0) (hdvd : Nat.card H ∣ N) :
    Nat.card H ∣ p ^ N.factorization p := by
  have hH : Nat.card H ≠ 0 := Nat.card_pos.ne'
  obtain ⟨k, hk⟩ : ∃ k, Nat.card H = p ^ k :=
    ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hH (p := p) fun {d} hd hdH => by
      have := Fact.mk hd
      obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' d hdH
      have : d ∣ p ^ v := hx ▸ addOrderOf_dvd_of_nsmul_eq_zero (hkill x)
      exact (Nat.prime_dvd_prime_iff_eq hd hp).1 (hd.dvd_of_dvd_pow this)⟩
  rw [hk] at hdvd ⊢
  exact pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization hN).1 hdvd)

theorem mem_piece_iff {c p : ℕ} (x : G) :
    x ∈ piece G c p ↔ p ^ c.factorization p • x = 0 := by
  rw [mem_torsionBy_iff, ← Nat.cast_pow, natCast_zsmul]

/-- **Embeddings into one finite group.**  If every `p`-primary component of a torsion abelian
group embeds into a fixed finite group `T`, then the group is finite of order dividing `#T`. -/
theorem finite_card_dvd_of_embeddings {T : Type*} [AddCommGroup T] [Finite T]
    (hT : IsAddTorsion G)
    (e : ∀ p : ℕ, p.Prime → AddCommGroup.primaryComponent G p →+ T)
    (he : ∀ p hp, Function.Injective (e p hp)) :
    Finite G ∧ Nat.card G ∣ Nat.card T := by
  set c := Nat.card T
  have hc : c ≠ 0 := Nat.card_pos.ne'
  have hbound : PrimaryExponentBound G c := by
    intro p hp x ⟨n, hn⟩
    have hx : x ∈ AddCommGroup.primaryComponent G p := ⟨n, hn⟩
    have h1 : addOrderOf x = addOrderOf (e p hp ⟨x, hx⟩) := by
      rw [addOrderOf_injective (e p hp) (he p hp), ← AddSubgroup.addOrderOf_coe]
    obtain ⟨k, -, hkx⟩ := (Nat.dvd_prime_pow hp).1 (addOrderOf_dvd_of_nsmul_eq_zero hn)
    have h3 : addOrderOf x ∣ c := h1 ▸ addOrderOf_dvd_natCard _
    rw [hkx] at h3
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hkx]
    exact pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization hc).1 h3)
  -- each piece maps injectively into `T`
  have hmap : ∀ p (hp : p.Prime), ∃ f : piece G c p →+ T, Function.Injective f := by
    intro p hp
    let i : piece G c p →+ AddCommGroup.primaryComponent G p :=
      { toFun := fun x => ⟨x.1, ⟨_, (mem_piece_iff x.1).1 x.2⟩⟩
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    refine ⟨(e p hp).comp i, (he p hp).comp fun x y hxy => ?_⟩
    exact Subtype.ext (congrArg (fun z : AddCommGroup.primaryComponent G p => (z : G)) hxy)
  have hfin : ∀ p ∈ c.primeFactors, Finite (piece G c p) := fun p hp => by
    obtain ⟨f, hf⟩ := hmap p (Nat.prime_of_mem_primeFactors hp)
    exact Finite.of_injective f hf
  refine ⟨finite_of_bound hc hT hbound hfin, card_dvd_of_bound hc hT hbound hfin ?_⟩
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have := hfin p hp
  obtain ⟨f, hf⟩ := hmap p hp'
  exact card_dvd_prime_pow_of_nsmul hp' hc (v := c.factorization p)
    (fun x => Subtype.ext ((mem_piece_iff x.1).1 x.2 |>.trans (by simp)))
    (AddSubgroup.card_dvd_of_injective f hf)

/-- **A global integral pencil controlling all `Ш[p^∞]` gives O1.**  Let `A₀ + X A₁` be an
integral pencil on a lattice `M` with nondegenerate integral Bockstein and leading
coefficient `c_m` (`m = rank ker A₀`).  If every `p`-primary component of a torsion abelian
group `G` embeds into the torsion of `coker A₀`, then `G` is finite and `#G ∣ |c_m|`. -/
theorem finite_card_dvd_of_pencil {M : Type*} [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ M)
    (A₀ A₁ : M →ₗ[ℤ] M)
    (hinj : ∀ k ∈ LinearMap.ker A₀, ∀ n : ℤ, n ≠ 0 → n • A₁ k ∈ LinearMap.range A₀ → k = 0)
    (hT : IsAddTorsion G)
    (e : ∀ p : ℕ, p.Prime → AddCommGroup.primaryComponent G p →+
      torsion ℤ (M ⧸ LinearMap.range A₀))
    (he : ∀ p hp, Function.Injective (e p hp)) :
    Finite G ∧ Nat.card G ∣
      ((PencilInt.pencilZ b A₀ A₁).det.coeff (Module.finrank ℤ (LinearMap.ker A₀))).natAbs := by
  have : Finite (torsion ℤ (M ⧸ LinearMap.range A₀)) :=
    Module.finite_of_fg_torsion _ (torsion_isTorsion)
  obtain ⟨h1, h2⟩ := finite_card_dvd_of_embeddings hT e he
  refine ⟨h1, h2.trans ?_⟩
  rw [PencilInt.natAbs_coeff_det_pencilZ_eq_mul b A₀ A₁ hinj]
  exact Dvd.intro_left _ rfl

end BsdB.UniformSha
