import Mathlib

/-!
# Lemma "isolated" (補題 孤立, V-02): a fixed finite object sees only finitely many primes

Campaign V-02 (bsd-research/review/V-02-torsion-sha.md §2, handoff/V-02.md) tried to embed
`Ш(E)[p]` into the torsion of the homology of one fixed finite complex `C` (arithmetic group,
fixed level and coefficients) for all `p`, hoping that the finiteness of `C` would give "for
almost all `p`, `Ш(E)[p] = 0`".  Lemma "isolated": the set `S₀(C)` of primes `p` for which
`H_*(C)` has non-zero `p`-torsion is finite, and for `p ∉ S₀(C)` every additive map from a
`p`-torsion group into `H_*(C)` is zero, so such a map is injective iff its source is zero.  Hence
"`Ш(E)[p] ↪ H_*(C)_tors` for `p ∉ S₀`" is equivalent to "`Ш(E)[p] = 0` for `p ∉ S₀`": the claim
itself (direction (i)).  The finiteness carries uniformity only through the injection.

* `finite_torsion_primes` — for a finitely generated `ℤ`-module `M`,
  `{p prime | M has a non-zero element killed by p}` is finite.
* `finite_torsion_primes_subquotient` — the same for a subquotient `Z / B` of a finitely
  generated `ℤ`-module (the homology `ker d / im d'` of a complex of finitely generated groups).
* `addMonoidHom_eq_zero_of_torsionFree` — for `p ∉ S₀`, every hom from a `p`-torsion group is 0.
* `injective_iff_subsingleton` — such a hom is injective iff the source is trivial.
* `eventually_injective_iff` — the combined form: outside the finite set `S₀`, a family of
  homs `fₚ : Sₚ → M` from `p`-torsion groups is injective iff `Sₚ = 0`.

What is not formalised: the Hecke-equivariant refinement (for `p ∉ S₀` the localisation at a
maximal ideal `𝔪` is torsion-free and `T_𝔪` is `O` or `0`) — it is not needed for the
conclusion, which only uses the torsion-freeness of `M` at `p`.  Group theory only; an
obstruction to a strategy, not progress on BSD.
-/

namespace BSDTrackA.IsolatedPrimes

/-- The exceptional primes of an abelian group: those `p` with non-zero `p`-torsion. -/
def torsionPrimes (M : Type*) [AddCommGroup M] : Set ℕ :=
  {p | p.Prime ∧ ∃ x : M, x ≠ 0 ∧ p • x = 0}

/-- **Lemma "isolated", finiteness.** A finitely generated abelian group has non-zero `p`-torsion
for only finitely many primes `p`. -/
theorem finite_torsion_primes (M : Type*) [AddCommGroup M] [Module.Finite ℤ M] :
    (torsionPrimes M).Finite := by
  classical
  set T := Submodule.torsion ℤ M
  have : Module.Finite ℤ T := Module.Finite.of_injective T.subtype Subtype.val_injective
  have hT : Module.IsTorsion ℤ T := Submodule.torsion_isTorsion
  have : Finite T := Module.finite_of_fg_torsion T hT
  have : Fintype T := Fintype.ofFinite T
  refine (Nat.card T).primeFactors.finite_toSet.subset ?_
  rintro p ⟨hp, x, hx0, hpx⟩
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hxT : x ∈ T := by
    rw [Submodule.mem_torsion_iff]
    exact ⟨⟨(p : ℤ), mem_nonZeroDivisors_of_ne_zero hp0⟩, by
      change (p : ℤ) • x = 0
      rw [natCast_zsmul]; exact hpx⟩
  have : Fact p.Prime := ⟨hp⟩
  have hord : addOrderOf (⟨x, hxT⟩ : T) = p := by
    apply addOrderOf_eq_prime
    · ext; simpa using hpx
    · intro h; apply hx0; simpa using congrArg Subtype.val h
  have hdvd : p ∣ Nat.card T := hord ▸ addOrderOf_dvd_natCard _
  rw [Finset.mem_coe, Nat.mem_primeFactors]
  exact ⟨hp, hdvd, Nat.card_pos.ne'⟩

/-- The same for a subquotient `Z / B` (e.g. the homology of a complex of finitely generated
abelian groups). -/
theorem finite_torsion_primes_subquotient (C : Type*) [AddCommGroup C] [Module.Finite ℤ C]
    (Z B : Submodule ℤ C) : (torsionPrimes (Z ⧸ B.comap Z.subtype)).Finite := by
  have : Module.Finite ℤ Z := Module.Finite.of_injective Z.subtype Subtype.val_injective
  exact finite_torsion_primes _

/-- Outside the exceptional primes, a hom from a `p`-torsion group is zero. -/
theorem addMonoidHom_eq_zero_of_torsionFree {S M : Type*} [AddCommGroup S] [AddCommGroup M]
    {p : ℕ} (hp : p.Prime) (hpM : p ∉ torsionPrimes M) (hS : ∀ s : S, p • s = 0)
    (f : S →+ M) : f = 0 := by
  ext s
  by_contra h
  exact hpM ⟨hp, f s, h, by rw [← map_nsmul, hS, map_zero]⟩

/-- Outside the exceptional primes, a hom from a `p`-torsion group is injective iff its source
is trivial ("injective ⇔ vanishing"). -/
theorem injective_iff_subsingleton {S M : Type*} [AddCommGroup S] [AddCommGroup M]
    {p : ℕ} (hp : p.Prime) (hpM : p ∉ torsionPrimes M) (hS : ∀ s : S, p • s = 0)
    (f : S →+ M) : Function.Injective f ↔ Subsingleton S := by
  rw [addMonoidHom_eq_zero_of_torsionFree hp hpM hS f]
  constructor
  · intro hinj
    exact ⟨fun a b => hinj (by simp)⟩
  · intro _ a b _
    exact Subsingleton.elim a b

/-- **Lemma "isolated", combined form.** For a fixed finitely generated `M` there is a finite set
`S₀` of primes such that, for every prime `p ∉ S₀` and every hom `f : S → M` from a `p`-torsion
group, `f` is injective iff `S = 0`.  (Take `S = Ш(E)[p]`, `M = H_*(C)` of a fixed finite
complex: the embedding statement is the vanishing statement.) -/
theorem eventually_injective_iff (M : Type*) [AddCommGroup M] [Module.Finite ℤ M] :
    ∃ S₀ : Set ℕ, S₀.Finite ∧ ∀ p, p.Prime → p ∉ S₀ →
      ∀ (S : Type*) [AddCommGroup S], (∀ s : S, p • s = 0) →
        ∀ f : S →+ M, (Function.Injective f ↔ Subsingleton S) :=
  ⟨torsionPrimes M, finite_torsion_primes M, fun _ hp hpM _ _ hS f =>
    injective_iff_subsingleton hp hpM hS f⟩

end BSDTrackA.IsolatedPrimes
