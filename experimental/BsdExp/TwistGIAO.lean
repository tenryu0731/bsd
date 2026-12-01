import BsdExp.Conjectures

/-!
# `PR_χ` on a full Galois orbit ⇒ depth-1 Galois invariance of the analytic order (L-06)

A-20 (`bsd-research/review/A-20-twist-depth1.md` §1) reduced the depth-1 case of GIAO for twists
of `E/ℚ` ("`ord_{s=1} L(E, χ, s) = 1` is invariant under `χ ↦ χ^τ`") at a prime `p` fully inert
in `ℚ(ζ_m)` to one missing link, `PR_χ` (`[AS-10]`). This file records the chain in Lean, for one
prime (`ordOne_ringHomComp_of_perrinRiou`, `giao_depth_one_of_perrinRiou`) and, without any
condition on `m`, chained through several primes (Lemma K′, `giao_depth_one_of_perrinRiou_primes`,
suggested by F-12):

  `ord(χ) = 1`
  ⟹ (`PR_χ`, "if" direction, at `χ`)            `res_p z_χ ≠ 0`
  ⟹ (Lemma K, **proved**, `BSDTrackA.TwistOrbit`) `res_p z_{χ^τ} ≠ 0`
  ⟹ (`PR_{χ^τ}`, "only if" direction, at `χ^τ`, using `ord(χ^τ) ≥ 1` from depth 0, `[AS-09]`)
                                                  `ord(χ^τ) = 1`.

Hypotheses and their status (`bsd-research/assumptions-ledger.md`):
* `Conj.PerrinRiouChi` `[AS-10]` at `χ` and at `χ^τ`: **open** for `χ² ≠ 1`.
* `Conj.TwistCentralVanishingGalois` `[AS-09]`: **known theorem** (Shimura), not formalised.
* `hστ : σ ∘ ι = ι ∘ τ`: `τ` lies in the decomposition group of `p` (realized on the local
  coefficients). A single prime realizing *every* `τ` (`p` fully inert in `ℚ(ζ_m)`) exists only
  when `(ℤ/m)ˣ` is cyclic (F-12); `giao_depth_one_of_perrinRiou_primes` (Lemma K′) removes this
  restriction by changing primes along the chain.

Principle 21 check (the conclusion is not a restatement of a hypothesis): `PR_χ` is used with its
"if" direction at `χ` and its "only if" direction at the *different* character `χ^τ`; the two are
connected only by Lemma K, which is proved here and uses the full-orbit condition (it fails for a
split `p`, where `τ` need not be realized on the coefficients). No single `PR_ψ` mentions two
characters, and `[AS-09]` only speaks about `ord = 0`.

Relation to `BSDTrackA.TwistIsotropy` (Lemma D, PR #119): Lemma D is not used. It explains why the
known self-dual formulas (Gross–Zagier type) cannot supply `PR_χ` for `χ² ≠ 1`: in any self-dual
container the `χ`-component is isotropic and is seen only together with `χ̄`, at order `2`.
Scope: this is about twists only; it does not transfer to the rank of `E` itself (A-20,
principle 37 (5)). Basis only, no wall moves.
-/

open WeierstrassCurve BSDTrackA.TwistOrbit

namespace BsdExp.TwistGIAO

variable (W : WeierstrassCurve ℚ) {m : ℕ} [NeZero m] {E : Type*} [Field E] (j : E →+* ℂ)
  {K L M : Type*} [Field K] [Field L] [Algebra K L] [AddCommGroup M] [Module K M]
  (ρ : (ZMod m)ˣ → M →ₗ[K] M) (z : M) (ι : E →+* L)

/-- **Depth-1 transport along one Galois element.** Assuming `PR_χ` at `χ` and at `χ^τ`
(`[AS-10]`, open) and the depth-0 invariance (`[AS-09]`, known), if `τ` is realized at `p`
(`σ ∘ ι = ι ∘ τ`), then `ord_{s=1} L(W, χ, s) = 1` implies `ord_{s=1} L(W, χ^τ, s) = 1`. -/
theorem ordOne_ringHomComp_of_perrinRiou
    (hD0 : Conj.TwistCentralVanishingGalois W m j)
    (χ : DirichletCharacter E m) (τ : E →+* E) (σ : L ≃ₐ[K] L) (hστ : ∀ x, σ (ι x) = ι (τ x))
    (hPR : Conj.PerrinRiouChi W j ρ z ι χ)
    (hPRτ : Conj.PerrinRiouChi W j ρ z ι (χ.ringHomComp τ))
    (f g : ℂ → ℂ) (hf : IsTwistContinuation W (χ.ringHomComp j) f)
    (hg : IsTwistContinuation W ((χ.ringHomComp τ).ringHomComp j) g)
    (h1 : analyticOrderAt f 1 = 1) : analyticOrderAt g 1 = 1 := by
  -- `PR_χ`, "if": the `χ`-component of the Kato class is nonzero.
  have hres : component ρ (fun a => ι (χ (a : ZMod m))) z ≠ 0 :=
    (hPR f hf (le_of_eq h1.symm)).2 h1
  -- Lemma K (proved): so is the `χ^τ`-component.
  have hresτ : component ρ (fun a => ι ((χ.ringHomComp τ) (a : ZMod m))) z ≠ 0 := by
    simp only [MulChar.ringHomComp_apply]
    exact (component_ne_zero_iff_of_orbit ι τ σ hστ ρ (fun a => χ (a : ZMod m)) z).2 hres
  -- Depth 0: `L(χ^τ, 1) = 0`, so `ord(χ^τ) ≥ 1`.
  have hne : analyticOrderAt g 1 ≠ 0 := by
    intro h0
    have := (hD0 χ τ f g hf hg).2 h0
    rw [h1] at this
    exact one_ne_zero this
  have hge : 1 ≤ analyticOrderAt g 1 := Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hne)
  -- `PR_{χ^τ}`, "only if".
  exact (hPRτ g hg hge).1 hresτ

omit [NeZero m] in
/-- Composing with `τ` and then with `τ⁻¹` gives back the character. -/
theorem ringHomComp_symm (χ : DirichletCharacter E m) (τ : E ≃+* E) :
    (χ.ringHomComp (τ : E →+* E)).ringHomComp (τ.symm : E →+* E) = χ := by
  ext a
  simp

/-- **Depth-1 GIAO on a full Galois orbit, conditional on `PR_χ` (`[AS-10]`) on the orbit.**
If every automorphism `τ` of the field of values `E` is realized at `p` (`p` fully inert in
`ℚ(ζ_m)`), `PR_ψ` holds for every `ψ = χ^τ`, and depth 0 is Galois invariant (`[AS-09]`, known),
then `ord_{s=1} L(W, χ, s) = 1 ↔ ord_{s=1} L(W, χ^τ, s) = 1` for every `τ`. -/
theorem giao_depth_one_of_perrinRiou
    (hD0 : Conj.TwistCentralVanishingGalois W m j)
    (χ : DirichletCharacter E m)
    (hfull : ∀ τ : E ≃+* E, ∃ σ : L ≃ₐ[K] L, ∀ x, σ (ι x) = ι (τ x))
    (hPR : ∀ τ : E ≃+* E, Conj.PerrinRiouChi W j ρ z ι (χ.ringHomComp (τ : E →+* E)))
    (τ : E ≃+* E) (f g : ℂ → ℂ) (hf : IsTwistContinuation W (χ.ringHomComp j) f)
    (hg : IsTwistContinuation W ((χ.ringHomComp (τ : E →+* E)).ringHomComp j) g) :
    analyticOrderAt f 1 = 1 ↔ analyticOrderAt g 1 = 1 := by
  have hid : χ.ringHomComp ((RingEquiv.refl E : E ≃+* E) : E →+* E) = χ := by
    ext a
    simp
  have hPR1 : Conj.PerrinRiouChi W j ρ z ι χ := by
    have h := hPR (RingEquiv.refl E)
    rwa [hid] at h
  constructor
  · intro h1
    obtain ⟨σ, hσ⟩ := hfull τ
    exact ordOne_ringHomComp_of_perrinRiou W j ρ z ι hD0 χ τ σ hσ hPR1 (hPR τ) f g hf hg h1
  · intro h1
    obtain ⟨σ, hσ⟩ := hfull τ.symm
    have hf' : IsTwistContinuation W
        (((χ.ringHomComp (τ : E →+* E)).ringHomComp (τ.symm : E →+* E)).ringHomComp j) f := by
      rwa [ringHomComp_symm]
    have hPR' : Conj.PerrinRiouChi W j ρ z ι
        ((χ.ringHomComp (τ : E →+* E)).ringHomComp (τ.symm : E →+* E)) := by
      rw [ringHomComp_symm]; exact hPR1
    exact ordOne_ringHomComp_of_perrinRiou W j ρ z ι hD0 (χ.ringHomComp (τ : E →+* E))
      (τ.symm : E →+* E) σ hσ (hPR τ) hPR' g f hg hf' h1

/-! ### Lemma K′: chaining through several primes (F-12)

A prime `p ∤ m` that is fully inert in `ℚ(ζ_m)` exists only when `(ℤ/m)ˣ` is cyclic
(`m = 4, ℓ^k, 2ℓ^k`); for `m = 8, 12, 15, …` there is none (F-12, `handoff/F-12.md`). But each step
of the chain passes through `ord_{s=1}`, which does not depend on `p`, so one may move along the
orbit one Galois element at a time, using at each step a prime `p` whose decomposition group
realizes that element, and change primes between steps. By Chebotarev every class of `(ℤ/m)ˣ`
contains good ordinary primes, so the realized elements generate the whole Galois group; we only
assume that the realized elements generate the subgroup containing `τ` (`hτ`). The price: `PR_ψ`
is assumed for every character `ψ` of the orbit **at every prime `p` of the family**.
Also assumed: each twist in the orbit has an entire continuation (`hex`; known, by modularity of
`E` and twisting, not formalised). -/

omit [NeZero m] in
theorem ringHomComp_mul (χ : DirichletCharacter E m) (τ σ : RingAut E) :
    χ.ringHomComp ((τ * σ : RingAut E) : E →+* E) =
      (χ.ringHomComp (σ : E →+* E)).ringHomComp (τ : E →+* E) := by
  ext a
  rfl

omit [NeZero m] in
theorem ringHomComp_one' (χ : DirichletCharacter E m) :
    χ.ringHomComp ((1 : RingAut E) : E →+* E) = χ := by
  ext a
  rfl

omit [NeZero m] in
/-- `L(W, χ^σ, s)` has an entire continuation whose order at `s = 1` is exactly `1` (by
`IsTwistContinuation.eq` the continuation is unique, so this is "`ord = 1`"). -/
abbrev OrdOneAt (χ : DirichletCharacter E m) (σ : RingAut E) : Prop :=
  ∃ f : ℂ → ℂ, IsTwistContinuation W ((χ.ringHomComp (σ : E →+* E)).ringHomComp j) f ∧
    analyticOrderAt f 1 = 1

/-- **Lemma K′ (depth-1 GIAO along the subgroup generated by the decomposition groups),
conditional on `PR_χ` (`[AS-10]`) on the orbit at every prime of the family.** The primes are
indexed by `P`; at `p` the local data are `(Kp p, Lp p, Mp p, ρp p, zp p, ιp p)`. The set of
Galois elements realized at some `p` is `{τ | ∃ p, ∃ s, s ∘ ιp p = ιp p ∘ τ}`. For every `τ` in
the subgroup it generates, `ord_{s=1} L(W, χ, s) = 1 ↔ ord_{s=1} L(W, χ^τ, s) = 1`. No condition
on `m`. -/
theorem giao_depth_one_of_perrinRiou_primes
    (hD0 : Conj.TwistCentralVanishingGalois W m j) {P : Type*}
    {Kp Lp Mp : P → Type*} [∀ p, Field (Kp p)] [∀ p, Field (Lp p)] [∀ p, Algebra (Kp p) (Lp p)]
    [∀ p, AddCommGroup (Mp p)] [∀ p, Module (Kp p) (Mp p)]
    (ρp : ∀ p, (ZMod m)ˣ → Mp p →ₗ[Kp p] Mp p) (zp : ∀ p, Mp p) (ιp : ∀ p, E →+* Lp p)
    (χ : DirichletCharacter E m)
    (hPR : ∀ (p : P) (σ : RingAut E),
      Conj.PerrinRiouChi W j (ρp p) (zp p) (ιp p) (χ.ringHomComp (σ : E →+* E)))
    (hex : ∀ σ : RingAut E, ∃ f : ℂ → ℂ,
      IsTwistContinuation W ((χ.ringHomComp (σ : E →+* E)).ringHomComp j) f)
    (τ : RingAut E)
    (hτ : τ ∈ Subgroup.closure
      {t : RingAut E | ∃ p, ∃ s : Lp p ≃ₐ[Kp p] Lp p, ∀ x, s (ιp p x) = ιp p (t x)})
    (f g : ℂ → ℂ) (hf : IsTwistContinuation W (χ.ringHomComp j) f)
    (hg : IsTwistContinuation W ((χ.ringHomComp (τ : E →+* E)).ringHomComp j) g) :
    analyticOrderAt f 1 = 1 ↔ analyticOrderAt g 1 = 1 := by
  let Pr : RingAut E → Prop := OrdOneAt W j χ
  -- One step along a realized element.
  have step : ∀ t ∈ {t : RingAut E | ∃ p, ∃ s : Lp p ≃ₐ[Kp p] Lp p, ∀ x, s (ιp p x) = ιp p (t x)},
      ∀ σ, Pr σ → Pr (t * σ) := by
    rintro t ⟨p, s, hs⟩ σ ⟨f₀, hf₀, h₀⟩
    obtain ⟨g₀, hg₀⟩ := hex (t * σ)
    refine ⟨g₀, hg₀, ?_⟩
    have hPR' := hPR p (t * σ)
    rw [ringHomComp_mul] at hPR' hg₀
    exact ordOne_ringHomComp_of_perrinRiou W j (ρp p) (zp p) (ιp p) hD0
      (χ.ringHomComp (σ : E →+* E)) (t : E →+* E) s hs (hPR p σ) hPR' f₀ g₀ hf₀ hg₀ h₀
  -- The realized set is closed under inverses.
  have inv_mem : ∀ t ∈ {t : RingAut E | ∃ p, ∃ s : Lp p ≃ₐ[Kp p] Lp p, ∀ x, s (ιp p x) = ιp p (t x)},
      t⁻¹ ∈ {t : RingAut E | ∃ p, ∃ s : Lp p ≃ₐ[Kp p] Lp p, ∀ x, s (ιp p x) = ιp p (t x)} := by
    rintro t ⟨p, s, hs⟩
    refine ⟨p, s.symm, fun x => ?_⟩
    apply s.injective
    rw [AlgEquiv.apply_symm_apply, hs]
    congr 1
    exact (RingEquiv.apply_symm_apply t x).symm
  -- Invariance along the generated subgroup.
  have key : ∀ t ∈ Subgroup.closure
      {t : RingAut E | ∃ p, ∃ s : Lp p ≃ₐ[Kp p] Lp p, ∀ x, s (ιp p x) = ιp p (t x)},
      ∀ σ, Pr σ ↔ Pr (t * σ) := by
    intro t ht
    induction ht using Subgroup.closure_induction with
    | mem t ht =>
      intro σ
      refine ⟨step t ht σ, fun h => ?_⟩
      have := step t⁻¹ (inv_mem t ht) (t * σ) h
      rwa [← mul_assoc, inv_mul_cancel, one_mul] at this
    | one => intro σ; rw [one_mul]
    | mul a b _ _ ha hb => intro σ; rw [mul_assoc]; exact (hb σ).trans (ha (b * σ))
    | inv a _ ha =>
      intro σ
      have := ha (a⁻¹ * σ)
      rw [← mul_assoc, mul_inv_cancel, one_mul] at this
      exact this.symm
  have hk := key τ hτ 1
  rw [mul_one] at hk
  constructor
  · intro h1
    obtain ⟨g', hg', h'⟩ := hk.1 ⟨f, by rwa [ringHomComp_one'], h1⟩
    rwa [hg.eq hg']
  · intro h1
    obtain ⟨f', hf', h'⟩ := hk.2 ⟨g, hg, h1⟩
    rw [ringHomComp_one'] at hf'
    rwa [hf.eq hf']

end BsdExp.TwistGIAO
