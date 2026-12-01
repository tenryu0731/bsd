import Mathlib

/-!
# Retry conditions that are empty by themselves (B-19)

Campaign B-19 collects the "retry conditions" of all principles in
`bsd-research/walls-map.md` into one specification and asks which of them are already
contradicted by theorems that do not depend on BSD. This file proves the two elementary
cores of the contradictions found (log/B.md B312–B313).

1. `biadd_eq_zero_of_divisible_torsion`: every biadditive map `D × T → A` with `D` divisible
   and `T` torsion is zero. Applied to `D = Ш_div` (divisible, torsion) it shows that no
   torsion-valued pairing (Cassels–Tate type, values in `ℚ/ℤ`) on the divisible part of Ш is
   non-zero, so the retry condition of principle 18 ("a form on the divisible part forcing the
   parity") can only be met by a `ℤ_p`-valued form on the Tate module `T_p Ш_div`, i.e. on the
   p-adic side.

2. `eq_one_of_re_pow_pos` (no small subgroups of the unit circle) and
   `family_const_of_compact`: a jointly continuous family of unitary characters of a compact
   monoid, parametrised by a connected space, is constant. With the (classical, elementary)
   fact that `𝔸_K^× / K^× 𝔸_F^×` is compact for every finite extension `K/F` of number fields,
   this shows that the "non-compact anticyclotomic group" in the retry condition of principle 8
   does not exist for Hecke-character twists: unitary characters with prescribed restriction to
   `𝔸_F^×` (the self-dual ones) admit no non-constant continuous deformation.
   The number-theoretic compactness is *not* formalised here; only the topological core is.

No arithmetic input, no extra axioms.
-/

namespace BsdB.RetryNoGo

/-! ## 1. Divisible × torsion -/

section Divisible

variable {D T A : Type*} [AddCommGroup D] [AddCommGroup T] [AddCommGroup A]

/-- A biadditive map from a divisible group times a torsion group is zero. -/
theorem biadd_eq_zero_of_divisible_torsion
    (hD : ∀ (d : D) (n : ℕ), n ≠ 0 → ∃ d' : D, n • d' = d)
    (hT : ∀ t : T, ∃ n : ℕ, n ≠ 0 ∧ n • t = 0)
    (f : D →+ T →+ A) : f = 0 := by
  refine AddMonoidHom.ext fun d => AddMonoidHom.ext fun t => ?_
  show f d t = 0
  obtain ⟨n, hn, hnt⟩ := hT t
  obtain ⟨d', rfl⟩ := hD d n hn
  calc f (n • d') t = n • f d' t := by rw [map_nsmul]; rfl
    _ = f d' (n • t) := (map_nsmul (f d') n t).symm
    _ = 0 := by rw [hnt, map_zero]

/-- In particular, on a divisible torsion group every biadditive pairing (for instance an
alternating Cassels–Tate type pairing with values in `ℚ/ℤ`) vanishes identically. -/
theorem pairing_eq_zero_of_divisible_torsion
    (hD : ∀ (d : D) (n : ℕ), n ≠ 0 → ∃ d' : D, n • d' = d)
    (hT : ∀ t : D, ∃ n : ℕ, n ≠ 0 ∧ n • t = 0)
    (f : D →+ D →+ A) (x y : D) : f x y = 0 := by
  rw [biadd_eq_zero_of_divisible_torsion hD hT f]
  rfl

end Divisible

/-! ## 2. No small subgroups of the unit circle -/

section Circle

lemma re_sq_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) : (w ^ 2).re = 2 * w.re ^ 2 - 1 := by
  have h : w.re * w.re + w.im * w.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw]; norm_num
  rw [sq, Complex.mul_re]
  nlinarith [h]

lemma re_lt_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) : z.re < 1 := by
  have h : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz]; norm_num
  have hle : z.re ≤ 1 := by nlinarith [mul_self_nonneg z.im, mul_self_nonneg (z.re - 1)]
  by_contra hge
  push_neg at hge
  have hre : z.re = 1 := le_antisymm hle hge
  have him : z.im = 0 := mul_self_eq_zero.mp (by rw [hre] at h; linarith)
  exact hne (Complex.ext (by simp [hre]) (by simp [him]))

/-- A unit complex number all of whose powers have positive real part is `1`
(the unit circle has no small subgroups). -/
theorem eq_one_of_re_pow_pos {z : ℂ} (hz : ‖z‖ = 1) (hpos : ∀ n : ℕ, 0 < (z ^ n).re) :
    z = 1 := by
  by_contra hne
  have hnorm : ∀ k : ℕ, ‖z ^ (2 ^ k)‖ = 1 := fun k => by rw [norm_pow, hz, one_pow]
  have hrec : ∀ k : ℕ, (z ^ (2 ^ (k + 1))).re = 2 * (z ^ (2 ^ k)).re ^ 2 - 1 := by
    intro k
    rw [pow_succ, pow_mul]
    exact re_sq_of_norm_eq_one (hnorm k)
  have hle : ∀ k : ℕ, (z ^ (2 ^ k)).re ≤ 1 := fun k =>
    (Complex.re_le_norm _).trans (hnorm k).le
  have hx0 : z.re < 1 := re_lt_one_of_norm_eq_one hz hne
  have hgrow : ∀ k : ℕ, (2 : ℝ) ^ k * (1 - z.re) ≤ 1 - (z ^ (2 ^ k)).re := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hrec k, pow_succ]
      have h0 : 0 < (z ^ (2 ^ k)).re := hpos _
      have h1 := hle k
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) h0.le]
  have h1 : 0 < 1 - z.re := by linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / (1 - z.re)) (by norm_num : (1 : ℝ) < 2)
  have hk' : 1 < (2 : ℝ) ^ k * (1 - z.re) := by
    rw [div_lt_iff₀ h1] at hk; linarith
  have hpk : 0 < (z ^ (2 ^ k)).re := hpos _
  have := hgrow k
  linarith

end Circle

/-! ## 3. Unitary characters of a compact monoid do not deform -/

section Compact

variable {X G : Type*} [TopologicalSpace X] [PreconnectedSpace X]
  [TopologicalSpace G] [CompactSpace G] [Monoid G]

/-- A jointly continuous family of unitary characters of a compact monoid, parametrised by a
connected space, which is trivial at one parameter, is trivial everywhere. -/
theorem family_eq_one_of_compact (χ : X → G →* ℂ)
    (hcont : Continuous fun p : X × G => χ p.1 p.2)
    (hnorm : ∀ x g, ‖χ x g‖ = 1) {x₀ : X} (h₀ : ∀ g, χ x₀ g = 1) :
    ∀ x g, χ x g = 1 := by
  let S : Set X := {x | ∀ g, χ x g = 1}
  have hclosed : IsClosed S := by
    have hS : S = ⋂ g, {x | χ x g = 1} := by
      ext x; simp [S]
    rw [hS]
    refine isClosed_iInter fun g => isClosed_eq ?_ continuous_const
    exact hcont.comp (by fun_prop : Continuous fun x : X => (x, g))
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hc : Continuous fun p : X × G => (χ p.1 p.2).re := Complex.continuous_re.comp hcont
    have hev : ∀ᶠ y in nhds x, ∀ g ∈ (Set.univ : Set G), 0 < (χ y g).re := by
      refine isCompact_univ.eventually_forall_of_forall_eventually ?_
      intro g _
      have hpos : (0 : ℝ) < (χ x g).re := by rw [hx g]; norm_num
      have hca : ContinuousAt (fun p : X × G => (χ p.1 p.2).re) (x, g) := hc.continuousAt
      exact hca.eventually (lt_mem_nhds hpos)
    filter_upwards [hev] with y hy
    show ∀ g, χ y g = 1
    intro g
    refine eq_one_of_re_pow_pos (hnorm y g) fun n => ?_
    rw [← map_pow]
    exact hy (g ^ n) (Set.mem_univ _)
  have hS : S = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨x₀, h₀⟩
  intro x g
  have hx : x ∈ S := by rw [hS]; trivial
  exact hx g

/-- A jointly continuous family of unitary characters of a compact monoid, parametrised by a
connected space, is constant: the unitary dual of a compact group is discrete. -/
theorem family_const_of_compact (χ : X → G →* ℂ)
    (hcont : Continuous fun p : X × G => χ p.1 p.2)
    (hnorm : ∀ x g, ‖χ x g‖ = 1) (x y : X) : χ x = χ y := by
  let ψ : X → G →* ℂ := fun x =>
    { toFun := fun g => χ x g * starRingEnd ℂ (χ y g)
      map_one' := by simp
      map_mul' := fun a b => by simp only [map_mul]; ring }
  have hψ : ∀ x g, ψ x g = χ x g * starRingEnd ℂ (χ y g) := fun _ _ => rfl
  have h2 : Continuous fun p : X × G => χ y p.2 :=
    hcont.comp (by fun_prop : Continuous fun p : X × G => (y, p.2))
  have hcontψ : Continuous fun p : X × G => ψ p.1 p.2 := by
    simp only [hψ]
    exact hcont.mul (Complex.continuous_conj.comp h2)
  have hnormψ : ∀ x g, ‖ψ x g‖ = 1 := by
    intro x g
    rw [hψ, norm_mul, Complex.norm_conj, hnorm, hnorm]; norm_num
  have hunit : ∀ g, χ y g * starRingEnd ℂ (χ y g) = 1 := by
    intro g
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
  have h₀ : ∀ g, ψ y g = 1 := fun g => by rw [hψ]; exact hunit g
  have key := family_eq_one_of_compact ψ hcontψ hnormψ h₀
  ext g
  have hk : χ x g * starRingEnd ℂ (χ y g) = 1 := by rw [← hψ]; exact key x g
  calc χ x g = χ x g * (starRingEnd ℂ (χ y g) * χ y g) := by
        rw [mul_comm (starRingEnd ℂ (χ y g)), hunit, mul_one]
    _ = (χ x g * starRingEnd ℂ (χ y g)) * χ y g := by ring
    _ = χ y g := by rw [hk, one_mul]

end Compact

/-! ## 4. One leg gives a cyclic graded piece in every degree -/

section OneLeg

variable {R : Type*} [CommRing R]

/-- If the ideal `I` is generated by one element `x` modulo `I ^ 2` (one "leg": `I / I²` is
spanned by the class of `x`), then `I ^ (k + 1)` is generated by `x ^ (k + 1)` modulo
`I ^ (k + 2)` for every `k`. So every graded piece `I^k / I^(k+1)` is cyclic: the derived
(augmentation) filtration of a carrier with one-dimensional `G^ab ⊗ ℚ` (for twist actions on
`L(E, s)` this is `ℂ · log |·|`, principle 16) produces a single Jordan cell (principle 1),
whatever the topological type of the carrier group (principle 11). -/
theorem pow_succ_le_span_pow_sup {I : Ideal R} {x : R} (hx : x ∈ I)
    (hI : I ≤ Ideal.span {x} ⊔ I ^ 2) (k : ℕ) :
    I ^ (k + 1) ≤ Ideal.span {x ^ (k + 1)} ⊔ I ^ (k + 2) := by
  induction k with
  | zero => simpa using hI
  | succ k ih =>
    have hxI : Ideal.span {x} ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr hx
    have hxk : Ideal.span {x ^ (k + 1)} ≤ I ^ (k + 1) :=
      (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_mem_pow hx _)
    calc I ^ (k + 1 + 1) = I * I ^ (k + 1) := pow_succ' I (k + 1)
      _ ≤ (Ideal.span {x} ⊔ I ^ 2) * (Ideal.span {x ^ (k + 1)} ⊔ I ^ (k + 2)) :=
          Ideal.mul_mono hI ih
      _ = Ideal.span {x} * Ideal.span {x ^ (k + 1)} ⊔ Ideal.span {x} * I ^ (k + 2) ⊔
            (I ^ 2 * Ideal.span {x ^ (k + 1)} ⊔ I ^ 2 * I ^ (k + 2)) := by
          rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
      _ ≤ Ideal.span {x ^ (k + 1 + 1)} ⊔ I ^ (k + 1 + 2) := by
          refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
          · rw [Ideal.span_singleton_mul_span_singleton, ← pow_succ']
            exact le_sup_left
          · refine le_trans ?_ le_sup_right
            calc Ideal.span {x} * I ^ (k + 2) ≤ I * I ^ (k + 2) := Ideal.mul_mono_left hxI
              _ = I ^ (k + 1 + 2) := (pow_succ' I (k + 2)).symm.trans (congrArg (I ^ ·) (by omega))
          · refine le_trans ?_ le_sup_right
            calc I ^ 2 * Ideal.span {x ^ (k + 1)} ≤ I ^ 2 * I ^ (k + 1) :=
                  Ideal.mul_mono_right hxk
              _ = I ^ (k + 1 + 2) := (pow_add I 2 (k + 1)).symm.trans (congrArg (I ^ ·) (by omega))
          · refine le_trans ?_ le_sup_right
            calc I ^ 2 * I ^ (k + 2) = I ^ (k + 1 + 2) * I := 
                  (pow_add I 2 (k + 2)).symm.trans
                    ((congrArg (I ^ ·) (by omega : 2 + (k + 2) = k + 1 + 2 + 1)).trans
                      (pow_succ I (k + 1 + 2)))
              _ ≤ I ^ (k + 1 + 2) := Ideal.mul_le_right

end OneLeg

end BsdB.RetryNoGo
