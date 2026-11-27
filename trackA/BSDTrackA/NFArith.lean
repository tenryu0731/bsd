import BSDTrackA.SqClass
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Arithmetic of number fields for the 2-descent

For a number field `K` with ring of integers `𝓞 K` and a prime `v` of `𝓞 K`:
* `ord v x` is the `v`-adic (additive) valuation of `x : K`, defined as the exponent of `v` in
  the fractional ideal `(x)`; it is related to Mathlib's `v.valuation` (`valuation_eq_exp`).
* `finite_sqClass`: for a finite set `S` of primes, the set of square classes of nonzero
  `a ∈ K` with `ord v a` even for every `v ∉ S` is finite. (This is the finiteness of the
  "Selmer group" `K(S, 2)`; it uses the finiteness of the class group and Dirichlet's unit
  theorem, both from Mathlib.)
-/

open NumberField IsDedekindDomain FractionalIdeal
open scoped nonZeroDivisors

namespace BSDTrackA.NF

variable {K : Type*} [Field K] [NumberField K]

/-- The additive `v`-adic valuation of `x : K` (the exponent of `v` in `(x)`). -/
noncomputable def ord (v : HeightOneSpectrum (𝓞 K)) (x : K) : ℤ :=
  count K v (spanSingleton (𝓞 K)⁰ x)

variable (v : HeightOneSpectrum (𝓞 K))

lemma ord_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : ord v (x * y) = ord v x + ord v y := by
  rw [ord, ← spanSingleton_mul_spanSingleton, count_mul K v (spanSingleton_ne_zero_iff.2 hx)
    (spanSingleton_ne_zero_iff.2 hy)]
  rfl

lemma ord_pow (x : K) (n : ℕ) : ord v (x ^ n) = n * ord v x := by
  rw [ord, ← spanSingleton_pow, count_pow]
  rfl

lemma ord_neg (x : K) : ord v (-x) = ord v x := by
  unfold ord
  congr 1
  rw [spanSingleton_eq_spanSingleton]
  exact ⟨-1, by simp⟩

lemma ord_unit (u : (𝓞 K)ˣ) : ord v ((u : 𝓞 K) : K) = 0 := by
  unfold ord
  have : spanSingleton (𝓞 K)⁰ ((u : 𝓞 K) : K) = 1 := by
    rw [← spanSingleton_one, spanSingleton_eq_spanSingleton]
    exact ⟨u⁻¹, by simp [Units.smul_def, Algebra.smul_def]⟩
  rw [this, count_one]

lemma valuation_eq_exp {x : K} (hx : x ≠ 0) : v.valuation K x = WithZero.exp (-ord v x) := by
  obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hn0 : n ≠ 0 := by rintro rfl; simp at hx
  have hI : spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K n / algebraMap (𝓞 K) K d) =
      spanSingleton (𝓞 K)⁰ ((algebraMap (𝓞 K) K d)⁻¹) * ↑(Ideal.span {n}) := by
    rw [coeIdeal_span_singleton, spanSingleton_mul_spanSingleton, div_eq_inv_mul]
  rw [ord, count_well_defined K v (spanSingleton_ne_zero_iff.2 hx) hI, map_div₀,
    v.valuation_of_algebraMap, v.valuation_of_algebraMap, v.intValuation_if_neg hn0,
    v.intValuation_if_neg hd0, ← WithZero.exp_sub]
  congr 1
  ring

lemma ord_add_eq_of_lt {a b : K} (hab : a + b ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ord v a < ord v b) : ord v (a + b) = ord v a := by
  have h' : v.valuation K b < v.valuation K a := by
    rw [valuation_eq_exp v ha, valuation_eq_exp v hb, WithZero.exp_lt_exp]; omega
  have := Valuation.map_add_eq_of_lt_left (v.valuation K) h'
  rw [valuation_eq_exp v hab, valuation_eq_exp v ha, WithZero.exp_inj] at this
  omega

lemma ord_nonneg_of_integral (r : 𝓞 K) : 0 ≤ ord v (r : K) := by
  rw [ord, ← coeIdeal_span_singleton]
  exact count_coeIdeal_nonneg K v _

lemma finite_ord_ne_zero (x : K) : {v : HeightOneSpectrum (𝓞 K) | ord v x ≠ 0}.Finite :=
  Filter.eventually_cofinite.1 (finite_factors (spanSingleton (𝓞 K)⁰ x))

/-! ### Finiteness of `K(S, 2)` -/

/-- The nonzero elements of `K` whose valuations are even outside `S`. -/
def Gs (S : Set (HeightOneSpectrum (𝓞 K))) : Set K :=
  {a | a ≠ 0 ∧ ∀ v ∉ S, Even (ord v a)}

/-- `∏_v v^{⌊ord_v(a)/2⌋}`. -/
noncomputable def halfIdeal (a : K) : FractionalIdeal (𝓞 K)⁰ K :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K), (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ (ord v a / 2)

lemma count_halfIdeal (a : K) (w : HeightOneSpectrum (𝓞 K)) :
    count K w (halfIdeal a) = ord w a / 2 := by
  refine count_finprod K w (fun v => ord v a / 2) ?_
  refine Filter.eventually_cofinite.2 ((finite_ord_ne_zero a).subset fun v hv => ?_)
  intro h0
  apply hv
  simp only [h0, Int.zero_ediv]

lemma halfIdeal_ne_zero (a : K) : halfIdeal a ≠ 0 :=
  finprod_induction (fun I => I ≠ 0) one_ne_zero (fun _ _ => mul_ne_zero)
    (fun v => zpow_ne_zero _ (coeIdeal_ne_zero.2 v.ne_bot))

lemma eq_of_count_eq {I J : FractionalIdeal (𝓞 K)⁰ K} (hI : I ≠ 0) (hJ : J ≠ 0)
    (h : ∀ v, count K v I = count K v J) : I = J := by
  rw [← finprod_heightOneSpectrum_factorization' K hI,
    ← finprod_heightOneSpectrum_factorization' K hJ]
  simp_rw [h]

lemma exists_unit_of_same_data {S : Set (HeightOneSpectrum (𝓞 K))} {a b : K}
    (ha : a ∈ Gs S) (hb : b ∈ Gs S)
    (hpar : ∀ v ∈ S, (ord v a : ZMod 2) = ord v b)
    (hcl : ClassGroup.mk K (Units.mk0 (halfIdeal a) (halfIdeal_ne_zero a)) =
      ClassGroup.mk K (Units.mk0 (halfIdeal b) (halfIdeal_ne_zero b))) :
    ∃ u : (𝓞 K)ˣ, ∃ c : K, c ≠ 0 ∧ b = ((u : 𝓞 K) : K) * a * c ^ 2 := by
  set A := Units.mk0 (halfIdeal a) (halfIdeal_ne_zero a)
  set B := Units.mk0 (halfIdeal b) (halfIdeal_ne_zero b)
  have h1 : ClassGroup.mk K (B * A⁻¹) = 1 := by rw [map_mul, map_inv, hcl, mul_inv_cancel]
  rw [ClassGroup.mk_eq_one_iff] at h1
  set c := Submodule.IsPrincipal.generator ((B * A⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    Submodule (𝓞 K) K)
  have hc : ((B * A⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      spanSingleton (𝓞 K)⁰ c := eq_spanSingleton_of_principal _
  have hc0 : c ≠ 0 := by
    intro h0
    apply Units.ne_zero (B * A⁻¹)
    rw [hc, h0, spanSingleton_zero]
  have hBA : halfIdeal b = spanSingleton (𝓞 K)⁰ c * halfIdeal a := by
    rw [← hc, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_mk0,
      mul_assoc, inv_mul_cancel₀ (halfIdeal_ne_zero a), mul_one]
  have hcount : ∀ w, ord w b / 2 = ord w c + ord w a / 2 := by
    intro w
    have := congrArg (count K w) hBA
    rwa [count_halfIdeal, count_mul K w (spanSingleton_ne_zero_iff.2 hc0)
      (halfIdeal_ne_zero a), count_halfIdeal] at this
  have hord : ∀ w, ord w b = ord w (a * c ^ 2) := by
    intro w
    rw [ord_mul w ha.1 (pow_ne_zero 2 hc0), ord_pow]
    have e3 := hcount w
    have hmod : ord w b % 2 = ord w a % 2 := by
      by_cases hw : w ∈ S
      · have := hpar w hw
        rw [ZMod.intCast_eq_intCast_iff'] at this
        exact this.symm
      · obtain ⟨k, hk⟩ := ha.2 w hw
        obtain ⟨l, hl⟩ := hb.2 w hw
        omega
    push_cast
    omega
  have hspan : spanSingleton (𝓞 K)⁰ (a * c ^ 2) = spanSingleton (𝓞 K)⁰ b :=
    eq_of_count_eq (spanSingleton_ne_zero_iff.2 (mul_ne_zero ha.1 (pow_ne_zero 2 hc0)))
      (spanSingleton_ne_zero_iff.2 hb.1) (fun w => (hord w).symm)
  obtain ⟨z, hz⟩ := spanSingleton_eq_spanSingleton.1 hspan
  refine ⟨z, c, hc0, ?_⟩
  rw [← hz, Units.smul_def, Algebra.smul_def]
  ring

/-- The square classes of units of `𝓞 K` form a finite set (Dirichlet's unit theorem). -/
lemma finite_range_units :
    (Set.range (fun u : (𝓞 K)ˣ => sqClass ((u : 𝓞 K) : K))).Finite := by
  let ψ : (𝓞 K)ˣ →* SqClass K :=
    SqClass.mk.comp (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K))
  have hψ : ∀ u : (𝓞 K)ˣ, sqClass ((u : 𝓞 K) : K) = ψ u := by
    intro u
    have hu : ((u : 𝓞 K) : K) ≠ 0 := by simp
    rw [sqClass_of_ne hu]
    simp only [ψ, MonoidHom.comp_apply]
    congr 1
    ext
    simp
  have htors : IsMulTorsion ψ.range := by
    intro g
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨2, by norm_num, ?_⟩
    ext
    simp [sq, SqClass.mul_self]
  have : Group.FG ψ.range := inferInstance
  have := CommGroup.finite_of_fg_isMulTorsion ψ.range htors
  refine (Set.toFinite (ψ.range : Set (SqClass K))).subset ?_
  rintro _ ⟨u, rfl⟩
  exact ⟨u, (hψ u).symm⟩

/-- **Finiteness of `K(S, 2)`**: for a finite set `S` of primes, only finitely many square classes
contain an element whose valuations are even outside `S`. -/
theorem finite_sqClass {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    {c : SqClass K | ∃ a ∈ Gs S, sqClass a = c}.Finite := by
  classical
  have : Finite S := hS.to_subtype
  let Φ : K → (S → ZMod 2) × ClassGroup (𝓞 K) := fun a =>
    (fun v => (ord v.1 a : ZMod 2), ClassGroup.mk K (Units.mk0 (halfIdeal a) (halfIdeal_ne_zero a)))
  let rep : (S → ZMod 2) × ClassGroup (𝓞 K) → K := fun t =>
    if h : ∃ a ∈ Gs S, Φ a = t then h.choose else 1
  have hU := finite_range_units (K := K)
  refine ((Set.finite_univ (α := (S → ZMod 2) × ClassGroup (𝓞 K))).prod hU).image
    (fun p => sqClass (rep p.1) * p.2) |>.subset ?_
  rintro _ ⟨b, hb, rfl⟩
  have hex : ∃ a ∈ Gs S, Φ a = Φ b := ⟨b, hb, rfl⟩
  have hrep : rep (Φ b) = hex.choose := by simp only [rep, dif_pos hex]
  obtain ⟨ha, hΦ⟩ := hex.choose_spec
  set a := hex.choose
  have hpar : ∀ v ∈ S, (ord v a : ZMod 2) = ord v b := fun v hv =>
    congrFun (congrArg Prod.fst hΦ) ⟨v, hv⟩
  have hcl := congrArg Prod.snd hΦ
  obtain ⟨u, c, hc0, hbu⟩ := exists_unit_of_same_data ha hb hpar hcl
  refine ⟨(Φ b, sqClass ((u : 𝓞 K) : K)), ⟨Set.mem_univ _, u, rfl⟩, ?_⟩
  have hu : ((u : 𝓞 K) : K) ≠ 0 := by simp
  simp only
  rw [hrep, hbu, sqClass_mul_sq (mul_ne_zero hu ha.1) hc0, sqClass_mul hu ha.1, mul_comm]

end BSDTrackA.NF
