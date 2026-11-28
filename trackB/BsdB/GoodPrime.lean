import BsdB.LocalImage
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# The local descent image at a good odd prime

Let `p` be odd and `W/ℚ_[p]` have roots `e₁, e₂, e₃ ∈ ℤ_[p]` that are distinct mod `p`
(`‖eᵢ‖ ≤ 1`, `‖eᵢ - eⱼ‖ = 1`). Then **every** pair of unit square classes lies in the image of the
local descent map (`unit_classes_mem_range`).

Proof: the descent map of the reduction `W̃/𝔽_p` (Track A's `descentHom` over `ZMod p`) has kernel
`2W̃(𝔽_p)`, so its image has `#W̃(𝔽_p)/2 = #W̃(𝔽_p)[2] = 4` elements, which is all of
`(𝔽_pˣ/(𝔽_pˣ)²)²`. A preimage is lifted to `W(ℚ_[p])` by Hensel, and square classes of units are
detected mod `p` (`sqClass_eq_iff_toZMod`).
-/

open WeierstrassCurve WeierstrassCurve.Affine BSDTrackA

namespace BsdB.GoodPrime

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### Square classes of units are detected mod `p` -/

lemma toZMod_eq_zero_iff (z : ℤ_[p]) : PadicInt.toZMod z = 0 ↔ ‖z‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]

lemma norm_eq_one_iff_toZMod_ne_zero (z : ℤ_[p]) : ‖z‖ = 1 ↔ PadicInt.toZMod z ≠ 0 := by
  rw [Ne, toZMod_eq_zero_iff, not_lt]
  exact ⟨fun h => h.ge, fun h => le_antisymm (PadicInt.norm_le_one z) h⟩

lemma isSquare_iff_toZMod (hp2 : p ≠ 2) {w : ℤ_[p]} (hw : ‖w‖ = 1) :
    (∃ r : ℚ_[p], r ^ 2 = w) ↔ ∃ s : ZMod p, s ^ 2 = PadicInt.toZMod w := by
  constructor
  · rintro ⟨r, hr⟩
    have hr1 : ‖r‖ ≤ 1 := by
      have : ‖r‖ ^ 2 = 1 := by rw [← norm_pow, hr, ← PadicInt.norm_def, hw]
      nlinarith [norm_nonneg r]
    set R : ℤ_[p] := ⟨r, hr1⟩ with hR
    refine ⟨PadicInt.toZMod R, ?_⟩
    rw [← map_pow]
    congr 1
    ext
    rw [PadicInt.coe_pow]
    exact hr
  · rintro ⟨s, hs⟩
    set a : ℤ_[p] := ((s.val : ℕ) : ℤ_[p]) with ha
    have has : PadicInt.toZMod a = s := by simp [a]
    have hw0 : PadicInt.toZMod w ≠ 0 := (norm_eq_one_iff_toZMod_ne_zero w).1 hw
    have hs0 : s ≠ 0 := by rintro rfl; rw [← hs] at hw0; simp at hw0
    have ha1 : ‖a‖ = 1 := (norm_eq_one_iff_toZMod_ne_zero a).2 (by rw [has]; exact hs0)
    have hlt : ‖w - a ^ 2‖ < 1 := by
      rw [← toZMod_eq_zero_iff, map_sub, map_pow, has, hs, sub_self]
    have key := PadicSq.sqClass_eq_of_norm_sub_lt hp2 (x := (w : ℚ_[p])) (y := (a : ℚ_[p]) ^ 2)
      (by
        rw [show (w : ℚ_[p]) - (a : ℚ_[p]) ^ 2 = ((w - a ^ 2 : ℤ_[p]) : ℚ_[p]) by push_cast; ring,
          ← PadicInt.norm_def, norm_pow, ← PadicInt.norm_def, ha1, one_pow]
        exact hlt)
    rw [sqClass_sq] at key
    have hw0' : (w : ℚ_[p]) ≠ 0 := by
      intro h0; rw [PadicInt.norm_def, h0, norm_zero] at hw; exact zero_ne_one hw
    exact (sqClass_eq_one_iff hw0').1 key

lemma sqClass_eq_iff_eq_mul (c d : SqClass ℚ_[p]) : c = d ↔ c * d = 1 := by
  constructor
  · rintro rfl; exact SqClass.mul_self c
  · intro h
    calc c = c * (d * d) := by rw [SqClass.mul_self, mul_one]
      _ = (c * d) * d := by rw [mul_assoc]
      _ = d := by rw [h, one_mul]

lemma sqClass_eq_iff_eq_mul' {F : Type*} [Field F] (c d : SqClass F) : c = d ↔ c * d = 1 := by
  constructor
  · rintro rfl; exact SqClass.mul_self c
  · intro h
    calc c = c * (d * d) := by rw [SqClass.mul_self, mul_one]
      _ = (c * d) * d := by rw [mul_assoc]
      _ = d := by rw [h, one_mul]

/-- Square classes of `p`-adic units are detected by their reductions mod `p` (`p` odd). -/
lemma sqClass_eq_iff_toZMod (hp2 : p ≠ 2) {u v : ℤ_[p]} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    sqClass (u : ℚ_[p]) = sqClass (v : ℚ_[p]) ↔
      sqClass (PadicInt.toZMod u) = sqClass (PadicInt.toZMod v) := by
  have hu0 : (u : ℚ_[p]) ≠ 0 := by
    intro h0; rw [PadicInt.norm_def, h0, norm_zero] at hu; exact zero_ne_one hu
  have hv0 : (v : ℚ_[p]) ≠ 0 := by
    intro h0; rw [PadicInt.norm_def, h0, norm_zero] at hv; exact zero_ne_one hv
  have hu0' := (norm_eq_one_iff_toZMod_ne_zero u).1 hu
  have hv0' := (norm_eq_one_iff_toZMod_ne_zero v).1 hv
  have huv : ‖u * v‖ = 1 := by rw [norm_mul, hu, hv, one_mul]
  rw [sqClass_eq_iff_eq_mul' (sqClass (PadicInt.toZMod u)),
    sqClass_eq_iff_eq_mul' (sqClass (u : ℚ_[p])), ← sqClass_mul hu0 hv0,
    ← sqClass_mul hu0' hv0', sqClass_eq_one_iff (mul_ne_zero hu0 hv0),
    sqClass_eq_one_iff (mul_ne_zero hu0' hv0')]
  have := isSquare_iff_toZMod hp2 huv
  rw [map_mul, PadicInt.coe_mul] at this
  exact this

/-! ### The descent map over `𝔽_p` is surjective -/

instance finitePoint {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F) :
    Finite W.toAffine.Point := by
  classical
  refine Finite.of_injective (fun P : W.toAffine.Point => match P with
    | .zero => (none : Option (F × F))
    | .some x y _ => some (x, y)) ?_
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) hPQ <;> simp_all

lemma sqClass_one' {F : Type*} [Field F] : sqClass (1 : F) = 1 := by
  simpa using sqClass_sq (1 : F)

lemma two_ne_zero_zmod (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h0
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this)

/-- `𝔽_pˣ/(𝔽_pˣ)²` has at most two elements. -/
lemma sqClass_zmod_cases (hp2 : p ≠ 2) {g : ZMod p} (hg : ¬ IsSquare g) (c : SqClass (ZMod p)) :
    c = 1 ∨ c = sqClass g := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hg0 : g ≠ 0 := by rintro rfl; exact hg ⟨0, by ring⟩
  obtain ⟨u, rfl⟩ := SqClass.mk_surjective c
  have hu0 : (u : ZMod p) ≠ 0 := u.ne_zero
  have hc : SqClass.mk u = sqClass (u : ZMod p) := by
    rw [sqClass_of_ne hu0]; congr 1; ext; simp
  rw [hc]
  by_cases hsq : IsSquare (u : ZMod p)
  · left
    obtain ⟨r, hr⟩ := hsq
    rw [sqClass_eq_one_iff hu0]; exact ⟨r, by rw [hr]; ring⟩
  · right
    have h1 := (quadraticChar_neg_one_iff_not_isSquare (F := ZMod p)).2 hsq
    have h2 := (quadraticChar_neg_one_iff_not_isSquare (F := ZMod p)).2 hg
    have hm : quadraticChar (ZMod p) ((u : ZMod p) * g) = 1 := by
      rw [map_mul, h1, h2]; norm_num
    obtain ⟨r, hr⟩ := (quadraticChar_one_iff_isSquare (mul_ne_zero hu0 hg0)).1 hm
    exact sqClass_eq_of_mul_eq_sq hu0 hg0 (c := r) (by rw [hr]; ring)

lemma card_sqClass_pair_le (hp2 : p ≠ 2) :
    Finite (Additive (SqClass (ZMod p)) × Additive (SqClass (ZMod p))) ∧
      Nat.card (Additive (SqClass (ZMod p)) × Additive (SqClass (ZMod p))) ≤ 4 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  obtain ⟨g, hg⟩ := FiniteField.exists_nonsquare hchar
  have hsurj : Function.Surjective (fun b : Bool => (if b then sqClass g else 1 : SqClass (ZMod p))) := by
    intro c
    rcases sqClass_zmod_cases hp2 hg c with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  have hfin : Finite (SqClass (ZMod p)) := Finite.of_surjective _ hsurj
  have hcard : Nat.card (SqClass (ZMod p)) ≤ 2 := by
    have := Nat.card_le_card_of_surjective _ hsurj
    simpa using this
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_prod]
  have : Nat.card (Additive (SqClass (ZMod p))) = Nat.card (SqClass (ZMod p)) := rfl
  rw [this]
  nlinarith

/-- **The descent map of `y² = (x-ẽ₁)(x-ẽ₂)(x-ẽ₃)` over `𝔽_p` is surjective** (`p` odd). -/
theorem descentHom_zmod_surjective (hp2 : p ≠ 2) {e₁ e₂ e₃ : ZMod p} (h₁₂ : e₁ ≠ e₂)
    (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) :
    Function.Surjective (descentHom (ofRoots e₁ e₂ e₃) e₁ e₂ e₃ (isRoots_ofRoots e₁ e₂ e₃)
      (two_ne_zero_zmod hp2) h₁₂ h₁₃ h₂₃) := by
  set f := descentHom (ofRoots e₁ e₂ e₃) e₁ e₂ e₃ (isRoots_ofRoots e₁ e₂ e₃)
      (two_ne_zero_zmod hp2) h₁₂ h₁₃ h₂₃
  obtain ⟨hfin, hle⟩ := card_sqClass_pair_le hp2
  have hrange : Nat.card f.range = 4 := by
    rw [← AddSubgroup.index_ker, ker_descentHom_eq, index_two_eq_card_ker_of_finite,
      card_ker_two (isRoots_ofRoots e₁ e₂ e₃) (two_ne_zero_zmod hp2) h₁₂ h₁₃ h₂₃]
  have htop : f.range = ⊤ := by
    apply AddSubgroup.eq_top_of_card_eq
    exact le_antisymm (Nat.card_le_card_of_injective _ Subtype.coe_injective) (hrange ▸ hle)
  intro d
  have : d ∈ f.range := by rw [htop]; trivial
  exact this

/-! ### Lifting to `ℚ_[p]` -/

lemma norm_coe_eq (z : ℤ_[p]) : ‖(z : ℚ_[p])‖ = ‖z‖ := rfl

/-- An element of `ℚ_[p]` of norm `≤ 1`, as a `p`-adic integer. -/
def toInt (e : ℚ_[p]) (he : ‖e‖ ≤ 1) : ℤ_[p] := ⟨e, (PadicInt.mem_subring_iff p).2 he⟩

@[simp] lemma coe_toInt (e : ℚ_[p]) (he : ‖e‖ ≤ 1) : ((toInt e he : ℤ_[p]) : ℚ_[p]) = e := rfl

/-- Transfer of a square-class identity from `𝔽_p` to `ℚ_[p]`. -/
lemma lift_class (hp2 : p ≠ 2) {u v : ℤ_[p]} (hu : PadicInt.toZMod u ≠ 0)
    (hv : PadicInt.toZMod v ≠ 0)
    (h : sqClass (PadicInt.toZMod u) = sqClass (PadicInt.toZMod v)) :
    sqClass (u : ℚ_[p]) = sqClass (v : ℚ_[p]) :=
  (sqClass_eq_iff_toZMod hp2 ((norm_eq_one_iff_toZMod_ne_zero u).2 hu)
    ((norm_eq_one_iff_toZMod_ne_zero v).2 hv)).2 h

lemma lift_class' (hp2 : p ≠ 2) {u v : ℤ_[p]} (hv : PadicInt.toZMod v ≠ 0)
    (hu : PadicInt.toZMod u ≠ 0)
    (h : sqClass (PadicInt.toZMod u) = sqClass (PadicInt.toZMod v)) :
    sqClass (u : ℚ_[p]) = sqClass (v : ℚ_[p]) := lift_class hp2 hu hv h

variable {W : WeierstrassCurve ℚ_[p]} {e₁ e₂ e₃ : ℚ_[p]}

/-- **Good odd primes**: if the roots are `p`-integral and distinct mod `p`, every pair of unit
square classes is a local descent image. -/
theorem unit_classes_mem_range (hp2 : p ≠ 2) (h : IsRoots W e₁ e₂ e₃) (h₁₂ : e₁ ≠ e₂)
    (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) (b₁ : ‖e₁‖ ≤ 1) (b₂ : ‖e₂‖ ≤ 1) (b₃ : ‖e₃‖ ≤ 1)
    (u₁₂ : ‖e₁ - e₂‖ = 1) (u₁₃ : ‖e₁ - e₃‖ = 1) (u₂₃ : ‖e₂ - e₃‖ = 1) {a b : ℚ_[p]}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (Additive.ofMul (sqClass a), Additive.ofMul (sqClass b)) ∈
      Set.range (descentHom W e₁ e₂ e₃ h two_ne_zero h₁₂ h₁₃ h₂₃) := by
  set ε₁ : ℤ_[p] := toInt e₁ b₁
  set ε₂ : ℤ_[p] := toInt e₂ b₂
  set ε₃ : ℤ_[p] := toInt e₃ b₃
  set A : ℤ_[p] := toInt a ha.le
  set B : ℤ_[p] := toInt b hb.le
  have hA : PadicInt.toZMod A ≠ 0 := (norm_eq_one_iff_toZMod_ne_zero A).1 ha
  have hB : PadicInt.toZMod B ≠ 0 := (norm_eq_one_iff_toZMod_ne_zero B).1 hb
  have unit_sub : ∀ {e e' : ℚ_[p]} (be : ‖e‖ ≤ 1) (be' : ‖e'‖ ≤ 1), ‖e - e'‖ = 1 →
      PadicInt.toZMod (toInt e be) - PadicInt.toZMod (toInt e' be') ≠ 0 := by
    intro e e' be be' hu
    rw [← map_sub]
    exact (norm_eq_one_iff_toZMod_ne_zero _).1 hu
  have d₁₂ := unit_sub b₁ b₂ u₁₂
  have d₁₃ := unit_sub b₁ b₃ u₁₃
  have d₂₃ := unit_sub b₂ b₃ u₂₃
  set t₁ := PadicInt.toZMod ε₁
  set t₂ := PadicInt.toZMod ε₂
  set t₃ := PadicInt.toZMod ε₃
  have ht₁₂ : t₁ ≠ t₂ := sub_ne_zero.1 d₁₂
  have ht₁₃ : t₁ ≠ t₃ := sub_ne_zero.1 d₁₃
  have ht₂₃ : t₂ ≠ t₃ := sub_ne_zero.1 d₂₃
  obtain ⟨Pt, hPt⟩ := descentHom_zmod_surjective hp2 ht₁₂ ht₁₃ ht₂₃
    (Additive.ofMul (sqClass (PadicInt.toZMod A)), Additive.ofMul (sqClass (PadicInt.toZMod B)))
  have hP₁ : deltaPt (ofRoots t₁ t₂ t₃) t₁ t₂ t₃ Pt = sqClass (PadicInt.toZMod A) :=
    congrArg (fun d => Additive.toMul d.1) hPt
  have hP₂ : deltaPt (ofRoots t₁ t₂ t₃) t₂ t₁ t₃ Pt = sqClass (PadicInt.toZMod B) :=
    congrArg (fun d => Additive.toMul d.2) hPt
  suffices H : ∃ P : W.toAffine.Point, deltaPt W e₁ e₂ e₃ P = sqClass a ∧
      deltaPt W e₂ e₁ e₃ P = sqClass b by
    obtain ⟨P, h1, h2⟩ := H
    exact ⟨P, by
      show (Additive.ofMul (deltaPt W e₁ e₂ e₃ P), Additive.ofMul (deltaPt W e₂ e₁ e₃ P)) = _
      rw [h1, h2]⟩
  have cA : (A : ℚ_[p]) = a := rfl
  have cB : (B : ℚ_[p]) = b := rfl
  have c₁ : (ε₁ : ℚ_[p]) = e₁ := rfl
  have c₂ : (ε₂ : ℚ_[p]) = e₂ := rfl
  have c₃ : (ε₃ : ℚ_[p]) = e₃ := rfl
  have h1ne : PadicInt.toZMod (1 : ℤ_[p]) ≠ 0 := by rw [map_one]; exact one_ne_zero
  rcases Pt with _ | ⟨x, y, hxy⟩
  · -- the zero point: both classes trivial
    change (1 : SqClass (ZMod p)) = _ at hP₁
    change (1 : SqClass (ZMod p)) = _ at hP₂
    have ea := lift_class hp2 hA h1ne (by rw [← hP₁, map_one, sqClass_one'])
    have eb := lift_class hp2 hB h1ne (by rw [← hP₂, map_one, sqClass_one'])
    rw [cA, PadicInt.coe_one, sqClass_one'] at ea
    rw [cB, PadicInt.coe_one, sqClass_one'] at eb
    exact ⟨0, ea.symm, eb.symm⟩
  rw [deltaPt_some] at hP₁ hP₂
  by_cases hx₁ : x = t₁
  · subst hx₁
    rw [delta_self] at hP₁
    rw [delta_of_ne ht₁₂] at hP₂
    have ea := lift_class' hp2 (u := (ε₁ - ε₂) * (ε₁ - ε₃)) hA
      (by rw [map_mul, map_sub, map_sub]; exact mul_ne_zero d₁₂ d₁₃)
      (by rw [map_mul, map_sub, map_sub]; exact hP₁)
    have eb := lift_class' hp2 (u := ε₁ - ε₂) hB (by rw [map_sub]; exact d₁₂)
      (by rw [map_sub]; exact hP₂)
    push_cast at ea eb
    refine ⟨twoTorsionPt h two_ne_zero h₁₂ h₁₃ h₂₃ e₁ (Or.inl rfl), ?_, ?_⟩
    · show delta e₁ e₂ e₃ e₁ = _; rw [delta_self]; exact ea
    · show delta e₂ e₁ e₃ e₁ = _; rw [delta_of_ne h₁₂]; exact eb
  by_cases hx₂ : x = t₂
  · subst hx₂
    rw [delta_of_ne (Ne.symm ht₁₂)] at hP₁
    rw [delta_self] at hP₂
    have ea := lift_class' hp2 (u := ε₂ - ε₁) hA
      (by rw [map_sub]; exact sub_ne_zero.2 (Ne.symm ht₁₂))
      (by rw [map_sub]; exact hP₁)
    have eb := lift_class' hp2 (u := (ε₂ - ε₁) * (ε₂ - ε₃)) hB
      (by rw [map_mul, map_sub, map_sub]; exact mul_ne_zero (sub_ne_zero.2 (Ne.symm ht₁₂)) d₂₃)
      (by rw [map_mul, map_sub, map_sub]; exact hP₂)
    push_cast at ea eb
    refine ⟨twoTorsionPt h two_ne_zero h₁₂ h₁₃ h₂₃ e₂ (Or.inr (Or.inl rfl)), ?_, ?_⟩
    · show delta e₁ e₂ e₃ e₂ = _; rw [delta_of_ne (Ne.symm h₁₂)]; exact ea
    · show delta e₂ e₁ e₃ e₂ = _; rw [delta_self]; exact eb
  by_cases hx₃ : x = t₃
  · subst hx₃
    rw [delta_of_ne (Ne.symm ht₁₃)] at hP₁
    rw [delta_of_ne (Ne.symm ht₂₃)] at hP₂
    have ea := lift_class' hp2 (u := ε₃ - ε₁) hA
      (by rw [map_sub]; exact sub_ne_zero.2 (Ne.symm ht₁₃))
      (by rw [map_sub]; exact hP₁)
    have eb := lift_class' hp2 (u := ε₃ - ε₂) hB
      (by rw [map_sub]; exact sub_ne_zero.2 (Ne.symm ht₂₃))
      (by rw [map_sub]; exact hP₂)
    push_cast at ea eb
    refine ⟨twoTorsionPt h two_ne_zero h₁₂ h₁₃ h₂₃ e₃ (Or.inr (Or.inr rfl)), ?_, ?_⟩
    · show delta e₁ e₂ e₃ e₃ = _; rw [delta_of_ne (Ne.symm h₁₃)]; exact ea
    · show delta e₂ e₁ e₃ e₃ = _; rw [delta_of_ne (Ne.symm h₂₃)]; exact eb
  -- a non-2-torsion point: lift `x` and solve for `y` by Hensel
  rw [delta_of_ne hx₁] at hP₁
  rw [delta_of_ne hx₂] at hP₂
  have heqt := ((isRoots_ofRoots t₁ t₂ t₃).equation_iff (two_ne_zero_zmod hp2) x y).1 hxy.1
  simp only [ofRoots, zero_mul, add_zero] at heqt
  have hprod : (x - t₁) * (x - t₂) * (x - t₃) = y ^ 2 := by
    have h4 : (4 : ZMod p) ≠ 0 := four_ne_zero' (two_ne_zero_zmod hp2)
    apply mul_left_cancel₀ h4
    linear_combination -heqt
  set X : ℤ_[p] := ((x.val : ℕ) : ℤ_[p])
  have hX : PadicInt.toZMod X = x := by simp [X]
  have r₁ : PadicInt.toZMod (X - ε₁) = x - t₁ := by rw [map_sub, hX]
  have r₂ : PadicInt.toZMod (X - ε₂) = x - t₂ := by rw [map_sub, hX]
  have r₃ : PadicInt.toZMod (X - ε₃) = x - t₃ := by rw [map_sub, hX]
  have n₁ : x - t₁ ≠ 0 := sub_ne_zero.2 hx₁
  have n₂ : x - t₂ ≠ 0 := sub_ne_zero.2 hx₂
  have n₃ : x - t₃ ≠ 0 := sub_ne_zero.2 hx₃
  set Fx : ℤ_[p] := (X - ε₁) * (X - ε₂) * (X - ε₃)
  have rF : PadicInt.toZMod Fx = y ^ 2 := by
    simp only [Fx, map_mul, r₁, r₂, r₃]; exact hprod
  have hF0 : PadicInt.toZMod Fx ≠ 0 := by
    rw [rF, ← hprod]; exact mul_ne_zero (mul_ne_zero n₁ n₂) n₃
  have eF := lift_class hp2 hF0 h1ne (by
    rw [rF, map_one, sqClass_sq, sqClass_one'])
  rw [PadicInt.coe_one, sqClass_one'] at eF
  have hF0' : (Fx : ℚ_[p]) ≠ 0 := by
    intro h0
    have : ‖Fx‖ = 1 := (norm_eq_one_iff_toZMod_ne_zero Fx).2 hF0
    rw [← norm_coe_eq, h0, norm_zero] at this
    exact zero_ne_one this
  obtain ⟨Y, hY⟩ := (sqClass_eq_one_iff hF0').1 eF
  set xq : ℚ_[p] := (X : ℚ_[p])
  set yq : ℚ_[p] := (2 * Y - W.a₁ * xq - W.a₃) / 2
  have hEq : W.toAffine.Equation xq yq := by
    rw [h.equation_iff two_ne_zero]
    have : 2 * yq + W.a₁ * xq + W.a₃ = 2 * Y := by simp only [yq]; field_simp; ring
    rw [this, mul_pow, hY]
    simp only [Fx, xq]; push_cast; rw [c₁, c₂, c₃]; ring
  have hns := (W.toAffine.equation_iff_nonsingular_of_Δ_ne_zero
    (h.Δ_ne_zero two_ne_zero h₁₂ h₁₃ h₂₃)).1 hEq
  have hxq₁ : xq ≠ e₁ := by
    intro h0; apply n₁; rw [← r₁]
    have : X - ε₁ = 0 := by ext; push_cast; rw [c₁]; exact sub_eq_zero.2 h0
    rw [this, map_zero]
  have hxq₂ : xq ≠ e₂ := by
    intro h0; apply n₂; rw [← r₂]
    have : X - ε₂ = 0 := by ext; push_cast; rw [c₂]; exact sub_eq_zero.2 h0
    rw [this, map_zero]
  have ea := lift_class hp2 (u := X - ε₁) (by rw [r₁]; exact n₁) hA (by rw [r₁]; exact hP₁)
  have eb := lift_class hp2 (u := X - ε₂) (by rw [r₂]; exact n₂) hB (by rw [r₂]; exact hP₂)
  push_cast at ea eb
  refine ⟨.some xq yq hns, ?_, ?_⟩
  · rw [deltaPt_some, delta_of_ne hxq₁]; exact ea
  · rw [deltaPt_some, delta_of_ne hxq₂]; exact eb

/-- **The 2-Selmer local condition at a good odd prime** contains every pair of `p`-adic unit
classes. Together with `Selmer.selmer2_subset` (Selmer classes are unramified outside the bad
primes) this makes `Sel⁽²⁾` a finite computation at the bad primes only. -/
theorem mem_localCond_of_units {W : WeierstrassCurve ℚ} {e₁ e₂ e₃ : ℚ} (hp2 : p ≠ 2)
    (h : IsRoots W e₁ e₂ e₃) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    (b₁ : ‖((e₁ : ℚ) : ℚ_[p])‖ ≤ 1) (b₂ : ‖((e₂ : ℚ) : ℚ_[p])‖ ≤ 1)
    (b₃ : ‖((e₃ : ℚ) : ℚ_[p])‖ ≤ 1)
    (u₁₂ : ‖((e₁ - e₂ : ℚ) : ℚ_[p])‖ = 1) (u₁₃ : ‖((e₁ - e₃ : ℚ) : ℚ_[p])‖ = 1)
    (u₂₃ : ‖((e₂ - e₃ : ℚ) : ℚ_[p])‖ = 1) {a b : ℚ} (ha : ‖((a : ℚ) : ℚ_[p])‖ = 1)
    (hb : ‖((b : ℚ) : ℚ_[p])‖ = 1) :
    (Additive.ofMul (sqClass a), Additive.ofMul (sqClass b)) ∈
      Selmer.localCond h h₁₂ h₁₃ h₂₃ (Rat.castHom ℚ_[p]) := by
  have key := unit_classes_mem_range (W := W.map (Rat.castHom ℚ_[p])) hp2
    (h.map (Rat.castHom ℚ_[p])) (fun h' => h₁₂ ((Rat.castHom ℚ_[p]).injective h'))
    (fun h' => h₁₃ ((Rat.castHom ℚ_[p]).injective h'))
    (fun h' => h₂₃ ((Rat.castHom ℚ_[p]).injective h')) (by simpa using b₁) (by simpa using b₂)
    (by simpa using b₃) (by simpa using u₁₂) (by simpa using u₁₃) (by simpa using u₂₃)
    (a := (a : ℚ_[p])) (b := (b : ℚ_[p])) ha hb
  obtain ⟨P, hP⟩ := key
  refine ⟨P, ?_⟩
  show Selmer.descentL h h₁₂ h₁₃ h₂₃ (Rat.castHom ℚ_[p]) P = _
  have e1 : Selmer.locMap (Rat.castHom ℚ_[p])
      (Additive.ofMul (sqClass a), Additive.ofMul (sqClass b)) =
      (Additive.ofMul (sqClass (a : ℚ_[p])), Additive.ofMul (sqClass (b : ℚ_[p]))) := by
    show (Additive.ofMul (Selmer.sqMap (Rat.castHom ℚ_[p]) (sqClass a)),
      Additive.ofMul (Selmer.sqMap (Rat.castHom ℚ_[p]) (sqClass b))) = _
    rw [Selmer.sqMap_sqClass, Selmer.sqMap_sqClass]; rfl
  rw [e1]
  exact hP

end BsdB.GoodPrime
