import BsdB.SelTest

/-!
# Track B: the congruent-number curve `y² = x³ - 41²x` has Mordell–Weil rank exactly `2`

* Upper bound: the complete local description of `Sel⁽²⁾(E_n)` (`SelTest.card_selmer2_le`)
  and a kernel `decide` show `#Sel⁽²⁾(E₄₁) ≤ 16`, hence `rank ≤ 2`
  (`Selmer.two_pow_rank_add_two_le`, valid for every rank).
* Lower bound: the points `(-9, 120)`, `(841, 24360)` and the 2-torsion give at least nine
  distinct classes in the descent image `δ(E₄₁(ℚ))`; since `#δ(E(ℚ)) = 2^(rank+2)`, `rank ≥ 2`.
* Consequently `#Sel⁽²⁾(E₄₁) = 16` and `δ(E(ℚ)) = Sel⁽²⁾`, i.e. `Ш(E₄₁/ℚ)[2] = 0`.

Distinctness of classes is certified by local tests (`SelTest.sqClass_ne_of_sepTest`).
No analytic input is used: this is an algebraic rank computation.
-/

open WeierstrassCurve BSDTrackA

namespace BsdB.Rank41

open SelTest

lemma prime41 : Nat.Prime 41 := by decide
lemma sq41 : Squarefree 41 := prime41.squarefree
lemma odd41 : Odd 41 := by decide
lemma pf41 : Nat.primeFactorsList 41 = [41] := Nat.primeFactorsList_prime prime41

/-- The decidable count of Selmer candidates for `E₄₁`. -/
theorem card_filter41 :
    ((Dset 41 ×ˢ Dset 41).filter (fun ab => selTest 41 ab.1 ab.2)).card = 16 := by
  simp only [selTest, pf41]
  decide

abbrev h12 := CNLocal.ECN_ne₁₂ sq41
abbrev h13 := CNLocal.ECN_ne₁₃ sq41
abbrev h23 := CNLocal.ECN_ne₂₃ sq41

/-- `#Sel⁽²⁾(E₄₁) ≤ 16`. -/
theorem card_selmer2_le_16 :
    Nat.card (Selmer.selmer2 (ECN_isRoots 41) h12 h13 h23) ≤ 16 :=
  (card_selmer2_le sq41 odd41).trans card_filter41.le

/-- **`rank E₄₁(ℚ) ≤ 2`.** -/
theorem rank_le_two : Module.finrank ℤ (ECN 41).toAffine.Point ≤ 2 := by
  have h := (Selmer.two_pow_rank_add_two_le (ECN_isRoots 41) h12 h13 h23).trans card_selmer2_le_16
  by_contra hc
  replace hc := not_le.1 hc
  have : 2 ^ 5 ≤ 2 ^ (Module.finrank ℤ (ECN 41).toAffine.Point + 2) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-! ### Lower bound -/

noncomputable abbrev desc41 :=
  descentHom (ECN 41) 0 ((41 : ℕ) : ℚ) (-((41 : ℕ) : ℚ)) (ECN_isRoots 41) two_ne_zero h12 h13 h23

lemma ns41 {x y : ℚ} (h : y ^ 2 = x * (x - 41) * (x + 41)) : (ECN 41).toAffine.Nonsingular x y :=
  ((ECN 41).toAffine.equation_iff_nonsingular_of_Δ_ne_zero
    ((ECN_isRoots 41).Δ_ne_zero two_ne_zero h12 h13 h23)).1
    ((ECN_equation_iff 41 x y).2 (by push_cast; exact h))

lemma desc41_some {x y : ℚ} (h : (ECN 41).toAffine.Nonsingular x y) (hx0 : x ≠ 0)
    (hxn : x ≠ 41) :
    desc41 (.some x y h) = (Additive.ofMul (sqClass x), Additive.ofMul (sqClass (x - 41))) := by
  show (Additive.ofMul (deltaPt (ECN 41) 0 ((41 : ℕ) : ℚ) (-((41 : ℕ) : ℚ)) _),
    Additive.ofMul (deltaPt (ECN 41) ((41 : ℕ) : ℚ) 0 (-((41 : ℕ) : ℚ)) _)) = _
  rw [deltaPt_some, deltaPt_some, delta_of_ne hx0, delta_of_ne (by push_cast; exact hxn), sub_zero]
  push_cast; rfl

noncomputable def T1 : (ECN 41).toAffine.Point := .some 0 0 (ns41 (by norm_num))
noncomputable def T2 : (ECN 41).toAffine.Point := .some 41 0 (ns41 (by norm_num))
noncomputable def T3 : (ECN 41).toAffine.Point := .some (-41) 0 (ns41 (by norm_num))
noncomputable def P : (ECN 41).toAffine.Point := .some (-9) 120 (ns41 (by norm_num))
noncomputable def Q : (ECN 41).toAffine.Point := .some 841 24360 (ns41 (by norm_num))

/-- Shorthand for the pair of classes of two integers. -/
noncomputable def cl (ab : ℤ × ℤ) : Additive (SqClass ℚ) × Additive (SqClass ℚ) :=
  (Additive.ofMul (sqClass (ab.1 : ℚ)), Additive.ofMul (sqClass (ab.2 : ℚ)))

lemma cl_add {a b c d : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    cl (a, b) + cl (c, d) = cl (a * c, b * d) := by
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  simp only [cl, Prod.mk_add_mk, Int.cast_mul, sqClass_mul ha' hc', sqClass_mul hb' hd']
  rfl

lemma dT1 : desc41 T1 = cl (-1681, -41) := by
  show (Additive.ofMul (delta 0 ((41 : ℕ) : ℚ) (-((41 : ℕ) : ℚ)) 0),
    Additive.ofMul (delta ((41 : ℕ) : ℚ) 0 (-((41 : ℕ) : ℚ)) 0)) = _
  rw [delta_self, delta_of_ne (by norm_num)]
  simp only [cl]; norm_num

lemma dT2 : desc41 T2 = cl (41, 3362) := by
  show (Additive.ofMul (delta 0 ((41 : ℕ) : ℚ) (-((41 : ℕ) : ℚ)) 41),
    Additive.ofMul (delta ((41 : ℕ) : ℚ) 0 (-((41 : ℕ) : ℚ)) 41)) = _
  rw [delta_of_ne (by norm_num), show (41 : ℚ) = ((41 : ℕ) : ℚ) by norm_num, delta_self]
  simp only [cl]; norm_num

lemma dT3 : desc41 T3 = cl (-41, -82) := by
  rw [T3, desc41_some _ (by norm_num) (by norm_num)]; simp only [cl]; norm_num

lemma dP : desc41 P = cl (-9, -50) := by
  rw [P, desc41_some _ (by norm_num) (by norm_num)]; simp only [cl]; norm_num

lemma dQ : desc41 Q = cl (841, 800) := by
  rw [Q, desc41_some _ (by norm_num) (by norm_num)]; simp only [cl]; norm_num

lemma d0 : desc41 0 = cl (1, 1) := by
  rw [map_zero]; simp only [cl, Int.cast_one]
  rw [show sqClass (1 : ℚ) = 1 by simpa using sqClass_sq (1 : ℚ)]; rfl

/-- Nine points with pairwise distinct descent images. -/
noncomputable def pts : Fin 9 → (ECN 41).toAffine.Point :=
  ![0, T1, T2, T3, P, Q, P + T1, P + T2, P + T3]

def g : Fin 9 → ℤ × ℤ :=
  ![(1, 1), (-1681, -41), (41, 3362), (-41, -82), (-9, -50), (841, 800),
    (15129, 2050), (-369, -168100), (369, 4100)]

lemma desc41_pts (i : Fin 9) : desc41 (pts i) = cl (g i) := by
  fin_cases i
  · exact d0
  · exact dT1
  · exact dT2
  · exact dT3
  · exact dP
  · exact dQ
  · show desc41 (P + T1) = _
    rw [map_add, dP, dT1, cl_add (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; rfl
  · show desc41 (P + T2) = _
    rw [map_add, dP, dT2, cl_add (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; rfl
  · show desc41 (P + T3) = _
    rw [map_add, dP, dT3, cl_add (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; rfl

lemma g_ne_zero (i : Fin 9) : (g i).1 ≠ 0 ∧ (g i).2 ≠ 0 := by
  fin_cases i <;> decide

lemma g_sep : ∀ i j : Fin 9, i ≠ j →
    (sepTest [41] (g i).1 (g j).1 || sepTest [41] (g i).2 (g j).2) = true := by
  decide

lemma cl_injective : Function.Injective (fun i => cl (g i)) := by
  intro i j hij
  by_contra hne
  have hL : ∀ p ∈ [41], p.Prime ∧ p ≠ 2 := by
    intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp; subst hp
    exact ⟨prime41, by norm_num⟩
  have h := g_sep i j hne
  simp only [cl, Prod.mk.injEq] at hij
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact sqClass_ne_of_sepTest hL (g_ne_zero i).1 (g_ne_zero j).1 h
      (Additive.ofMul.injective hij.1)
  · exact sqClass_ne_of_sepTest hL (g_ne_zero i).2 (g_ne_zero j).2 h
      (Additive.ofMul.injective hij.2)

/-- **`rank E₄₁(ℚ) ≥ 2`.** -/
theorem two_le_rank : 2 ≤ Module.finrank ℤ (ECN 41).toAffine.Point := by
  have heq := two_pow_rank_add_two (ECN_isRoots 41) h12 h13 h23
  set R := (descentHom (ECN 41) 0 ((41 : ℕ) : ℚ) (-((41 : ℕ) : ℚ)) (ECN_isRoots 41) two_ne_zero
    h12 h13 h23).range
  have hfin : Finite R := Nat.finite_of_card_ne_zero (by rw [← heq]; positivity)
  let f : Fin 9 → R := fun i => ⟨desc41 (pts i), ⟨_, rfl⟩⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply cl_injective
    have := congrArg Subtype.val hij
    simpa [f, desc41_pts] using this
  have hlow : 9 ≤ Nat.card R := by simpa using Nat.card_le_card_of_injective f hf
  rw [← heq] at hlow
  by_contra hc
  replace hc := not_le.1 hc
  have : 2 ^ (Module.finrank ℤ (ECN 41).toAffine.Point + 2) ≤ 2 ^ 3 :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- **The Mordell–Weil rank of `y² = x³ - 41²x` is `2`.** -/
theorem rank_eq_two : Module.finrank ℤ (ECN 41).toAffine.Point = 2 :=
  le_antisymm rank_le_two two_le_rank

/-- `#Sel⁽²⁾(E₄₁) = 16`. -/
theorem card_selmer2_eq_16 :
    Nat.card (Selmer.selmer2 (ECN_isRoots 41) h12 h13 h23) = 16 := by
  have h := Selmer.two_pow_rank_add_two_le (ECN_isRoots 41) h12 h13 h23
  rw [rank_eq_two] at h
  exact le_antisymm card_selmer2_le_16 (by simpa using h)

/-- **`Ш(E₄₁/ℚ)[2] = 0`**: the descent image is the whole 2-Selmer group (index `1`). -/
theorem sha2_trivial :
    ((descentHom (ECN 41) 0 ((41 : ℕ) : ℚ) (-((41 : ℕ) : ℚ)) (ECN_isRoots 41) two_ne_zero
        h12 h13 h23).range.addSubgroupOf (Selmer.selmer2 (ECN_isRoots 41) h12 h13 h23)).index = 1 := by
  have h := Selmer.two_pow_rank_add_two_mul_index (ECN_isRoots 41) h12 h13 h23
  rw [rank_eq_two, card_selmer2_eq_16] at h
  omega

end BsdB.Rank41
