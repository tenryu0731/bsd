import BsdB.LocalCoverQ
import Mathlib.Data.List.Prime

/-!
# A computable 2-Selmer bound for every curve with three integer roots

`W/ℚ` with `IsRoots W E₁ E₂ E₃`, `Eᵢ ∈ ℤ` distinct, `E₁ < E₂`, `E₁ < E₃`. Let `ps` be the primes
dividing `Δ = (E₁ - E₂)(E₁ - E₃)(E₂ - E₃)` and `cands ps` the signed products of subsets of `ps`.

`two_pow_rank_add_two_le_count`: for any family of Boolean tests `T p` that are **sound** for the
local conditions at the primes `p ∈ ps` (e.g. the cover tests of `LocalCoverQ`),
`2 ^ (rank W(ℚ) + 2) ≤ #{(a, b) ∈ cands² : a > 0, T p a b for all p ∈ ps}`.
This holds for every rank.
-/

open WeierstrassCurve WeierstrassCurve.Affine BSDTrackA

namespace BsdB.GenSelmer

/-- Signed products of sublists. -/
def cands (ps : List ℕ) : List ℤ :=
  (ps.sublists.map fun l => ((l.prod : ℕ) : ℤ)).flatMap fun d => [d, -d]

/-- The primes of `Δ`. -/
def primesOf (E₁ E₂ E₃ : ℤ) : List ℕ :=
  (((E₁ - E₂) * (E₁ - E₃) * (E₂ - E₃)).natAbs).primeFactorsList.dedup

lemma sqfree_rep (S : Finset ℕ) {q : ℚ} (hq : q ≠ 0)
    (hS : ∀ p : ℕ, (hp : p.Prime) → p ∉ S → have := Fact.mk hp; Even (padicValRat p q)) :
    ∃ d : ℤ, Squarefree d ∧ d.natAbs.primeFactors ⊆ S ∧ sqClass q = sqClass (d : ℚ) := by
  obtain ⟨r, d, hrd, hd⟩ := IsFractionRing.exists_sq_mul_squarefree ℤ q
  simp only [algebraMap_int_eq, eq_intCast] at hrd
  have hr : r ≠ 0 := by rintro rfl; simp at hrd; exact hq hrd.symm
  have hd0 : (d : ℚ) ≠ 0 := by rintro h0; rw [h0, mul_zero] at hrd; exact hq hrd.symm
  refine ⟨d, hd, ?_, ?_⟩
  · have hsq : Squarefree d.natAbs := Int.squarefree_natAbs.2 hd
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    by_contra hpS
    have := Fact.mk hpp
    have hev := hS p hpp hpS
    rw [← hrd, padicValRat.mul (pow_ne_zero 2 hr) hd0, padicValRat.pow,
      padicValRat.of_int, padicValInt] at hev
    have h1 : multiplicity p d.natAbs = 1 := by
      rw [← Nat.factorization_def _ hpp]
      exact Nat.factorization_eq_one_of_squarefree hsq hpp hpd
    rw [h1] at hev
    obtain ⟨k, hk⟩ := hev
    push_cast at hk
    omega
  · rw [← hrd, mul_comm, sqClass_mul_sq hd0 hr]

lemma mem_cands {ps : List ℕ} (hps : ps.Nodup) {d : ℤ} (hd : Squarefree d)
    (hsub : ∀ p ∈ d.natAbs.primeFactors, p ∈ ps) : d ∈ cands ps := by
  have hsq : Squarefree d.natAbs := Int.squarefree_natAbs.2 hd
  set T := d.natAbs.primeFactors
  set l := ps.filter (· ∈ T) with hl
  have hlsub : l ∈ ps.sublists := List.mem_sublists.2 List.filter_sublist
  have hlnd : l.Nodup := hps.filter _
  have hlT : l.toFinset = T := by
    ext p; simp only [List.mem_toFinset, hl, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hsub p h, h⟩⟩
  have hprod : l.prod = d.natAbs := by
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    show l.prod = ∏ p ∈ T, p
    rw [← hlT, List.prod_toFinset _ hlnd, List.map_id']
  unfold cands
  rw [List.mem_flatMap]
  refine ⟨((l.prod : ℕ) : ℤ), List.mem_map.2 ⟨l, hlsub, rfl⟩, ?_⟩
  rw [hprod]
  rcases Int.natAbs_eq d with h | h
  · rw [← h]; simp
  · rw [h]; simp

variable {W : WeierstrassCurve ℚ} {E₁ E₂ E₃ : ℤ}

lemma badNat_int (E E' E'' : ℤ) :
    badNat (E : ℚ) (E' : ℚ) (E'' : ℚ) = (E - E').natAbs * (E - E'').natAbs := by
  unfold badNat
  have h1 : ((E : ℚ) - E') = ((E - E' : ℤ) : ℚ) := by push_cast; ring
  have h2 : ((E : ℚ) - E'') = ((E - E'' : ℤ) : ℚ) := by push_cast; ring
  rw [h1, h2]
  simp only [Rat.num_intCast, Rat.den_intCast, mul_one, one_mul]

lemma dvd_disc {p : ℕ} (hp : p ∣ (E₁ - E₂).natAbs * (E₁ - E₃).natAbs ∨
    p ∣ (E₂ - E₁).natAbs * (E₂ - E₃).natAbs) :
    p ∣ ((E₁ - E₂) * (E₁ - E₃) * (E₂ - E₃)).natAbs := by
  rw [Int.natAbs_mul, Int.natAbs_mul]
  rcases hp with hp | hp
  · exact hp.mul_right _
  · rw [show (E₂ - E₁).natAbs = (E₁ - E₂).natAbs by rw [← Int.natAbs_neg]; ring_nf] at hp
    rw [mul_assoc, mul_comm (E₁ - E₃).natAbs, ← mul_assoc]
    exact hp.mul_right _

/-- A list of primes containing every prime factor of `Δ`. -/
structure GoodList (E₁ E₂ E₃ : ℤ) (ps : List ℕ) : Prop where
  nodup : ps.Nodup
  prime : ∀ p ∈ ps, p.Prime
  cover : ∀ p : ℕ, p.Prime → p ∣ ((E₁ - E₂) * (E₁ - E₃) * (E₂ - E₃)).natAbs → p ∈ ps

lemma goodList_primesOf (E₁ E₂ E₃ : ℤ) (hΔ : ((E₁ - E₂) * (E₁ - E₃) * (E₂ - E₃)).natAbs ≠ 0) :
    GoodList E₁ E₂ E₃ (primesOf E₁ E₂ E₃) where
  nodup := List.nodup_dedup _
  prime := fun p hp => Nat.prime_of_mem_primeFactorsList (List.mem_dedup.1 hp)
  cover := fun p hp hpd => List.mem_dedup.2 ((Nat.mem_primeFactorsList hΔ).2 ⟨hp, hpd⟩)

/-- A checkable criterion: every prime factor of `Δ` divides `∏ ps`. -/
lemma GoodList.of_dvd {E₁ E₂ E₃ : ℤ} {ps : List ℕ} (hnd : ps.Nodup) (hpr : ∀ p ∈ ps, p.Prime)
    (k : ℕ) (hdvd : ((E₁ - E₂) * (E₁ - E₃) * (E₂ - E₃)).natAbs ∣ ps.prod ^ k) :
    GoodList E₁ E₂ E₃ ps where
  nodup := hnd
  prime := hpr
  cover := fun p hp hpd => by
    have h1 := (hpd.trans hdvd)
    have h2 := hp.dvd_of_dvd_pow h1
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_prod_iff hp.prime).1 h2
    rwa [(Nat.prime_dvd_prime_iff_eq hp (hpr q hq)).1 hpq]

/-- Every Selmer class is represented by a pair of candidates. -/
theorem selmer2_reps (h : IsRoots W (E₁ : ℚ) (E₂ : ℚ) (E₃ : ℚ))
    (h₁₂ : (E₁ : ℚ) ≠ E₂) (h₁₃ : (E₁ : ℚ) ≠ E₃) (h₂₃ : (E₂ : ℚ) ≠ E₃) {ps : List ℕ}
    (hG : GoodList E₁ E₂ E₃ ps)
    {d : Additive (SqClass ℚ) × Additive (SqClass ℚ)} (hd : d ∈ Selmer.selmer2 h h₁₂ h₁₃ h₂₃) :
    ∃ a ∈ cands ps, ∃ b ∈ cands ps,
      d = (Additive.ofMul (sqClass (a : ℚ)), Additive.ofMul (sqClass (b : ℚ))) := by
  have hloc := ((Selmer.mem_selmer2 h h₁₂ h₁₃ h₂₃).1 hd).1
  have hΔ : ((E₁ - E₂) * (E₁ - E₃) * (E₂ - E₃)).natAbs ≠ 0 := by
    have n12 : E₁ - E₂ ≠ 0 := fun h0 => h₁₂ (by exact_mod_cast sub_eq_zero.1 h0)
    have n13 : E₁ - E₃ ≠ 0 := fun h0 => h₁₃ (by exact_mod_cast sub_eq_zero.1 h0)
    have n23 : E₂ - E₃ ≠ 0 := fun h0 => h₂₃ (by exact_mod_cast sub_eq_zero.1 h0)
    simp [n12, n13, n23]
  have hps : ps.Nodup := hG.nodup
  have memps : ∀ p ∈ ((E₁ - E₂) * (E₁ - E₃) * (E₂ - E₃)).natAbs.primeFactors, p ∈ ps := by
    intro p hp
    exact hG.cover p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨a, b⟩ := d
  -- first coordinate
  obtain ⟨q₁, rfl⟩ : ∃ q : SqClass ℚ, Additive.ofMul q = a := ⟨Additive.toMul a, rfl⟩
  obtain ⟨q₂, rfl⟩ : ∃ q : SqClass ℚ, Additive.ofMul q = b := ⟨Additive.toMul b, rfl⟩
  obtain ⟨u₁, rfl⟩ := SqClass.mk_surjective q₁
  obtain ⟨u₂, rfl⟩ := SqClass.mk_surjective q₂
  have hsq : ∀ u : ℚˣ, sqClass (u : ℚ) = SqClass.mk u := fun u => by
    rw [sqClass_of_ne u.ne_zero]; congr 1; ext; simp
  have S1 := sqfree_rep ((E₁ - E₂) * (E₁ - E₃) * (E₂ - E₃)).natAbs.primeFactors u₁.ne_zero
    (fun p hp hpS => by
      have := Fact.mk hp
      obtain ⟨P, hP⟩ := hloc p hp
      have h1 : deltaPt (W.map (Rat.castHom ℚ_[p])) ((Rat.castHom ℚ_[p]) E₁)
          ((Rat.castHom ℚ_[p]) E₂) ((Rat.castHom ℚ_[p]) E₃) P =
          Selmer.sqMap (Rat.castHom ℚ_[p]) (sqClass (u₁ : ℚ)) := by
        rw [hsq]; exact congrArg (fun z => Additive.toMul z.1) hP
      refine Selmer.even_of_deltaPt_eq h h₁₂ h₁₃ ?_ u₁.ne_zero P h1
      rw [badNat_int]
      intro hpd
      exact hpS (Nat.mem_primeFactors.2 ⟨hp, dvd_disc (Or.inl hpd), hΔ⟩))
  have S2 := sqfree_rep ((E₁ - E₂) * (E₁ - E₃) * (E₂ - E₃)).natAbs.primeFactors u₂.ne_zero
    (fun p hp hpS => by
      have := Fact.mk hp
      obtain ⟨P, hP⟩ := hloc p hp
      have h1 : deltaPt (W.map (Rat.castHom ℚ_[p])) ((Rat.castHom ℚ_[p]) E₂)
          ((Rat.castHom ℚ_[p]) E₁) ((Rat.castHom ℚ_[p]) E₃) P =
          Selmer.sqMap (Rat.castHom ℚ_[p]) (sqClass (u₂ : ℚ)) := by
        rw [hsq]; exact congrArg (fun z => Additive.toMul z.2) hP
      refine Selmer.even_of_deltaPt_eq h.swap₁₂ (Ne.symm h₁₂) h₂₃ ?_ u₂.ne_zero P h1
      rw [badNat_int]
      intro hpd
      exact hpS (Nat.mem_primeFactors.2 ⟨hp, dvd_disc (Or.inr hpd), hΔ⟩))
  obtain ⟨d₁, sq₁, sub₁, e₁⟩ := S1
  obtain ⟨d₂, sq₂, sub₂, e₂⟩ := S2
  refine ⟨d₁, mem_cands hps sq₁ (fun p hp => memps p (sub₁ hp)), d₂,
    mem_cands hps sq₂ (fun p hp => memps p (sub₂ hp)), ?_⟩
  rw [← hsq, ← hsq, e₁, e₂]

lemma cands_ne_zero {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime) {a : ℤ} (ha : a ∈ cands ps) :
    a ≠ 0 := by
  unfold cands at ha
  rw [List.mem_flatMap] at ha
  obtain ⟨d, hd, hda⟩ := ha
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hd
  have hl0 : l.prod ≠ 0 := by
    rw [Ne, List.prod_eq_zero_iff]
    intro h0
    exact (hps 0 ((List.mem_sublists.1 hl).subset h0)).ne_zero rfl
  have : ((l.prod : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hl0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hda
  rcases hda with rfl | rfl
  · exact this
  · exact neg_ne_zero.2 this


lemma pos_of_real {a : ℤ} (ha : a ≠ 0)
    (h : Selmer.sqMap (Rat.castHom ℝ) (sqClass (a : ℚ)) = 1) : 0 < a := by
  rw [Selmer.sqMap_sqClass] at h
  by_contra hneg
  have hlt : ((Rat.castHom ℝ) (a : ℚ)) < 0 := by
    simp only [Rat.coe_castHom, Rat.cast_intCast]
    exact_mod_cast lt_of_le_of_ne (not_lt.1 hneg) ha
  rw [Selmer.sqClass_real_of_neg hlt, sqClass_eq_one_iff (by norm_num)] at h
  obtain ⟨r, hr⟩ := h
  nlinarith [sq_nonneg r]

/-- The pairs passing all tests. -/
def passing (ps : List ℕ) (T : ℕ → ℤ → ℤ → Bool) : List (ℤ × ℤ) :=
  ((cands ps).product (cands ps)).filter fun ab =>
    decide (0 < ab.1) && ps.all fun p => T p ab.1 ab.2

/-- **Computable bound on `#Sel⁽²⁾`** for every curve with three integer roots. -/
theorem card_selmer2_le_count (h : IsRoots W (E₁ : ℚ) (E₂ : ℚ) (E₃ : ℚ))
    (h₁₂ : (E₁ : ℚ) ≠ E₂) (h₁₃ : (E₁ : ℚ) ≠ E₃) (h₂₃ : (E₂ : ℚ) ≠ E₃)
    (hlt₂ : E₁ < E₂) (hlt₃ : E₁ < E₃) {ps : List ℕ} (hG : GoodList E₁ E₂ E₃ ps)
    (T : ℕ → ℤ → ℤ → Bool)
    (hT : ∀ p ∈ ps, ∀ (hp : p.Prime) (a b : ℤ), a ≠ 0 → b ≠ 0 →
      (haveI := Fact.mk hp; (Additive.ofMul (sqClass (a : ℚ)), Additive.ofMul (sqClass (b : ℚ))) ∈
        Selmer.localCond h h₁₂ h₁₃ h₂₃ (Rat.castHom ℚ_[p])) → T p a b = true) :
    Nat.card (Selmer.selmer2 h h₁₂ h₁₃ h₂₃) ≤ (passing ps T).length := by
  classical
  set f : ℤ × ℤ → Additive (SqClass ℚ) × Additive (SqClass ℚ) :=
    fun ab => (Additive.ofMul (sqClass (ab.1 : ℚ)), Additive.ofMul (sqClass (ab.2 : ℚ)))
  have hsub : (Selmer.selmer2 h h₁₂ h₁₃ h₂₃ : Set (Additive (SqClass ℚ) × Additive (SqClass ℚ))) ⊆
      (((passing ps T).map f).toFinset : Set _) := by
    intro d hd
    obtain ⟨a, ha, b, hb, rfl⟩ := selmer2_reps h h₁₂ h₁₃ h₂₃ hG hd
    have ha0 := cands_ne_zero hG.prime ha
    have hb0 := cands_ne_zero hG.prime hb
    obtain ⟨hloc, hR⟩ := (Selmer.mem_selmer2 h h₁₂ h₁₃ h₂₃).1 hd
    have hpos : 0 < a := pos_of_real ha0
      ((Selmer.mem_localCond_real_iff h h₁₂ h₁₃ h₂₃ (by exact_mod_cast hlt₂)
        (by exact_mod_cast hlt₃) _).1 hR)
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]
    refine ⟨(a, b), ?_, rfl⟩
    unfold passing
    rw [List.mem_filter]
    refine ⟨List.mem_product.2 ⟨ha, hb⟩, ?_⟩
    rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨hpos, fun p hp => hT p hp (hG.prime p hp) a b ha0 hb0 (hloc p (hG.prime p hp))⟩
  calc Nat.card (Selmer.selmer2 h h₁₂ h₁₃ h₂₃) ≤ Nat.card (((passing ps T).map f).toFinset : Set _) :=
        Nat.card_mono (Finset.finite_toSet _) hsub
    _ = ((passing ps T).map f).toFinset.card := Nat.card_eq_card_toFinset _ |>.trans (by simp)
    _ ≤ ((passing ps T).map f).length := List.toFinset_card_le _
    _ = (passing ps T).length := List.length_map _

/-- **Computable rank bound for every curve with three integer roots, for every rank.** -/
theorem two_pow_rank_add_two_le_count (h : IsRoots W (E₁ : ℚ) (E₂ : ℚ) (E₃ : ℚ))
    (h₁₂ : (E₁ : ℚ) ≠ E₂) (h₁₃ : (E₁ : ℚ) ≠ E₃) (h₂₃ : (E₂ : ℚ) ≠ E₃)
    (hlt₂ : E₁ < E₂) (hlt₃ : E₁ < E₃) {ps : List ℕ} (hG : GoodList E₁ E₂ E₃ ps)
    (T : ℕ → ℤ → ℤ → Bool)
    (hT : ∀ p ∈ ps, ∀ (hp : p.Prime) (a b : ℤ), a ≠ 0 → b ≠ 0 →
      (haveI := Fact.mk hp; (Additive.ofMul (sqClass (a : ℚ)), Additive.ofMul (sqClass (b : ℚ))) ∈
        Selmer.localCond h h₁₂ h₁₃ h₂₃ (Rat.castHom ℚ_[p])) → T p a b = true) :
    2 ^ (Module.finrank ℤ W.toAffine.Point + 2) ≤ (passing ps T).length :=
  (Selmer.two_pow_rank_add_two_le h h₁₂ h₁₃ h₂₃).trans
    (card_selmer2_le_count h h₁₂ h₁₃ h₂₃ hlt₂ hlt₃ hG T hT)

end BsdB.GenSelmer
