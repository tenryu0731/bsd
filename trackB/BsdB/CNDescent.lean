import BSDTrackA.RatDescent
import BsdB.ConicMod

/-!
# Track B: generic lemmas for the 2-descent on congruent-number curves `y² = x(x - n)(x + n)`

Statements only about rational numbers, reused by every concrete `n`.
-/

namespace BsdB

open BSDTrackA

lemma sign_contra_n {n x y : ℚ} (hn : 0 < n) (hy : y ^ 2 = x * (x - n) * (x + n))
    (h : (0 < x ∧ x - n < 0) ∨ (x < 0 ∧ 0 < x - n)) : False := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have : x * (x - n) * (x + n) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 h2) (by linarith)
    nlinarith [sq_nonneg y]
  · linarith

lemma padicValRat_natCast_eq_zero {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : ¬ p ∣ k) :
    padicValRat p (k : ℚ) = 0 := by
  rw [padicValRat.of_nat]
  simp [multiplicity_eq_zero_of_not_dvd hk]

/-- Square-free part: if `v_p(q)` is even for every prime `p ∤ N`, then `q = d t²` with `d`
square-free and `|d| ∣ N`. -/
lemma sqfree_part_N (N : ℕ) (hN : N ≠ 0) {q : ℚ} (hq : q ≠ 0)
    (hS : ∀ p : ℕ, (hp : p.Prime) → ¬ p ∣ N → have := Fact.mk hp; Even (padicValRat p q)) :
    ∃ d : ℤ, d.natAbs ∣ N ∧ ∃ t : ℚ, t ≠ 0 ∧ q = d * t ^ 2 := by
  obtain ⟨r, d, hrd, hd⟩ := IsFractionRing.exists_sq_mul_squarefree ℤ q
  simp only [algebraMap_int_eq, eq_intCast] at hrd
  have hr : r ≠ 0 := by rintro rfl; simp at hrd; exact hq hrd.symm
  have hd0 : (d : ℚ) ≠ 0 := by rintro h0; rw [h0, mul_zero] at hrd; exact hq hrd.symm
  refine ⟨d, ?_, r, hr, by rw [← hrd]; ring⟩
  have hsq : Squarefree d.natAbs := Int.squarefree_natAbs.2 hd
  have hsub : d.natAbs.primeFactors ⊆ N.primeFactors := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    by_contra hpS
    have hpN : ¬ p ∣ N := fun h ↦ hpS (Nat.mem_primeFactors.2 ⟨hpp, h, hN⟩)
    have := Fact.mk hpp
    have hev := hS p hpp hpN
    rw [← hrd, padicValRat.mul (pow_ne_zero 2 hr) hd0, padicValRat.pow,
      padicValRat.of_int, padicValInt] at hev
    have h1 : multiplicity p d.natAbs = 1 := by
      rw [← Nat.factorization_def _ hpp]
      exact Nat.factorization_eq_one_of_squarefree hsq hpp hpd
    rw [h1] at hev
    obtain ⟨k, hk⟩ := hev
    push_cast at hk
    omega
  rw [← Nat.prod_primeFactors_of_squarefree hsq]
  exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd N)

lemma even_val_x_n (n : ℕ) {x y : ℚ} (hy : y ^ 2 = x * (x - n) * (x + n)) (hx : x ≠ 0)
    (hn : n ≠ 0) :
    ∀ p : ℕ, (hp : p.Prime) → ¬ p ∣ 2 * n → have := Fact.mk hp; Even (padicValRat p x) := by
  intro p hp hpn
  have := Fact.mk hp
  have hpn' : ¬ p ∣ n := fun h ↦ hpn (h.mul_left 2)
  have vn := padicValRat_natCast_eq_zero (p := p) hpn'
  have h := even_padicValRat_sub (p := p) (e := 0) (e' := n) (e'' := -n) (x := x) (y := y)
    (by rw [hy]; ring) hx (by simp) (by rw [vn]) (by rw [padicValRat.neg, vn])
    (by rw [zero_sub, padicValRat.neg, vn])
    (by rw [zero_sub, neg_neg, vn])
    (by exact_mod_cast (Ne.symm hn)) (by
      intro h0; have : (n : ℚ) = 0 := by linarith
      exact hn (by exact_mod_cast this))
  simpa using h

lemma even_val_xn_n (n : ℕ) {x y : ℚ} (hy : y ^ 2 = x * (x - n) * (x + n)) (hx : x ≠ n)
    (hn : n ≠ 0) :
    ∀ p : ℕ, (hp : p.Prime) → ¬ p ∣ 2 * n → have := Fact.mk hp;
      Even (padicValRat p (x - n)) := by
  intro p hp hpn
  have := Fact.mk hp
  have hpn' : ¬ p ∣ n := fun h ↦ hpn (h.mul_left 2)
  have vn := padicValRat_natCast_eq_zero (p := p) hpn'
  have v2n := padicValRat_natCast_eq_zero (p := p) hpn
  exact even_padicValRat_sub (p := p) (e := n) (e' := 0) (e'' := -n) (x := x) (y := y)
    (by rw [hy]; ring) hx (by rw [vn]) (by simp) (by rw [padicValRat.neg, vn])
    (by rw [sub_zero, vn])
    (by rw [sub_neg_eq_add, ← v2n]; push_cast; ring_nf)
    (by exact_mod_cast hn) (by
      intro h0; have : (n : ℚ) = 0 := by linarith
      exact hn (by exact_mod_cast this))

end BsdB
