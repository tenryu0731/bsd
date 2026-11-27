import BSDTrackA.CM32Gauss
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Int.Interval

/-!
# The Hecke character sum `C n = ∑_{α primary, N α = n} α`

We prove
* `C_one`, `C_mul_of_coprime` (multiplicativity),
* `C_two_pow` (`C (2^(k+1)) = 0`),
* `C_prime_three` (`p ≡ 3 mod 4`: `C p = 0`, `C (p^(k+2)) = -p · C (p^k)`),
* `C_prime_one` (`p ≡ 1 mod 4`: `C (p^(k+2)) = C p · C (p^(k+1)) - p · C (p^k)`).
-/

open Zsqrtd

namespace BSDTrackA.CM32

/-- The embedding `ℤ × ℤ ↪ ℤ[i]`. -/
def toG : ℤ × ℤ ↪ GaussianInt := ⟨fun x ↦ ⟨x.1, x.2⟩, fun x y h ↦ by
  simp only [Zsqrtd.mk.injEq] at h; exact Prod.ext h.1 h.2⟩

/-- The box `[-n, n]²`. -/
def box (n : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n

/-- Primary Gaussian integers of norm `n`. -/
def Pset (n : ℕ) : Finset GaussianInt :=
  ((box n).filter (fun x ↦ x.1 ^ 2 + x.2 ^ 2 = (n : ℤ) ∧ Primary (toG x))).map toG

lemma abs_le_of_sq_add_sq {a b : ℤ} {n : ℕ} (h : a ^ 2 + b ^ 2 = n) : -(n : ℤ) ≤ a ∧ a ≤ n := by
  have h1 : a ≤ a ^ 2 := by nlinarith
  have h2 : -a ≤ a ^ 2 := by nlinarith
  constructor <;> nlinarith [sq_nonneg b]

lemma mem_Pset {n : ℕ} {α : GaussianInt} : α ∈ Pset n ↔ α.norm = n ∧ Primary α := by
  rw [GaussianInt.norm_eq]
  constructor
  · intro h
    simp only [Pset, Finset.mem_map, Finset.mem_filter] at h
    obtain ⟨x, ⟨_, h1, h2⟩, rfl⟩ := h
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    simp only [Pset, Finset.mem_map, Finset.mem_filter]
    refine ⟨(α.re, α.im), ⟨?_, h1, h2⟩, rfl⟩
    have := abs_le_of_sq_add_sq h1
    have := abs_le_of_sq_add_sq (show α.im ^ 2 + α.re ^ 2 = n by rw [← h1]; ring)
    simp only [box, Finset.mem_product, Finset.mem_Icc]
    tauto

/-- `C n = ∑_{α primary, N α = n} α`. -/
noncomputable def C (n : ℕ) : GaussianInt := ∑ α ∈ Pset n, α

lemma norm_mod_two_of_primary {α : GaussianInt} (h : Primary α) : α.norm % 2 = 1 := by
  rw [primary_iff_mod] at h
  rw [GaussianInt.norm_eq]
  have h1 : α.re % 2 = 1 := h.1
  have h2 : α.im % 2 = 0 := by omega
  rw [Int.add_emod, pow_two, pow_two, Int.mul_emod, h1, Int.mul_emod α.im, h2]; norm_num

lemma norm_dvd_norm {α β : GaussianInt} (h : α ∣ β) : α.norm ∣ β.norm := by
  obtain ⟨c, rfl⟩ := h
  rw [Zsqrtd.norm_mul]; exact dvd_mul_right _ _

lemma norm_eq_of_associated {α β : GaussianInt} (h : Associated α β) : α.norm = β.norm := by
  obtain ⟨u, rfl⟩ := h
  rw [Zsqrtd.norm_mul]
  have := (Zsqrtd.norm_eq_one_iff' (by norm_num : (-1 : ℤ) ≤ 0) (u : GaussianInt)).2 u.isUnit
  rw [this, mul_one]

/-- If `β` and `β γ` are primary then so is `γ`. -/
lemma primary_of_primary_mul {β γ : GaussianInt} (hb : Primary β) (hbg : Primary (β * γ)) :
    Primary γ := by
  have hodd : γ.norm % 2 = 1 := by
    have := norm_mod_two_of_primary hbg
    rw [Zsqrtd.norm_mul, Int.mul_emod] at this
    rcases Int.emod_two_eq_zero_or_one γ.norm with h | h
    · rw [h] at this; simp at this
    · exact h
  obtain ⟨u, hu, hug⟩ := exists_primary_associated hodd
  have : Primary (u * (β * γ)) := by
    rw [show u * (β * γ) = β * (u * γ) by ring]; exact primary_mul hb hug
  have := eq_one_of_primary_unit_mul hu hbg this
  rw [this, one_mul] at hug
  exact hug

lemma isCoprime_of_isCoprime_norm {β γ : GaussianInt} (h : IsCoprime β.norm γ.norm) :
    IsCoprime β γ := by
  obtain ⟨u, v, huv⟩ := h
  refine ⟨u * star β, v * star γ, ?_⟩
  have := congrArg (fun z : ℤ ↦ (z : GaussianInt)) huv
  simp only [Int.cast_add, Int.cast_mul, Int.cast_one, Zsqrtd.norm_eq_mul_conj] at this
  rw [← this]; ring

lemma ne_zero_of_primary {α : GaussianInt} (h : Primary α) : α ≠ 0 := by
  rintro rfl; revert h; decide

open Classical in
/-- Multiplying by a primary `π` identifies `P m` with the multiples of `π` in `P (N π · m)`. -/
lemma mul_C {π : GaussianInt} {d : ℕ} (hπ : Primary π) (hd : π.norm = d) (m : ℕ) :
    π * C m = ∑ α ∈ (Pset (d * m)).filter (π ∣ ·), α := by
  rw [C, Finset.mul_sum]
  refine Finset.sum_bij (fun β _ ↦ π * β) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro β hβ
    rw [mem_Pset] at hβ
    rw [Finset.mem_filter, mem_Pset, Zsqrtd.norm_mul, hβ.1, hd]
    exact ⟨⟨by push_cast; ring, primary_mul hπ hβ.2⟩, dvd_mul_right _ _⟩
  · intro β _ β' _ h
    exact mul_left_cancel₀ (ne_zero_of_primary hπ) h
  · intro α hα
    rw [Finset.mem_filter, mem_Pset] at hα
    obtain ⟨⟨hn, hp⟩, ⟨γ, rfl⟩⟩ := hα
    refine ⟨γ, ?_, rfl⟩
    rw [mem_Pset]
    refine ⟨?_, primary_of_primary_mul hπ hp⟩
    rw [Zsqrtd.norm_mul, hd] at hn
    have hd0 : (d : ℤ) ≠ 0 := by
      rw [← hd]; intro h0
      exact ne_zero_of_primary hπ ((GaussianInt.norm_eq_zero).1 h0)
    push_cast at hn
    exact mul_left_cancel₀ hd0 hn


lemma Pset_one : Pset 1 = {1} := by
  ext α
  rw [mem_Pset, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    have hu : IsUnit α := (Zsqrtd.norm_eq_one_iff).1 (by rw [h1]; rfl)
    exact eq_one_of_primary_unit_mul hu primary_one (by rwa [mul_one])
  · rintro rfl; exact ⟨by decide, primary_one⟩

theorem C_one : C 1 = 1 := by simp [C, Pset_one]

theorem C_two_pow (k : ℕ) : C (2 ^ (k + 1)) = 0 := by
  rw [C, Finset.sum_eq_zero]
  intro α hα
  rw [mem_Pset] at hα
  have := norm_mod_two_of_primary hα.2
  rw [hα.1] at this
  push_cast at this
  rw [pow_succ, Int.mul_emod] at this
  norm_num at this

lemma star_mem_Pset {n : ℕ} {α : GaussianInt} (h : α ∈ Pset n) : star α ∈ Pset n := by
  rw [mem_Pset] at *
  refine ⟨?_, primary_star h.2⟩
  rw [GaussianInt.norm_eq, Zsqrtd.re_star, Zsqrtd.im_star, neg_sq, ← GaussianInt.norm_eq, h.1]

theorem star_C (n : ℕ) : star (C n) = C n := by
  rw [C, star_sum]
  exact Finset.sum_nbij' star star (fun _ h ↦ star_mem_Pset h) (fun _ h ↦ star_mem_Pset h)
    (fun _ _ ↦ star_star _) (fun _ _ ↦ star_star _) (fun _ _ ↦ rfl)

theorem C_im (n : ℕ) : (C n).im = 0 := by
  have := congrArg Zsqrtd.im (star_C n)
  rw [Zsqrtd.im_star] at this
  omega

lemma natCast_zmod4_three {p : ℕ} (hp : p % 4 = 3) : ((p : ℤ) : ZMod 4) = 3 := by
  rw [Int.cast_natCast, ← ZMod.natCast_mod p 4, hp]; rfl

open Classical in
theorem C_prime_three {p : ℕ} [hpp : Fact p.Prime] (hp : p % 4 = 3) :
    C p = 0 ∧ ∀ k, C (p ^ (k + 2)) = -(p : GaussianInt) * C (p ^ k) := by
  constructor
  · rw [C, Finset.sum_eq_zero]
    intro α hα
    exfalso
    rw [mem_Pset, GaussianInt.norm_eq] at hα
    have h := congrArg (fun z : ℤ ↦ (z : ZMod 4)) hα.1
    simp only [Int.cast_add, Int.cast_pow] at h
    rw [natCast_zmod4_three hp] at h
    generalize (α.re : ZMod 4) = a at h
    generalize (α.im : ZMod 4) = b at h
    revert a b; decide
  · intro k
    have hprime := GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p hp
    have hπ := primary_neg_natCast_of_mod_four_eq_three hp
    have hd : (-(p : GaussianInt)).norm = ((p ^ 2 : ℕ) : ℤ) := by
      rw [Zsqrtd.norm_neg, GaussianInt.norm_eq]; simp
    rw [mul_C hπ hd, ← pow_add, show 2 + k = k + 2 by ring, C]
    congr 1
    symm; apply Finset.filter_true_of_mem
    intro α hα
    rw [mem_Pset] at hα
    rw [neg_dvd]
    have h1 : (p : GaussianInt) ∣ α * star α := by
      rw [← Zsqrtd.norm_eq_mul_conj, hα.1]
      push_cast
      exact dvd_pow_self _ (by omega)
    rcases hprime.dvd_or_dvd h1 with h | h
    · exact h
    · obtain ⟨c, hc⟩ := h
      exact ⟨star c, by rw [← star_star α, hc, star_mul', star_natCast]⟩


lemma star_dvd_of_dvd_star {β α : GaussianInt} (h : β ∣ star α) : star β ∣ α := by
  obtain ⟨c, hc⟩ := h
  exact ⟨star c, by rw [← star_star α, hc, star_mul']⟩

lemma irreducible_of_norm_prime {π : GaussianInt} {p : ℕ} (hp : p.Prime) (h : π.norm = p) :
    Irreducible π := by
  refine ⟨fun hu ↦ ?_, fun x y hxy ↦ ?_⟩
  · have := (Zsqrtd.norm_eq_one_iff).2 hu
    rw [h] at this; simp at this; exact hp.one_lt.ne' this
  · have hn : x.norm.natAbs * y.norm.natAbs = p := by
      rw [← Int.natAbs_mul, ← Zsqrtd.norm_mul, ← hxy, h]; rfl
    rcases hp.eq_one_or_self_of_dvd _ ⟨_, hn.symm⟩ with h1 | h1
    · exact Or.inl ((Zsqrtd.norm_eq_one_iff).1 h1)
    · right
      apply (Zsqrtd.norm_eq_one_iff).1
      rw [h1] at hn
      exact (Nat.mul_eq_left hp.ne_zero).1 hn


/-- Data at a prime `p ≡ 1 (mod 4)`: a primary `π` of norm `p`. -/
lemma exists_primary_norm_prime {p : ℕ} [hpp : Fact p.Prime] (hp : p % 4 = 1) :
    ∃ π : GaussianInt, Primary π ∧ π.norm = p := by
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  set α₀ : GaussianInt := ⟨a, b⟩
  have hn : α₀.norm = p := by rw [GaussianInt.norm_eq]; simp [α₀]; exact_mod_cast hab
  have hodd : α₀.norm % 2 = 1 := by rw [hn]; omega
  obtain ⟨u, hu, hπ⟩ := exists_primary_associated hodd
  refine ⟨u * α₀, hπ, ?_⟩
  rw [Zsqrtd.norm_mul, (Zsqrtd.norm_eq_one_iff' (by norm_num) u).2 hu, one_mul, hn]

section PrimeOne

variable {p : ℕ} [hpp : Fact p.Prime] {π : GaussianInt} (hπ : Primary π) (hn : π.norm = p)
include hπ hn

lemma prime_pi : Prime π := (irreducible_of_norm_prime hpp.out hn).prime

lemma p_eq : (p : GaussianInt) = π * star π := by
  rw [← Zsqrtd.norm_eq_mul_conj, hn]; rfl

lemma pi_ne_star : π ≠ star π := by
  intro h
  have him : π.im = 0 := by have := congrArg Zsqrtd.im h; rw [Zsqrtd.im_star] at this; omega
  have : (p : ℤ) = π.re ^ 2 := by rw [← hn, GaussianInt.norm_eq, him]; ring
  have h2 : π.re.natAbs ^ 2 = p := by
    have := congrArg Int.natAbs this
    rw [Int.natAbs_pow] at this
    simpa using this.symm
  have h3 := hpp.out.two_le
  rcases hpp.out.eq_one_or_self_of_dvd π.re.natAbs ⟨π.re.natAbs, by rw [← h2]; ring⟩ with h4 | h4
  · rw [h4] at h2; omega
  · rw [h4] at h2; nlinarith

lemma mem_Pset_prime {α : GaussianInt} : α ∈ Pset p ↔ α = π ∨ α = star π := by
  constructor
  · intro h
    rw [mem_Pset] at h
    have hdvd : π ∣ α * star α := by
      rw [← Zsqrtd.norm_eq_mul_conj, h.1, Int.cast_natCast, p_eq hπ hn]; exact dvd_mul_right _ _
    have key : ∀ β : GaussianInt, Primary β → β.norm = p → β ∣ α → α = β := by
      intro β hβ hβn hβα
      obtain ⟨c, rfl⟩ := hβα
      have hc : IsUnit c := by
        apply (Zsqrtd.norm_eq_one_iff).1
        have := h.1
        rw [Zsqrtd.norm_mul, hβn] at this
        have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hpp.out.ne_zero
        have : c.norm = 1 := by
          have := mul_left_cancel₀ hp0 (this.trans (mul_one _).symm); exact this
        rw [this]; rfl
      have := eq_one_of_primary_unit_mul hc hβ (by rw [mul_comm]; exact h.2)
      rw [this, mul_one]
    rcases (prime_pi hπ hn).dvd_or_dvd hdvd with h1 | h1
    · exact Or.inl (key π hπ hn h1)
    · refine Or.inr (key (star π) (primary_star hπ) ?_ (star_dvd_of_dvd_star h1))
      rw [GaussianInt.norm_eq, Zsqrtd.re_star, Zsqrtd.im_star, neg_sq, ← GaussianInt.norm_eq, hn]
  · rintro (rfl | rfl)
    · exact mem_Pset.2 ⟨hn, hπ⟩
    · refine mem_Pset.2 ⟨?_, primary_star hπ⟩
      rw [GaussianInt.norm_eq, Zsqrtd.re_star, Zsqrtd.im_star, neg_sq, ← GaussianInt.norm_eq, hn]

lemma C_prime_eq : C p = π + star π := by
  have : Pset p = {π, star π} := by
    ext α; rw [mem_Pset_prime hπ hn]; simp
  rw [C, this, Finset.sum_pair (pi_ne_star hπ hn)]

open Classical in
theorem C_prime_one_rec (hp : p % 4 = 1) (k : ℕ) :
    C (p ^ (k + 2)) = C p * C (p ^ (k + 1)) - p * C (p ^ k) := by
  have hstar_n : (star π).norm = p := by
    rw [GaussianInt.norm_eq, Zsqrtd.re_star, Zsqrtd.im_star, neg_sq, ← GaussianInt.norm_eq, hn]
  have hpn : (p : GaussianInt).norm = ((p ^ 2 : ℕ) : ℤ) := by rw [GaussianInt.norm_eq]; simp
  have e1 := mul_C hπ hn (p ^ (k + 1))
  have e2 := mul_C (primary_star hπ) hstar_n (p ^ (k + 1))
  have e3 := mul_C (primary_natCast_of_mod_four_eq_one hp) hpn (p ^ k)
  rw [← pow_succ', show k + 1 + 1 = k + 2 by ring] at e1 e2
  rw [← pow_add, show 2 + k = k + 2 by ring] at e3
  set S := Pset (p ^ (k + 2))
  have hcover : S.filter (π ∣ ·) ∪ S.filter (star π ∣ ·) = S := by
    rw [← Finset.filter_or]
    apply Finset.filter_true_of_mem
    intro α hα
    rw [mem_Pset] at hα
    have hdvd : π ∣ α * star α := by
      rw [← Zsqrtd.norm_eq_mul_conj, hα.1]; push_cast
      rw [p_eq hπ hn, mul_pow]
      exact (dvd_pow_self π (by omega)).mul_right _
    rcases (prime_pi hπ hn).dvd_or_dvd hdvd with h | h
    · exact Or.inl h
    · exact Or.inr (star_dvd_of_dvd_star h)
  have hcop : IsCoprime π (star π) := by
    rw [Irreducible.coprime_iff_not_dvd (irreducible_of_norm_prime hpp.out hn)]
    intro hd
    have hass : Associated π (star π) := by
      obtain ⟨c, hc⟩ := hd
      have hcu : IsUnit c := by
        apply (Zsqrtd.norm_eq_one_iff).1
        have := congrArg Zsqrtd.norm hc
        rw [Zsqrtd.norm_mul, hstar_n, hn] at this
        have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hpp.out.ne_zero
        have : c.norm = 1 := mul_left_cancel₀ hp0 (by rw [mul_one]; exact this.symm)
        rw [this]; rfl
      exact ⟨hcu.unit, by rw [hc]; rfl⟩
    exact pi_ne_star hπ hn (eq_of_associated_primary hass hπ (primary_star hπ))
  have hinter : S.filter (π ∣ ·) ∩ S.filter (star π ∣ ·) = S.filter ((p : GaussianInt) ∣ ·) := by
    rw [← Finset.filter_and]
    apply Finset.filter_congr
    intro α _
    constructor
    · rintro ⟨h1, h2⟩; rw [p_eq hπ hn]; exact hcop.mul_dvd h1 h2
    · intro h; rw [p_eq hπ hn] at h
      exact ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩
  have hsum := Finset.sum_union_inter (s₁ := S.filter (π ∣ ·)) (s₂ := S.filter (star π ∣ ·))
    (f := fun α ↦ α)
  rw [hcover, hinter, ← e1, ← e2, ← e3] at hsum
  rw [C_prime_eq hπ hn]
  change C (p ^ (k + 2)) = _
  rw [show C (p ^ (k + 2)) = ∑ α ∈ S, α from rfl]
  linear_combination hsum

end PrimeOne


lemma norm_natCast_G (m : ℕ) : (m : GaussianInt).norm = (m : ℤ) ^ 2 := by
  rw [GaussianInt.norm_eq]; simp

lemma natCast_norm_G (α : GaussianInt) : ((α.norm : ℤ) : GaussianInt) = α * star α :=
  Zsqrtd.norm_eq_mul_conj α

/-- **Multiplicativity** of `C` on coprime arguments. -/
theorem C_mul_of_coprime {m n : ℕ} (h : m.Coprime n) : C (m * n) = C m * C n := by
  unfold C
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  have hcopZ : IsCoprime (m : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.2 h
  refine Finset.sum_bij (fun x _ ↦ x.1 * x.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨β, γ⟩ hx
    rw [Finset.mem_product, mem_Pset, mem_Pset] at hx
    rw [mem_Pset, Zsqrtd.norm_mul, hx.1.1, hx.2.1]
    exact ⟨by push_cast; ring, primary_mul hx.1.2 hx.2.2⟩
  · rintro ⟨β, γ⟩ hx ⟨β', γ'⟩ hx' heq
    rw [Finset.mem_product, mem_Pset, mem_Pset] at hx hx'
    simp only at heq
    have c1 : IsCoprime β γ' :=
      isCoprime_of_isCoprime_norm (by rw [hx.1.1, hx'.2.1]; exact hcopZ)
    have c2 : IsCoprime β' γ :=
      isCoprime_of_isCoprime_norm (by rw [hx'.1.1, hx.2.1]; exact hcopZ)
    have d1 : β ∣ β' := c1.dvd_of_dvd_mul_right ⟨γ, by rw [← heq]⟩
    have d2 : β' ∣ β := c2.dvd_of_dvd_mul_right ⟨γ', by rw [heq]⟩
    have hb : β = β' := eq_of_associated_primary (associated_of_dvd_dvd d1 d2) hx.1.2 hx'.1.2
    subst hb
    have hg : γ = γ' := mul_left_cancel₀ (ne_zero_of_primary hx.1.2) heq
    rw [hg]
  · intro α hα
    rw [mem_Pset] at hα
    obtain ⟨hαn, hαp⟩ := hα
    have hodd := norm_mod_two_of_primary hαp
    rw [hαn] at hodd
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0] at hodd; simp at hodd
      · exact h0
    have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0] at hodd; simp at hodd
      · exact h0
    set β₀ := EuclideanDomain.gcd α (m : GaussianInt)
    set γ₀ := EuclideanDomain.gcd α (n : GaussianInt)
    have hcopG : IsCoprime (m : GaussianInt) (n : GaussianInt) := by
      have := hcopZ.map (Int.castRingHom GaussianInt)
      simpa using this
    have hβγ : IsCoprime β₀ γ₀ :=
      (hcopG.of_isCoprime_of_dvd_left (EuclideanDomain.gcd_dvd_right _ _)).of_isCoprime_of_dvd_right
        (EuclideanDomain.gcd_dvd_right _ _)
    have h1 : β₀ * γ₀ ∣ α :=
      hβγ.mul_dvd (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _)
    have hαmn : α ∣ ((m * n : ℕ) : GaussianInt) := by
      rw [show ((m * n : ℕ) : GaussianInt) = ((α.norm : ℤ) : GaussianInt) by rw [hαn]; rfl,
        natCast_norm_G]
      exact dvd_mul_right _ _
    have h2 : α ∣ β₀ * γ₀ := by
      simp only [β₀, γ₀, EuclideanDomain.gcd_eq_gcd_ab]
      have : (α * EuclideanDomain.gcdA α (m : GaussianInt) +
          (m : GaussianInt) * EuclideanDomain.gcdB α (m : GaussianInt)) *
          (α * EuclideanDomain.gcdA α (n : GaussianInt) +
          (n : GaussianInt) * EuclideanDomain.gcdB α (n : GaussianInt)) =
          α * (EuclideanDomain.gcdA α (m : GaussianInt) * (α * EuclideanDomain.gcdA α
            (n : GaussianInt) + (n : GaussianInt) * EuclideanDomain.gcdB α (n : GaussianInt)) +
            (m : GaussianInt) * EuclideanDomain.gcdB α (m : GaussianInt) *
            EuclideanDomain.gcdA α (n : GaussianInt)) +
          ((m * n : ℕ) : GaussianInt) * (EuclideanDomain.gcdB α (m : GaussianInt) *
            EuclideanDomain.gcdB α (n : GaussianInt)) := by push_cast; ring
      rw [this]
      exact (dvd_mul_right _ _).add (hαmn.mul_right _)
    have hass : Associated (β₀ * γ₀) α := associated_of_dvd_dvd h1 h2
    -- norms
    have hnorm : β₀.norm * γ₀.norm = (m : ℤ) * n := by
      rw [← Zsqrtd.norm_mul, norm_eq_of_associated hass, hαn]; push_cast; ring
    have hb0 : 0 ≤ β₀.norm := GaussianInt.norm_nonneg _
    have hg0 : 0 ≤ γ₀.norm := GaussianInt.norm_nonneg _
    have hbm : β₀.norm ∣ (m : ℤ) ^ 2 := by
      rw [← norm_natCast_G]; exact norm_dvd_norm (EuclideanDomain.gcd_dvd_right _ _)
    have hgn : γ₀.norm ∣ (n : ℤ) ^ 2 := by
      rw [← norm_natCast_G]; exact norm_dvd_norm (EuclideanDomain.gcd_dvd_right _ _)
    have hbm' : β₀.norm ∣ m := by
      have hc : IsCoprime β₀.norm (n : ℤ) := (hcopZ.pow_left (m := 2)).of_isCoprime_of_dvd_left hbm
      exact hc.dvd_of_dvd_mul_right ⟨γ₀.norm, by rw [← hnorm]⟩
    have hgn' : γ₀.norm ∣ n := by
      have hc : IsCoprime γ₀.norm (m : ℤ) :=
        (hcopZ.symm.pow_left (m := 2)).of_isCoprime_of_dvd_left hgn
      exact hc.dvd_of_dvd_mul_right ⟨β₀.norm, by rw [mul_comm (n : ℤ), ← hnorm, mul_comm]⟩
    have hble := Int.le_of_dvd (by exact_mod_cast hm0) hbm'
    have hgle := Int.le_of_dvd (by exact_mod_cast hn0) hgn'
    have hmZ : (0 : ℤ) < m := by exact_mod_cast hm0
    have hnZ : (0 : ℤ) < n := by exact_mod_cast hn0
    have hbeq : β₀.norm = m := by nlinarith
    have hgeq : γ₀.norm = n := by
      have : β₀.norm * γ₀.norm = β₀.norm * n := by rw [hnorm, hbeq]
      exact mul_left_cancel₀ (by rw [hbeq]; exact hmZ.ne') this
    -- primary associates
    have hbodd : β₀.norm % 2 = 1 := by
      rw [hbeq]; have : (m : ℤ) * n % 2 = 1 := by exact_mod_cast hodd
      rw [Int.mul_emod] at this
      rcases Int.emod_two_eq_zero_or_one (m : ℤ) with h' | h' <;> simp_all
    have hgodd : γ₀.norm % 2 = 1 := by
      rw [hgeq]; have : (m : ℤ) * n % 2 = 1 := by exact_mod_cast hodd
      rw [Int.mul_emod] at this
      rcases Int.emod_two_eq_zero_or_one (n : ℤ) with h' | h' <;> simp_all
    obtain ⟨u, hu, hub⟩ := exists_primary_associated hbodd
    obtain ⟨v, hv, hvg⟩ := exists_primary_associated hgodd
    refine ⟨(u * β₀, v * γ₀), ?_, ?_⟩
    · rw [Finset.mem_product, mem_Pset, mem_Pset, Zsqrtd.norm_mul, Zsqrtd.norm_mul,
        (Zsqrtd.norm_eq_one_iff' (by norm_num) u).2 hu,
        (Zsqrtd.norm_eq_one_iff' (by norm_num) v).2 hv, one_mul, one_mul, hbeq, hgeq]
      exact ⟨⟨rfl, hub⟩, ⟨rfl, hvg⟩⟩
    · simp only
      refine eq_of_associated_primary ?_ (primary_mul hub hvg) hαp
      refine Associated.trans ?_ hass
      have : u * β₀ * (v * γ₀) = (u * v) * (β₀ * γ₀) := by ring
      rw [this]
      exact (associated_isUnit_mul_left_iff (hu.mul hv)).2 (Associated.refl _)

end BSDTrackA.CM32
