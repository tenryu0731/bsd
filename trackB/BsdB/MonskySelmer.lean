import BsdB.LocalKappa
import BsdB.MonskyMatrix
import BsdB.RankBound
import BsdB.SqfreeInj

/-!
# `Sel⁽²⁾(E_n)` is the kernel of a symmetric Monsky-type matrix (`n` odd squarefree)

Index the odd primes `p ∣ n` by `P = n.primeFactors`. A vector `X = (u, v, t, w) ∈ 𝔽₂^(2|P|+2)`
gives `a = ± ∏ p^{v_p}`, `b = ± 2^t ∏ p^{u_p}` with common sign `(-1)^{w + Σ e_p u_p}`.
`X ↦ ([a], [b])` is a bijection from `ker S(n)` onto `Sel⁽²⁾(E_n)`, where `S(n)` is the matrix
`MonskyMatrix.S` built from `e_p = [p ≡ 3 (4)]`, `f_p = [p ≡ ±3 (8)]`, the Legendre symbols
`(q/p)`, `ν = Σ e_p` and `φ = Σ f_p`. Symmetry uses quadratic reciprocity.
-/

open BSDTrackA

namespace BsdB.MonskySelmer

open SelTest LocalKappa MonskyMatrix Matrix

variable {n : ℕ}

instance factP (p : n.primeFactors) : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩

lemma odd_of_mem (hodd : Odd n) (p : n.primeFactors) : (p : ℕ) ≠ 2 := by
  intro h
  have := Nat.dvd_of_mem_primeFactors p.2
  rw [h] at this
  obtain ⟨k, hk⟩ := hodd; omega

lemma not_two_dvd (hodd : Odd n) (p : n.primeFactors) : ¬ 2 ∣ (p : ℕ) := by
  intro h
  exact odd_of_mem hodd p ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (Fact.out)).1 h).symm

/-! ### The data -/

def eP (p : n.primeFactors) : ZMod 2 := if (p : ℕ) % 4 = 3 then 1 else 0
def fP (p : n.primeFactors) : ZMod 2 := if (p : ℕ) % 8 = 1 ∨ (p : ℕ) % 8 = 7 then 0 else 1
def lgP (p q : n.primeFactors) : ZMod 2 := lg p ((q : ℕ) : ℤ)
def AP (p q : n.primeFactors) : ZMod 2 :=
  if q = p then ∑ r, (if r = p then 0 else lgP p r) else lgP p q
def νn (n : ℕ) : ZMod 2 := ∑ p : n.primeFactors, eP p
def φn (n : ℕ) : ZMod 2 := ∑ p : n.primeFactors, fP p

/-- The matrix `S(n)`. -/
noncomputable def SM (n : ℕ) : Matrix (Idx n.primeFactors) (Idx n.primeFactors) (ZMod 2) :=
  S eP fP AP (νn n) (φn n)

abbrev uX (X : Idx n.primeFactors → ZMod 2) (q : n.primeFactors) : ZMod 2 := X (.inl (.inl q))
abbrev vX (X : Idx n.primeFactors → ZMod 2) (q : n.primeFactors) : ZMod 2 := X (.inl (.inr q))
abbrev tX (X : Idx n.primeFactors → ZMod 2) : ZMod 2 := X (.inr 0)
abbrev wX (X : Idx n.primeFactors → ZMod 2) : ZMod 2 := X (.inr 1)

/-- The sign exponent. -/
def xs (X : Idx n.primeFactors → ZMod 2) : ZMod 2 := wX X + ∑ q, eP q * uX X q

def aX (X : Idx n.primeFactors → ZMod 2) : ℤ :=
  (-1) ^ (xs X).val * ∏ q : n.primeFactors, ((q : ℕ) : ℤ) ^ (vX X q).val

def bX (X : Idx n.primeFactors → ZMod 2) : ℤ :=
  (-1) ^ (xs X).val * (2 ^ (tX X).val * ∏ q : n.primeFactors, ((q : ℕ) : ℤ) ^ (uX X q).val)

/-! ### Generic helpers -/

lemma val_smul {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (z : ZMod 2) (x : M) :
    z.val • x = z • x := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_zmod_val]

lemma sum_ite_split {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι) (F G : ι → ZMod 2) :
    ∑ q, (if q = p then F q else G q) = F p + ∑ q, (if q = p then 0 else G q) := by
  have h : ∀ q, (if q = p then F q else G q) =
      (if q = p then F q else 0) + (if q = p then 0 else G q) := by
    intro q; split_ifs <;> simp
  simp only [h, Finset.sum_add_distrib]
  congr 1
  simp

lemma prod_pow_ne_zero (g : n.primeFactors → ℕ) :
    ∏ q : n.primeFactors, ((q : ℕ) : ℤ) ^ g q ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun q _ => pow_ne_zero _ (by exact_mod_cast (Fact.out : (q : ℕ).Prime).ne_zero)

lemma neg_one_pow_ne_zero (k : ℕ) : ((-1 : ℤ)) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)

lemma two_pow_ne_zero' (k : ℕ) : ((2 : ℤ)) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)

lemma aX_ne_zero (X : Idx n.primeFactors → ZMod 2) : aX X ≠ 0 :=
  mul_ne_zero (neg_one_pow_ne_zero _) (prod_pow_ne_zero _)

lemma bX_ne_zero (X : Idx n.primeFactors → ZMod 2) : bX X ≠ 0 :=
  mul_ne_zero (neg_one_pow_ne_zero _) (mul_ne_zero (two_pow_ne_zero' _) (prod_pow_ne_zero _))

/-! ### `kap` at an odd prime `p ∣ n` -/

section AtP

variable (hodd : Odd n) (p : n.primeFactors)
include hodd

lemma kp_neg_one : kap p (-1) = (0, eP p) := by
  have h1 : ¬ ((p : ℕ) : ℤ) ∣ -1 := by
    rw [Int.dvd_neg, Int.natCast_dvd_ofNat]; exact (Fact.out : (p : ℕ).Prime).not_dvd_one
  rw [kap_unit h1, lg_neg_one (odd_of_mem hodd p)]; rfl

lemma kp_two : kap p 2 = (0, fP p) := by
  have h1 : ¬ ((p : ℕ) : ℤ) ∣ 2 := by
    rw [Int.natCast_dvd_ofNat]
    intro h
    exact odd_of_mem hodd p ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h)
  rw [kap_unit h1, lg_two (odd_of_mem hodd p)]; rfl

omit hodd in
lemma kp_q (q : n.primeFactors) :
    kap p ((q : ℕ) : ℤ) = if q = p then (1, 0) else (0, lgP p q) := by
  split_ifs with h
  · subst h; exact kap_self
  · have h1 : ¬ ((p : ℕ) : ℤ) ∣ ((q : ℕ) : ℤ) := by
      rw [Int.natCast_dvd_natCast]
      intro hd
      exact h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).1 hd).symm)
    rw [kap_unit h1]; rfl

omit hodd in
lemma kp_prod (g : n.primeFactors → ZMod 2) :
    kap p (∏ q : n.primeFactors, ((q : ℕ) : ℤ) ^ (g q).val) =
      (g p, ∑ q, (if q = p then 0 else g q * lgP p q)) := by
  rw [kap_prod _ _ fun q _ => pow_ne_zero _ (by exact_mod_cast (Fact.out : (q : ℕ).Prime).ne_zero)]
  have : ∀ q : n.primeFactors, kap p (((q : ℕ) : ℤ) ^ (g q).val) =
      (if q = p then g q else 0, if q = p then 0 else g q * lgP p q) := by
    intro q
    rw [kap_pow (by exact_mod_cast (Fact.out : (q : ℕ).Prime).ne_zero), val_smul, kp_q]
    split_ifs <;> simp
  simp only [this]
  ext
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum]

lemma kp_aX (X : Idx n.primeFactors → ZMod 2) :
    kap p (aX X) = (vX X p, xs X * eP p + ∑ q, (if q = p then 0 else vX X q * lgP p q)) := by
  unfold aX
  rw [kap_mul (neg_one_pow_ne_zero _) (prod_pow_ne_zero _), kap_pow (by norm_num), val_smul,
    kp_neg_one hodd, kp_prod]
  ext <;> simp

lemma kp_bX (X : Idx n.primeFactors → ZMod 2) :
    kap p (bX X) = (uX X p, xs X * eP p + tX X * fP p +
      ∑ q, (if q = p then 0 else uX X q * lgP p q)) := by
  unfold bX
  rw [kap_mul (neg_one_pow_ne_zero _) (mul_ne_zero (two_pow_ne_zero' _) (prod_pow_ne_zero _)),
    kap_mul (two_pow_ne_zero' _) (prod_pow_ne_zero _), kap_pow (by norm_num), kap_pow (by norm_num),
    val_smul, val_smul, kp_neg_one hodd, kp_two hodd, kp_prod]
  ext <;> simp [add_assoc]

omit hodd in
lemma n_eq_prod (hn : Squarefree n) : (n : ℤ) = ∏ q : n.primeFactors, ((q : ℕ) : ℤ) := by
  rw [Finset.prod_coe_sort n.primeFactors (fun q => ((q : ℕ) : ℤ))]
  have := Nat.prod_primeFactors_of_squarefree hn
  conv_lhs => rw [← this]
  push_cast; rfl

lemma kp_n (hn : Squarefree n) : kap p (n : ℤ) = (1, AP p p) := by
  rw [n_eq_prod hn]
  have := kp_prod p (fun _ => 1)
  simp only [ZMod.val_one, pow_one, one_mul] at this
  rw [this, AP]; simp

omit hodd in
lemma kp_neg {m : ℤ} (hm : m ≠ 0) : kap p (-m) = kap p (-1) + kap p m := by
  rw [show -m = -1 * m by ring, kap_mul (by norm_num) hm]

omit hodd in
lemma two_smul_zero (x : ZMod 2 × ZMod 2) : 2 • x = 0 := by revert x; decide

omit hodd in
lemma kp_sq {m : ℤ} (hm : m ≠ 0) : kap p (m ^ 2) = 0 := by
  rw [kap_pow hm, two_smul_zero]

lemma n_ne_zero' : (n : ℤ) ≠ 0 := by
  obtain ⟨k, hk⟩ := hodd; omega

omit hodd in
lemma tors_cond (x α y β e r f : ZMod 2) :
    (((x, α) = ((0 : ZMod 2), (0 : ZMod 2)) ∧ (y, β) = ((0 : ZMod 2), (0 : ZMod 2))) ∨
      ((x, α) = (0, e) ∧ (y, β) = (1, e + r)) ∨ ((x, α) = (1, r) ∧ (y, β) = (0, f)) ∨
      ((x, α) = (1, e + r) ∧ (y, β) = (1, e + f + r))) ↔
    (α = y * e + x * r ∧ β = y * (e + r) + x * f) := by
  revert x α y β e r f; decide

/-- The local condition at an odd `p ∣ n`. -/
theorem torsTest_iff (hn : Squarefree n) (X : Idx n.primeFactors → ZMod 2) :
    torsTest p n (aX X) (bX X) = true ↔
      (xs X * eP p + ∑ q, (if q = p then 0 else vX X q * lgP p q) =
          uX X p * eP p + vX X p * AP p p ∧
        xs X * eP p + tX X * fP p + ∑ q, (if q = p then 0 else uX X q * lgP p q) =
          uX X p * (eP p + AP p p) + vX X p * fP p) := by
  have hp2 := odd_of_mem hodd p
  have hn0 := n_ne_zero' hodd
  have hn2 : (n : ℤ) ^ 2 ≠ 0 := pow_ne_zero _ hn0
  have h1 : (-(n : ℤ) ^ 2) ≠ 0 := neg_ne_zero.2 hn2
  have h2 : (-(n : ℤ)) ≠ 0 := neg_ne_zero.2 hn0
  have h3 : (2 * (n : ℤ) ^ 2) ≠ 0 := mul_ne_zero (by norm_num) hn2
  have h4 : (-2 * (n : ℤ)) ≠ 0 := mul_ne_zero (by norm_num) hn0
  unfold torsTest tlist
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
    sqTestP_mul_iff hp2 (aX_ne_zero X) one_ne_zero, sqTestP_mul_iff hp2 (bX_ne_zero X) one_ne_zero,
    sqTestP_mul_iff hp2 (aX_ne_zero X) h1, sqTestP_mul_iff hp2 (bX_ne_zero X) h2,
    sqTestP_mul_iff hp2 (aX_ne_zero X) hn0, sqTestP_mul_iff hp2 (bX_ne_zero X) h3,
    sqTestP_mul_iff hp2 (aX_ne_zero X) h2, sqTestP_mul_iff hp2 (bX_ne_zero X) h4]
  have k1 : kap p 1 = ((0 : ZMod 2), (0 : ZMod 2)) := kap_one
  have k2 : kap p (-(n : ℤ) ^ 2) = (0, eP p) := by
    rw [kp_neg p hn2, kp_sq p hn0, kp_neg_one hodd, add_zero]
  have k3 : kap p (-(n : ℤ)) = (1, eP p + AP p p) := by
    rw [kp_neg p hn0, kp_neg_one hodd, kp_n hodd p hn]; ext <;> simp
  have k4 : kap p (2 * (n : ℤ) ^ 2) = (0, fP p) := by
    rw [kap_mul (by norm_num) hn2, kp_sq p hn0, kp_two hodd, add_zero]
  have k5 : kap p (-2 * (n : ℤ)) = (1, eP p + fP p + AP p p) := by
    rw [kap_mul (by norm_num) hn0, show (-2 : ℤ) = -(2 : ℤ) by norm_num, kp_neg p (by norm_num),
      kp_neg_one hodd, kp_two hodd, kp_n hodd p hn]
    ext <;> simp
  rw [k1, k2, k3, k4, k5, kp_n hodd p hn, kp_aX hodd p, kp_bX hodd p, tors_cond]

end AtP

/-! ### `kap2` at `2` -/

section At2

variable (hodd : Odd n)
include hodd

lemma k2q (q : n.primeFactors) : kap2 ((q : ℕ) : ℤ) = (0, eP q, fP q) := by
  have h : ¬ (2 : ℤ) ∣ ((q : ℕ) : ℤ) := by
    have := not_two_dvd hodd q
    exact_mod_cast this
  rw [kap2_unit h, c4_natCast (not_two_dvd hodd q), c8_natCast (not_two_dvd hodd q)]; rfl

lemma k2_prod (g : n.primeFactors → ZMod 2) :
    kap2 (∏ q : n.primeFactors, ((q : ℕ) : ℤ) ^ (g q).val) =
      (0, ∑ q, g q * eP q, ∑ q, g q * fP q) := by
  rw [kap2_prod _ _ fun q _ => pow_ne_zero _ (by exact_mod_cast (Fact.out : (q : ℕ).Prime).ne_zero)]
  have : ∀ q : n.primeFactors, kap2 (((q : ℕ) : ℤ) ^ (g q).val) = (0, g q * eP q, g q * fP q) := by
    intro q
    rw [kap2_pow (by exact_mod_cast (Fact.out : (q : ℕ).Prime).ne_zero), val_smul, k2q hodd]
    simp
  simp only [this]
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]

omit hodd in
lemma k2_neg_one : kap2 (-1) = (0, 1, 0) := by
  rw [kap2_unit (by decide)]; decide

omit hodd in
lemma k2_neg {m : ℤ} (hm : m ≠ 0) : kap2 (-m) = kap2 (-1) + kap2 m := by
  rw [show -m = -1 * m by ring, kap2_mul (by norm_num) hm]

lemma k2_aX (X : Idx n.primeFactors → ZMod 2) :
    kap2 (aX X) = (0, xs X + ∑ q, vX X q * eP q, ∑ q, vX X q * fP q) := by
  unfold aX
  rw [kap2_mul (neg_one_pow_ne_zero _) (prod_pow_ne_zero _), kap2_pow (by norm_num), val_smul,
    k2_neg_one, k2_prod hodd]
  ext <;> simp

lemma k2_bX (X : Idx n.primeFactors → ZMod 2) :
    kap2 (bX X) = (tX X, xs X + ∑ q, uX X q * eP q, ∑ q, uX X q * fP q) := by
  unfold bX
  rw [kap2_mul (neg_one_pow_ne_zero _) (mul_ne_zero (two_pow_ne_zero' _) (prod_pow_ne_zero _)),
    kap2_mul (two_pow_ne_zero' _) (prod_pow_ne_zero _), kap2_pow (by norm_num),
    kap2_pow (by norm_num), val_smul, val_smul, k2_neg_one, kap2_two, k2_prod hodd]
  ext <;> simp

lemma k2_n (hn : Squarefree n) : kap2 (n : ℤ) = (0, νn n, φn n) := by
  rw [n_eq_prod hn]
  have := k2_prod hodd (n := n) (fun _ => 1)
  simp only [ZMod.val_one, pow_one, one_mul] at this
  rw [this]; rfl

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
omit hodd in
lemma two_cond (α4 α8 y0 β4 β8 ν φ : ZMod 2) :
    (((0 : ZMod 2), α4, α8) = ((0 : ZMod 2), (0 : ZMod 2), (0 : ZMod 2)) ∧
          (y0, β4, β8) = ((0 : ZMod 2), (0 : ZMod 2), (0 : ZMod 2)) ∨
        ((0 : ZMod 2), α4, α8) = ((0 : ZMod 2), (0 : ZMod 2), (0 : ZMod 2)) ∧
          (y0, β4, β8) = ((0 : ZMod 2), (0 : ZMod 2), (1 : ZMod 2)) ∨
        ((0 : ZMod 2), α4, α8) = (0, ν, φ) ∧ (y0, β4, β8) = ((1 : ZMod 2), (0 : ZMod 2), (1 : ZMod 2)) ∨
        ((0 : ZMod 2), α4, α8) = (0, ν, φ) ∧ (y0, β4, β8) = ((1 : ZMod 2), (0 : ZMod 2), (0 : ZMod 2)) ∨
        ((0 : ZMod 2), α4, α8) = (0, 1 + ν, φ) ∧ (y0, β4, β8) = (1, 1 + ν, 1 + φ) ∨
        ((0 : ZMod 2), α4, α8) = (0, 1 + ν, φ) ∧ (y0, β4, β8) = (1, 1 + ν, φ) ∨
        ((0 : ZMod 2), α4, α8) = ((0 : ZMod 2), (1 : ZMod 2), (0 : ZMod 2)) ∧
          (y0, β4, β8) = (0, 1 + ν, 1 + φ) ∨
        ((0 : ZMod 2), α4, α8) = ((0 : ZMod 2), (1 : ZMod 2), (0 : ZMod 2)) ∧
          (y0, β4, β8) = (0, 1 + ν, φ)) ↔
      (α8 = y0 * φ ∧ β4 = (1 + ν) * α4) := by
  simp only [Prod.mk.injEq, true_and]
  revert α4 α8 y0 β4 β8 ν φ; decide

/-- The local condition at `2`. -/
theorem twoTest_iff (hn : Squarefree n) (X : Idx n.primeFactors → ZMod 2) :
    twoTest n (aX X) (bX X) = true ↔
      (∑ q, vX X q * fP q = tX X * φn n ∧
        xs X + ∑ q, uX X q * eP q = (1 + νn n) * (xs X + ∑ q, vX X q * eP q)) := by
  have hn0 := n_ne_zero' hodd
  have h5 : (5 : ℤ) ≠ 0 := by norm_num
  have h10 : (10 : ℤ) ≠ 0 := by norm_num
  have h2 : (2 : ℤ) ≠ 0 := by norm_num
  have hm : (-(n : ℤ)) ≠ 0 := neg_ne_zero.2 hn0
  have hm10 : (-10 * (n : ℤ)) ≠ 0 := mul_ne_zero (by norm_num) hn0
  have hm2 : (-2 * (n : ℤ)) ≠ 0 := mul_ne_zero (by norm_num) hn0
  have hm5 : (-5 * (n : ℤ)) ≠ 0 := mul_ne_zero (by norm_num) hn0
  have hm1 : (-1 : ℤ) ≠ 0 := by norm_num
  unfold twoTest s2list
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
    sqTest2_mul_iff (aX_ne_zero X) one_ne_zero, sqTest2_mul_iff (bX_ne_zero X) one_ne_zero,
    sqTest2_mul_iff (bX_ne_zero X) h5, sqTest2_mul_iff (aX_ne_zero X) hn0,
    sqTest2_mul_iff (bX_ne_zero X) h10, sqTest2_mul_iff (bX_ne_zero X) h2,
    sqTest2_mul_iff (aX_ne_zero X) hm, sqTest2_mul_iff (bX_ne_zero X) hm10,
    sqTest2_mul_iff (bX_ne_zero X) hm2, sqTest2_mul_iff (aX_ne_zero X) hm1,
    sqTest2_mul_iff (bX_ne_zero X) hm5, sqTest2_mul_iff (bX_ne_zero X) hm]
  have kn := k2_n hodd hn
  have k5 : kap2 5 = (0, 0, 1) := by rw [kap2_unit (by decide)]; decide
  have k10 : kap2 10 = (1, 0, 1) := by
    rw [show (10 : ℤ) = 2 * 5 by norm_num, kap2_mul h2 h5, kap2_two, k5]; rfl
  have kmn : kap2 (-(n : ℤ)) = (0, 1 + νn n, φn n) := by
    rw [k2_neg hn0, k2_neg_one, kn]; ext <;> simp
  have kmul : ∀ c : ℤ, c ≠ 0 → kap2 (c * (n : ℤ)) = kap2 c + kap2 (n : ℤ) :=
    fun c hc => kap2_mul hc hn0
  have km10 : kap2 (-10 * (n : ℤ)) = (1, 1 + νn n, 1 + φn n) := by
    rw [kmul _ (by norm_num), show (-10 : ℤ) = -(10 : ℤ) by norm_num, k2_neg h10, k2_neg_one, k10, kn]
    ext <;> simp
  have km2 : kap2 (-2 * (n : ℤ)) = (1, 1 + νn n, φn n) := by
    rw [kmul _ (by norm_num), show (-2 : ℤ) = -(2 : ℤ) by norm_num, k2_neg h2, k2_neg_one, kap2_two, kn]
    ext <;> simp
  have km5 : kap2 (-5 * (n : ℤ)) = (0, 1 + νn n, 1 + φn n) := by
    rw [kmul _ (by norm_num), show (-5 : ℤ) = -(5 : ℤ) by norm_num, k2_neg h5, k2_neg_one, k5, kn]
    ext <;> simp
  rw [kap2_one, k5, kn, k10, kap2_two, kmn, km10, km2, k2_neg_one, km5, k2_aX hodd, k2_bX hodd]
  exact two_cond _ _ _ _ _ _ _

end At2

/-! ### Assembling the local conditions into `S(n) X = 0` -/

section Global

variable (hodd : Odd n)

lemma AP_sum (p : n.primeFactors) (g : n.primeFactors → ZMod 2) :
    ∑ q, AP p q * g q = AP p p * g p + ∑ q, (if q = p then 0 else g q * lgP p q) := by
  have : ∀ q, AP p q * g q = if q = p then AP p p * g q else g q * lgP p q := by
    intro q
    by_cases h : q = p
    · subst h; simp
    · rw [AP, if_neg h, if_neg h, mul_comm]
  rw [Finset.sum_congr rfl fun q _ => this q]
  exact sum_ite_split p _ _

include hodd in
lemma AP_recip (p q : n.primeFactors) :
    AP q p = AP p q + eP p * eP q + (if q = p then eP p else 0) := by
  by_cases h : q = p
  · subst h; simp only [ite_true]
    generalize AP q q = a; generalize eP q = b; revert a b; decide
  · rw [AP, AP, if_neg (Ne.symm h), if_neg h, if_neg h, add_zero]
    have hr : lgP q p + lgP p q = eP p * eP q :=
      lg_recip (p := (p : ℕ)) (q := (q : ℕ)) (odd_of_mem hodd p) (odd_of_mem hodd q)
        (fun h' => Ne.symm h (Subtype.ext h'))
    generalize lgP q p = a at hr ⊢
    generalize lgP p q = b at hr ⊢
    generalize eP p * eP q = c at hr ⊢
    subst hr
    revert a b; decide

include hodd in
lemma AP_recip_sum (p : n.primeFactors) (g : n.primeFactors → ZMod 2) :
    ∑ q, AP q p * g q = ∑ q, AP p q * g q + eP p * ∑ q, eP q * g q + eP p * g p := by
  simp only [AP_recip hodd p, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma mulVec_eq_zero_iff (X : Idx n.primeFactors → ZMod 2) :
    SM n *ᵥ X = 0 ↔
      (∀ p, (SM n *ᵥ X) (.inl (.inl p)) = 0) ∧ (∀ p, (SM n *ᵥ X) (.inl (.inr p)) = 0) ∧
        (SM n *ᵥ X) (.inr 0) = 0 ∧ (SM n *ᵥ X) (.inr 1) = 0 := by
  constructor
  · intro h; simp [h]
  · rintro ⟨h1, h2, h3, h4⟩
    ext i
    rcases i with (p | p) | k
    · exact h1 p
    · exact h2 p
    · fin_cases k
      · exact h3
      · exact h4

include hodd in
/-- The raw local conditions are equivalent to `S(n) X = 0`. -/
theorem raw_iff (X : Idx n.primeFactors → ZMod 2) :
    ((∀ p : n.primeFactors,
        (xs X * eP p + ∑ q, (if q = p then 0 else vX X q * lgP p q) =
            uX X p * eP p + vX X p * AP p p ∧
          xs X * eP p + tX X * fP p + ∑ q, (if q = p then 0 else uX X q * lgP p q) =
            uX X p * (eP p + AP p p) + vX X p * fP p)) ∧
      (∑ q, vX X q * fP q = tX X * φn n ∧
        xs X + ∑ q, uX X q * eP q = (1 + νn n) * (xs X + ∑ q, vX X q * eP q))) ↔
    SM n *ᵥ X = 0 := by
  rw [mulVec_eq_zero_iff]
  unfold SM
  simp only [mulVec_u, mulVec_v, mulVec_t, mulVec_w]
  rw [show (∑ q, uX X q * eP q) = ∑ q, eP q * uX X q from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _,
    show (∑ q, vX X q * eP q) = ∑ q, eP q * vX X q from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _,
    show (∑ q, vX X q * fP q) = ∑ q, fP q * vX X q from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  have hU : ∀ p, ∑ q, AP p q * vX X q = AP p p * vX X p +
      ∑ q, (if q = p then 0 else vX X q * lgP p q) := fun p => AP_sum p _
  have hV : ∀ p, ∑ q, AP q p * uX X q = AP p p * uX X p +
      ∑ q, (if q = p then 0 else uX X q * lgP p q) + eP p * ∑ q, eP q * uX X q + eP p * uX X p :=
    fun p => by rw [AP_recip_sum hodd, AP_sum]
  simp only [hU, hV, xs]
  generalize ∑ q, eP q * uX X q = Eu
  generalize ∑ q, eP q * vX X q = Ev
  generalize ∑ q, fP q * vX X q = Fv
  generalize νn n = ν
  generalize φn n = φ
  simp only [uX, vX, tX, wX]
  generalize X (.inr 1) = w
  generalize X (.inr 0) = t
  have hw : ∀ Eu Ev w ν : ZMod 2,
      ((w + Eu + Eu = (1 + ν) * (w + Eu + Ev)) ↔ ((1 + ν) * (Eu + Ev) + ν * w = 0)) := by decide
  have hw' : ∀ Eu Ev w ν : ZMod 2, (1 + ν) * (Eu + Ev) + ν * w = 0 → ν * w = 0 := by decide
  have hT : ∀ Fv t φ : ZMod 2, (Fv = t * φ) ↔ (Fv + φ * t = 0) := by decide
  have kU : ∀ e u v r O Eu w ν : ZMod 2, ν * w = 0 →
      ((w + Eu) * e + O = u * e + v * r ↔ e * u + e * Eu + (r * v + O) + (1 + ν) * e * w = 0) := by
    decide
  have kV : ∀ e f u v t r O Eu w ν : ZMod 2, ν * w = 0 →
      ((w + Eu) * e + t * f + O = u * (e + r) + v * f ↔
        r * u + O + e * Eu + e * u + f * v + f * t + (1 + ν) * e * w = 0) := by
    decide
  constructor
  · rintro ⟨hP, h1, h2⟩
    have h2' := (hw Eu Ev w ν).1 h2
    have hνw := hw' Eu Ev w ν h2'
    exact ⟨fun p => (kU _ _ _ _ _ _ _ _ hνw).1 (hP p).1,
      fun p => (kV _ _ _ _ _ _ _ _ _ _ hνw).1 (hP p).2, (hT _ _ _).1 h1, h2'⟩
  · rintro ⟨hP1, hP2, h3, h4⟩
    have hνw := hw' Eu Ev w ν h4
    exact ⟨fun p => ⟨(kU _ _ _ _ _ _ _ _ hνw).2 (hP1 p), (kV _ _ _ _ _ _ _ _ _ _ hνw).2 (hP2 p)⟩,
      (hT _ _ _).2 h3, (hw Eu Ev w ν).2 h4⟩

end Global

/-! ### The Selmer group -/

section Sel

/-- `Sel⁽²⁾(E_n)`. -/
noncomputable abbrev SelN (hn : Squarefree n) :=
  Selmer.selmer2 (ECN_isRoots n) (CNLocal.ECN_ne₁₂ hn) (CNLocal.ECN_ne₁₃ hn) (CNLocal.ECN_ne₂₃ hn)

/-- The parametrisation `X ↦ ([a], [b])`. -/
noncomputable def Φ (X : Idx n.primeFactors → ZMod 2) : Additive (SqClass ℚ) × Additive (SqClass ℚ) :=
  (Additive.ofMul (sqClass ((aX X : ℤ) : ℚ)), Additive.ofMul (sqClass ((bX X : ℤ) : ℚ)))

lemma prime_dvd_prod {p : ℕ} (hp : p.Prime) (g : n.primeFactors → ℕ)
    (h : (p : ℤ) ∣ ∏ q : n.primeFactors, ((q : ℕ) : ℤ) ^ g q) : p ∣ n := by
  have hpz := Nat.prime_iff_prime_int.1 hp
  obtain ⟨q, -, hq⟩ := (Prime.dvd_finsetProd_iff hpz _).1 h
  have h1 := hpz.dvd_of_dvd_pow hq
  rw [Int.natCast_dvd_natCast] at h1
  rw [(Nat.prime_dvd_prime_iff_eq hp Fact.out).1 h1]
  exact Nat.dvd_of_mem_primeFactors q.2

lemma not_dvd_neg_one_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : ¬ (p : ℤ) ∣ (-1) ^ k := by
  have hpz := Nat.prime_iff_prime_int.1 hp
  intro h
  have := hpz.dvd_of_dvd_pow h
  rw [Int.dvd_neg] at this
  exact hpz.not_dvd_one this

lemma supp_aX (X : Idx n.primeFactors → ZMod 2) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ aX X → p ∣ 2 * n := by
  intro p hp h
  have hpz := Nat.prime_iff_prime_int.1 hp
  rcases hpz.dvd_or_dvd h with h | h
  · exact absurd h (not_dvd_neg_one_pow hp _)
  · exact (prime_dvd_prod hp _ h).mul_left 2

lemma supp_bX (X : Idx n.primeFactors → ZMod 2) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ bX X → p ∣ 2 * n := by
  intro p hp h
  have hpz := Nat.prime_iff_prime_int.1 hp
  rcases hpz.dvd_or_dvd h with h | h
  · exact absurd h (not_dvd_neg_one_pow hp _)
  rcases hpz.dvd_or_dvd h with h | h
  · have h2 := hpz.dvd_of_dvd_pow h
    have : p ∣ 2 := by exact_mod_cast h2
    exact this.mul_right n
  · exact (prime_dvd_prod hp _ h).mul_left 2

lemma prod_pos (g : n.primeFactors → ℕ) : 0 < ∏ q : n.primeFactors, ((q : ℕ) : ℤ) ^ g q :=
  Finset.prod_pos fun q _ => pow_pos (by exact_mod_cast (Fact.out : (q : ℕ).Prime).pos) _

lemma pos_iff_neg_one_pow {k : ℕ} {A : ℤ} (hA : 0 < A) : 0 < (-1) ^ k * A ↔ 0 < ((-1 : ℤ)) ^ k :=
  mul_pos_iff_of_pos_right hA

lemma sign_true (X : Idx n.primeFactors → ZMod 2) :
    (decide (0 < aX X) == decide (0 < bX X)) = true := by
  have h1 : 0 < aX X ↔ 0 < ((-1 : ℤ)) ^ (xs X).val := pos_iff_neg_one_pow (prod_pos _)
  have h2 : 0 < bX X ↔ 0 < ((-1 : ℤ)) ^ (xs X).val :=
    pos_iff_neg_one_pow (mul_pos (pow_pos (by norm_num) _) (prod_pos _))
  simp [h1, h2]

variable (hn : Squarefree n) (hodd : Odd n)
include hn hodd

/-- **`Φ X ∈ Sel⁽²⁾(E_n)` iff `S(n) X = 0`.** -/
theorem mem_sel_iff (X : Idx n.primeFactors → ZMod 2) : Φ X ∈ SelN hn ↔ SM n *ᵥ X = 0 := by
  have hn0 : n ≠ 0 := by rintro rfl; exact not_squarefree_zero hn
  unfold Φ
  rw [mem_selmer2_iff_selTest hn hodd (aX_ne_zero X) (bX_ne_zero X) (supp_aX X) (supp_bX X),
    ← raw_iff hodd]
  unfold selTest
  rw [sign_true, Bool.true_and, Bool.and_eq_true, List.all_eq_true, twoTest_iff hodd hn]
  apply and_congr _ Iff.rfl
  constructor
  · intro h p
    refine (torsTest_iff hodd p hn X).1 (h p ?_)
    rw [Nat.mem_primeFactorsList hn0]
    exact ⟨Fact.out, Nat.dvd_of_mem_primeFactors p.2⟩
  · intro h p hp
    rw [Nat.mem_primeFactorsList hn0] at hp
    have hp' : p ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hp.1, hp.2, hn0⟩
    exact (torsTest_iff hodd ⟨p, hp'⟩ hn X).2 (h ⟨p, hp'⟩)

end Sel

end BsdB.MonskySelmer
