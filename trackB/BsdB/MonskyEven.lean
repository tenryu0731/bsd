import BsdB.MonskyCount
import BsdB.SelTestEven
import BsdB.MonskyEvenMatrix

/-!
# `Sel⁽²⁾(E_{2m})` as the kernel of a symmetric matrix over `𝔽₂` (`m` odd squarefree)

`X = (u, v, t, s, w) ∈ 𝔽₂^{2k+3}` parametrises the pair
`a = (-1)^σ 2^s ∏ q^{v_q}`, `b = (-1)^σ 2^t ∏ q^{u_q}` with `σ = w + ∑ e_q u_q`.
The local conditions (odd `p ∣ m`, `2`, `∞`) are equivalent to `SME m X = 0`, the map is a
bijection onto `Sel⁽²⁾(E_{2m})`, so `#Sel = 2^{dim ker}`, and `dim ker` is even iff
`m ≡ 1 (mod 4)`.
-/

open BSDTrackA Matrix Module

namespace BsdB.MonskyEven

open SelTest LocalKappa MonskyMatrix MonskySelmer MonskyEvenMatrix SelTestEven

variable {m : ℕ}

/-- The matrix for `n = 2m`. -/
noncomputable def SME (m : ℕ) : Matrix (IdxE m.primeFactors) (IdxE m.primeFactors) (ZMod 2) :=
  SE eP fP MonskySelmer.AP (νn m) (φn m)

abbrev uE (X : IdxE m.primeFactors → ZMod 2) (q : m.primeFactors) : ZMod 2 := X (.inl (.inl q))
abbrev vE (X : IdxE m.primeFactors → ZMod 2) (q : m.primeFactors) : ZMod 2 := X (.inl (.inr q))
abbrev tE (X : IdxE m.primeFactors → ZMod 2) : ZMod 2 := X (.inr 0)
abbrev sE (X : IdxE m.primeFactors → ZMod 2) : ZMod 2 := X (.inr 1)
abbrev wE (X : IdxE m.primeFactors → ZMod 2) : ZMod 2 := X (.inr 2)

def xsE (X : IdxE m.primeFactors → ZMod 2) : ZMod 2 := wE X + ∑ q, eP q * uE X q

def aE (X : IdxE m.primeFactors → ZMod 2) : ℤ :=
  (-1) ^ (xsE X).val * (2 ^ (sE X).val * ∏ q : m.primeFactors, ((q : ℕ) : ℤ) ^ (vE X q).val)

def bE (X : IdxE m.primeFactors → ZMod 2) : ℤ :=
  (-1) ^ (xsE X).val * (2 ^ (tE X).val * ∏ q : m.primeFactors, ((q : ℕ) : ℤ) ^ (uE X q).val)

lemma aE_ne_zero (X : IdxE m.primeFactors → ZMod 2) : aE X ≠ 0 :=
  mul_ne_zero (MonskySelmer.neg_one_pow_ne_zero _) (mul_ne_zero (two_pow_ne_zero' _) (prod_pow_ne_zero _))

lemma bE_ne_zero (X : IdxE m.primeFactors → ZMod 2) : bE X ≠ 0 :=
  mul_ne_zero (MonskySelmer.neg_one_pow_ne_zero _) (mul_ne_zero (two_pow_ne_zero' _) (prod_pow_ne_zero _))

lemma N_ne_zero (hodd : Odd m) : ((2 * m : ℕ) : ℤ) ≠ 0 := by
  obtain ⟨k, hk⟩ := hodd; omega

/-! ### At an odd prime `p ∣ m` -/

section AtP

variable (hodd : Odd m) (p : m.primeFactors)
include hodd

lemma kp_aE (X : IdxE m.primeFactors → ZMod 2) :
    kap p (aE X) = (vE X p, xsE X * eP p + sE X * fP p +
      ∑ q, (if q = p then 0 else vE X q * lgP p q)) := by
  unfold aE
  rw [kap_mul (MonskySelmer.neg_one_pow_ne_zero _) (mul_ne_zero (two_pow_ne_zero' _) (prod_pow_ne_zero _)),
    kap_mul (two_pow_ne_zero' _) (prod_pow_ne_zero _), kap_pow (by norm_num), kap_pow (by norm_num),
    val_smul, val_smul, kp_neg_one hodd, kp_two hodd, kp_prod]
  ext <;> simp [add_assoc]

lemma kp_bE (X : IdxE m.primeFactors → ZMod 2) :
    kap p (bE X) = (uE X p, xsE X * eP p + tE X * fP p +
      ∑ q, (if q = p then 0 else uE X q * lgP p q)) := by
  unfold bE
  rw [kap_mul (MonskySelmer.neg_one_pow_ne_zero _) (mul_ne_zero (two_pow_ne_zero' _) (prod_pow_ne_zero _)),
    kap_mul (two_pow_ne_zero' _) (prod_pow_ne_zero _), kap_pow (by norm_num), kap_pow (by norm_num),
    val_smul, val_smul, kp_neg_one hodd, kp_two hodd, kp_prod]
  ext <;> simp [add_assoc]

lemma kp_N (hm : Squarefree m) : kap p ((2 * m : ℕ) : ℤ) = (1, fP p + MonskySelmer.AP p p) := by
  rw [Nat.cast_mul, Nat.cast_ofNat, kap_mul (by norm_num) (n_ne_zero' hodd), kp_two hodd,
    kp_n hodd p hm]
  ext <;> simp

/-- The local condition at an odd `p ∣ m`. -/
theorem torsTestE_iff (hm : Squarefree m) (X : IdxE m.primeFactors → ZMod 2) :
    torsTest p (2 * m) (aE X) (bE X) = true ↔
      (xsE X * eP p + sE X * fP p + ∑ q, (if q = p then 0 else vE X q * lgP p q) =
          uE X p * eP p + vE X p * (fP p + MonskySelmer.AP p p) ∧
        xsE X * eP p + tE X * fP p + ∑ q, (if q = p then 0 else uE X q * lgP p q) =
          uE X p * (eP p + (fP p + MonskySelmer.AP p p)) + vE X p * fP p) := by
  have hp2 := odd_of_mem hodd p
  have hn0 := N_ne_zero hodd
  have hn2 : ((2 * m : ℕ) : ℤ) ^ 2 ≠ 0 := pow_ne_zero _ hn0
  have h1 : (-((2 * m : ℕ) : ℤ) ^ 2) ≠ 0 := neg_ne_zero.2 hn2
  have h2 : (-((2 * m : ℕ) : ℤ)) ≠ 0 := neg_ne_zero.2 hn0
  have h3 : (2 * ((2 * m : ℕ) : ℤ) ^ 2) ≠ 0 := mul_ne_zero (by norm_num) hn2
  have h4 : (-2 * ((2 * m : ℕ) : ℤ)) ≠ 0 := mul_ne_zero (by norm_num) hn0
  unfold torsTest tlist
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
    sqTestP_mul_iff hp2 (aE_ne_zero X) one_ne_zero, sqTestP_mul_iff hp2 (bE_ne_zero X) one_ne_zero,
    sqTestP_mul_iff hp2 (aE_ne_zero X) h1, sqTestP_mul_iff hp2 (bE_ne_zero X) h2,
    sqTestP_mul_iff hp2 (aE_ne_zero X) hn0, sqTestP_mul_iff hp2 (bE_ne_zero X) h3,
    sqTestP_mul_iff hp2 (aE_ne_zero X) h2, sqTestP_mul_iff hp2 (bE_ne_zero X) h4]
  have kN := kp_N hodd p hm
  have k1 : kap p 1 = ((0 : ZMod 2), (0 : ZMod 2)) := kap_one
  have k2 : kap p (-((2 * m : ℕ) : ℤ) ^ 2) = (0, eP p) := by
    rw [kp_neg p hn2, kp_sq p hn0, kp_neg_one hodd, add_zero]
  have k3 : kap p (-((2 * m : ℕ) : ℤ)) = (1, eP p + (fP p + MonskySelmer.AP p p)) := by
    rw [kp_neg p hn0, kp_neg_one hodd, kN]; ext <;> simp
  have k4 : kap p (2 * ((2 * m : ℕ) : ℤ) ^ 2) = (0, fP p) := by
    rw [kap_mul (by norm_num) hn2, kp_sq p hn0, kp_two hodd, add_zero]
  have k5 : kap p (-2 * ((2 * m : ℕ) : ℤ)) = (1, eP p + fP p + (fP p + MonskySelmer.AP p p)) := by
    rw [kap_mul (by norm_num) hn0, show (-2 : ℤ) = -(2 : ℤ) by norm_num, kp_neg p (by norm_num),
      kp_neg_one hodd, kp_two hodd, kN]
    ext <;> simp
  rw [k1, k2, k3, k4, k5, kN, kp_aE hodd p, kp_bE hodd p, tors_cond]

end AtP

/-! ### At `2` -/

section At2

variable (hodd : Odd m)
include hodd

lemma k2_aE (X : IdxE m.primeFactors → ZMod 2) :
    kap2 (aE X) = (sE X, xsE X + ∑ q, vE X q * eP q, ∑ q, vE X q * fP q) := by
  unfold aE
  rw [kap2_mul (MonskySelmer.neg_one_pow_ne_zero _) (mul_ne_zero (two_pow_ne_zero' _) (prod_pow_ne_zero _)),
    kap2_mul (two_pow_ne_zero' _) (prod_pow_ne_zero _), kap2_pow (by norm_num),
    kap2_pow (by norm_num), val_smul, val_smul, k2_neg_one, kap2_two, k2_prod hodd]
  ext <;> simp

lemma k2_bE (X : IdxE m.primeFactors → ZMod 2) :
    kap2 (bE X) = (tE X, xsE X + ∑ q, uE X q * eP q, ∑ q, uE X q * fP q) := by
  unfold bE
  rw [kap2_mul (MonskySelmer.neg_one_pow_ne_zero _) (mul_ne_zero (two_pow_ne_zero' _) (prod_pow_ne_zero _)),
    kap2_mul (two_pow_ne_zero' _) (prod_pow_ne_zero _), kap2_pow (by norm_num),
    kap2_pow (by norm_num), val_smul, val_smul, k2_neg_one, kap2_two, k2_prod hodd]
  ext <;> simp

lemma k2_N (hm : Squarefree m) : kap2 ((2 * m : ℕ) : ℤ) = (1, νn m, φn m) := by
  rw [Nat.cast_mul, Nat.cast_ofNat, kap2_mul (by norm_num) (n_ne_zero' hodd), kap2_two,
    k2_n hodd hm]
  ext <;> simp

lemma c4_c8_m (hm : Squarefree m) : c4 (m : ℤ) = νn m ∧ c8 (m : ℤ) = φn m := by
  have h2 : ¬ (2 : ℤ) ∣ (m : ℤ) := by obtain ⟨k, hk⟩ := hodd; omega
  have := (kap2_unit h2).symm.trans (k2_n hodd hm)
  simp only [Prod.mk.injEq, true_and] at this
  exact this

lemma k2_5N (hm : Squarefree m) : kap2 (5 - ((2 * m : ℕ) : ℤ)) = (0, 1, 1 + νn m) := by
  have h2 : ¬ (2 : ℤ) ∣ (5 - ((2 * m : ℕ) : ℤ)) := by push_cast; omega
  rw [kap2_unit h2, ← (c4_c8_m hodd hm).1]
  unfold c4 c8 g4 g8
  have hm8 : (m : ℤ) % 8 = 1 ∨ (m : ℤ) % 8 = 3 ∨ (m : ℤ) % 8 = 5 ∨ (m : ℤ) % 8 = 7 := by
    obtain ⟨k, hk⟩ := hodd; omega
  have e : (5 - ((2 * m : ℕ) : ℤ)) % 8 = (5 - 2 * ((m : ℤ) % 8)) % 8 := by push_cast; omega
  rw [e]
  rcases hm8 with h | h | h | h <;> rw [h] <;> decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
omit hodd in
lemma two_condE (s a4 a8 t b4 b8 μ ψ : ZMod 2) :
    (((s, a4, a8) = ((0 : ZMod 2), (0 : ZMod 2), (0 : ZMod 2)) ∧
          (t, b4, b8) = ((0 : ZMod 2), (0 : ZMod 2), (0 : ZMod 2))) ∨
        ((s, a4, a8) = ((0 : ZMod 2), (1 : ZMod 2), (0 : ZMod 2)) ∧ (t, b4, b8) = (1, 1 + μ, ψ)) ∨
        ((s, a4, a8) = (1, μ, ψ) ∧ (t, b4, b8) = ((1 : ZMod 2), (0 : ZMod 2), (0 : ZMod 2))) ∨
        ((s, a4, a8) = ((0 : ZMod 2), (0 : ZMod 2), (1 : ZMod 2)) ∧ (t, b4, b8) = (0, 1, 1 + μ)) ∨
        ((s, a4, a8) = (1, 1 + μ, ψ) ∧ (t, b4, b8) = (0, 1 + μ, ψ)) ∨
        ((s, a4, a8) = ((0 : ZMod 2), (1 : ZMod 2), (1 : ZMod 2)) ∧
          (t, b4, b8) = (1, μ, ψ + 1 + μ)) ∨
        ((s, a4, a8) = (1, μ, ψ + 1) ∧ (t, b4, b8) = (1, 1, 1 + μ)) ∨
        ((s, a4, a8) = (1, 1 + μ, ψ + 1) ∧ (t, b4, b8) = (0, μ, ψ + 1 + μ))) ↔
      (a4 = t + s + s * μ ∧ b4 = (t + s) * (1 + μ) + a8 + s * ψ ∧
        b8 = (t + s) * ψ + (a8 + s * ψ) * (1 + μ)) := by
  simp only [Prod.mk.injEq]
  revert s a4 a8 t b4 b8 μ ψ; decide

/-- The local condition at `2`. -/
theorem twoTestE_iff (hm : Squarefree m) (X : IdxE m.primeFactors → ZMod 2) :
    twoTestE (2 * m) (aE X) (bE X) = true ↔
      (xsE X + ∑ q, vE X q * eP q = tE X + sE X + sE X * νn m ∧
        xsE X + ∑ q, uE X q * eP q =
          (tE X + sE X) * (1 + νn m) + ∑ q, vE X q * fP q + sE X * φn m ∧
        ∑ q, uE X q * fP q =
          (tE X + sE X) * φn m + (∑ q, vE X q * fP q + sE X * φn m) * (1 + νn m)) := by
  have hN := N_ne_zero hodd
  have h5 : (5 : ℤ) - ((2 * m : ℕ) : ℤ) ≠ 0 := five_sub_ne ⟨m, by ring⟩
  have h1 : (-1 : ℤ) ≠ 0 := by norm_num
  have h2 : (2 : ℤ) ≠ 0 := by norm_num
  have hm5 : (-5 : ℤ) ≠ 0 := by norm_num
  have hmN : -((2 * m : ℕ) : ℤ) ≠ 0 := neg_ne_zero.2 hN
  have hm2N : -2 * ((2 * m : ℕ) : ℤ) ≠ 0 := mul_ne_zero (by norm_num) hN
  have hmN5 : -((2 * m : ℕ) : ℤ) * (5 - ((2 * m : ℕ) : ℤ)) ≠ 0 := mul_ne_zero hmN h5
  have h5N : 5 * ((2 * m : ℕ) : ℤ) ≠ 0 := mul_ne_zero (by norm_num) hN
  have h25 : 2 * (5 - ((2 * m : ℕ) : ℤ)) ≠ 0 := mul_ne_zero (by norm_num) h5
  have hm5N : -5 * ((2 * m : ℕ) : ℤ) ≠ 0 := mul_ne_zero (by norm_num) hN
  have hm2N5 : -2 * ((2 * m : ℕ) : ℤ) * (5 - ((2 * m : ℕ) : ℤ)) ≠ 0 := mul_ne_zero hm2N h5
  unfold twoTestE s2Elist
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
    sqTest2_mul_iff (aE_ne_zero X) one_ne_zero, sqTest2_mul_iff (bE_ne_zero X) one_ne_zero,
    sqTest2_mul_iff (aE_ne_zero X) h1, sqTest2_mul_iff (bE_ne_zero X) hmN,
    sqTest2_mul_iff (aE_ne_zero X) hN, sqTest2_mul_iff (bE_ne_zero X) h2,
    sqTest2_mul_iff (aE_ne_zero X) (by norm_num : (5 : ℤ) ≠ 0), sqTest2_mul_iff (bE_ne_zero X) h5,
    sqTest2_mul_iff (aE_ne_zero X) hmN, sqTest2_mul_iff (bE_ne_zero X) hm2N,
    sqTest2_mul_iff (aE_ne_zero X) hm5, sqTest2_mul_iff (bE_ne_zero X) hmN5,
    sqTest2_mul_iff (aE_ne_zero X) h5N, sqTest2_mul_iff (bE_ne_zero X) h25,
    sqTest2_mul_iff (aE_ne_zero X) hm5N, sqTest2_mul_iff (bE_ne_zero X) hm2N5]
  have kN := k2_N hodd hm
  have k5N := k2_5N hodd hm
  have k5 : kap2 5 = (0, 0, 1) := by rw [kap2_unit (by decide)]; decide
  have km5 : kap2 (-5) = (0, 1, 1) := by rw [kap2_unit (by decide)]; decide
  have kmN : kap2 (-((2 * m : ℕ) : ℤ)) = (1, 1 + νn m, φn m) := by
    rw [k2_neg hN, k2_neg_one, kN]; ext <;> simp
  have km2N : kap2 (-2 * ((2 * m : ℕ) : ℤ)) = (0, 1 + νn m, φn m) := by
    rw [kap2_mul (by norm_num) hN, show (-2 : ℤ) = -(2 : ℤ) by norm_num, k2_neg h2, k2_neg_one,
      kap2_two, kN]
    ext <;> (try simp) <;> (generalize νn m = a; generalize φn m = b; revert a b; decide)
  have kmN5 : kap2 (-((2 * m : ℕ) : ℤ) * (5 - ((2 * m : ℕ) : ℤ))) = (1, νn m, φn m + 1 + νn m) := by
    rw [kap2_mul hmN h5, kmN, k5N]
    ext <;> (try simp) <;> (generalize νn m = a; generalize φn m = b; revert a b; decide)
  have k5N' : kap2 (5 * ((2 * m : ℕ) : ℤ)) = (1, νn m, φn m + 1) := by
    rw [kap2_mul (by norm_num) hN, k5, kN]; ext <;> (try simp) <;> (generalize νn m = a; generalize φn m = b; revert a b; decide)
  have k25 : kap2 (2 * (5 - ((2 * m : ℕ) : ℤ))) = (1, 1, 1 + νn m) := by
    rw [kap2_mul h2 h5, kap2_two, k5N]; ext <;> simp
  have km5N : kap2 (-5 * ((2 * m : ℕ) : ℤ)) = (1, 1 + νn m, φn m + 1) := by
    rw [kap2_mul (by norm_num) hN, km5, kN]; ext <;> (try simp) <;> (generalize νn m = a; generalize φn m = b; revert a b; decide)
  have km2N5 : kap2 (-2 * ((2 * m : ℕ) : ℤ) * (5 - ((2 * m : ℕ) : ℤ))) =
      (0, νn m, φn m + 1 + νn m) := by
    rw [kap2_mul hm2N h5, km2N, k5N]
    ext <;> (try simp) <;> (generalize νn m = a; generalize φn m = b; revert a b; decide)
  rw [kap2_one, kN, kap2_two, k5, k5N, kmN, km2N, km5, kmN5, k5N', k25, km5N, km2N5, k2_neg_one,
    k2_aE hodd, k2_bE hodd]
  exact two_condE _ _ _ _ _ _ _ _

end At2

/-! ### Assembling the local conditions into `SME m X = 0` -/

section Global

variable (hodd : Odd m)

lemma AP_row_sum (q : m.primeFactors) : ∑ p, MonskySelmer.AP q p = 0 := by
  have h := AP_sum q (fun _ => (1 : ZMod 2))
  simp only [mul_one, one_mul] at h
  rw [h, MonskySelmer.AP]
  simp only [↓reduceIte]
  exact zmod2_add_self _

lemma mulVecE_eq_zero_iff (X : IdxE m.primeFactors → ZMod 2) :
    SME m *ᵥ X = 0 ↔
      (∀ p, (SME m *ᵥ X) (.inl (.inl p)) = 0) ∧ (∀ p, (SME m *ᵥ X) (.inl (.inr p)) = 0) ∧
        (SME m *ᵥ X) (.inr 0) = 0 ∧ (SME m *ᵥ X) (.inr 1) = 0 ∧ (SME m *ᵥ X) (.inr 2) = 0 := by
  constructor
  · intro h; simp [h]
  · rintro ⟨h1, h2, h3, h4, h5⟩
    ext i
    rcases i with (p | p) | k
    · exact h1 p
    · exact h2 p
    · fin_cases k
      · exact h3
      · exact h4
      · exact h5

include hodd in
/-- The raw local conditions are equivalent to `SME m X = 0`. -/
theorem raw_iffE (X : IdxE m.primeFactors → ZMod 2) :
    ((∀ p : m.primeFactors,
        (xsE X * eP p + sE X * fP p + ∑ q, (if q = p then 0 else vE X q * lgP p q) =
            uE X p * eP p + vE X p * (fP p + MonskySelmer.AP p p) ∧
          xsE X * eP p + tE X * fP p + ∑ q, (if q = p then 0 else uE X q * lgP p q) =
            uE X p * (eP p + (fP p + MonskySelmer.AP p p)) + vE X p * fP p)) ∧
      (xsE X + ∑ q, vE X q * eP q = tE X + sE X + sE X * νn m ∧
        xsE X + ∑ q, uE X q * eP q =
          (tE X + sE X) * (1 + νn m) + ∑ q, vE X q * fP q + sE X * φn m ∧
        ∑ q, uE X q * fP q =
          (tE X + sE X) * φn m + (∑ q, vE X q * fP q + sE X * φn m) * (1 + νn m))) ↔
    SME m *ᵥ X = 0 := by
  rw [mulVecE_eq_zero_iff]
  unfold SME
  simp only [mulVecE_u, mulVecE_v, mulVecE_t, mulVecE_s, mulVecE_w]
  rw [show (∑ q, uE X q * eP q) = ∑ q, eP q * uE X q from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _,
    show (∑ q, vE X q * eP q) = ∑ q, eP q * vE X q from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _,
    show (∑ q, vE X q * fP q) = ∑ q, fP q * vE X q from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _,
    show (∑ q, uE X q * fP q) = ∑ q, fP q * uE X q from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  have hU : ∀ p, ∑ q, MonskySelmer.AP p q * vE X q = MonskySelmer.AP p p * vE X p +
      ∑ q, (if q = p then 0 else vE X q * lgP p q) := fun p => AP_sum p _
  have hV : ∀ p, ∑ q, MonskySelmer.AP q p * uE X q = MonskySelmer.AP p p * uE X p +
      ∑ q, (if q = p then 0 else uE X q * lgP p q) + eP p * ∑ q, eP q * uE X q +
        eP p * uE X p :=
    fun p => by rw [AP_recip_sum hodd, AP_sum]
  simp only [hU, hV, xsE]
  generalize ∑ q, eP q * uE X q = Eu
  generalize ∑ q, eP q * vE X q = Ev
  generalize ∑ q, fP q * vE X q = Fv
  generalize ∑ q, fP q * uE X q = Fu
  generalize νn m = μ
  generalize φn m = ψ
  simp only [uE, vE, tE, sE, wE]
  generalize X (.inr 2) = w
  generalize X (.inr 1) = s
  generalize X (.inr 0) = t
  have kU : ∀ e f u v s r O Eu w : ZMod 2,
      ((w + Eu) * e + s * f + O = u * e + v * (f + r) ↔
        e * u + e * Eu + (r * v + O) + f * v + f * s + e * w = 0) := by decide
  have kV : ∀ e f u v t r O Eu w : ZMod 2,
      ((w + Eu) * e + t * f + O = u * (e + (f + r)) + v * f ↔
        r * u + O + e * Eu + e * u + f * u + f * v + f * t + e * w = 0) := by decide
  have k2 : ∀ w Eu Ev t s μ ψ Fv Fu : ZMod 2,
      ((w + Eu + Ev = t + s + s * μ ∧
        w + Eu + Eu = (t + s) * (1 + μ) + Fv + s * ψ ∧
        Fu = (t + s) * ψ + (Fv + s * ψ) * (1 + μ)) ↔
      (Fv + (1 + μ) * t + (1 + μ + ψ) * s + w = 0 ∧
        Fu + (1 + μ + ψ) * t + (1 + μ + ψ) * s + (1 + μ) * w = 0 ∧
        Eu + Ev + t + (1 + μ) * s + w = 0)) := by decide
  constructor
  · rintro ⟨hP, h2⟩
    exact ⟨fun p => (kU _ _ _ _ _ _ _ _ _).1 (hP p).1,
      fun p => (kV _ _ _ _ _ _ _ _ _).1 (hP p).2, (k2 _ _ _ _ _ _ _ _ _).1 h2⟩
  · rintro ⟨hP1, hP2, h3⟩
    exact ⟨fun p => ⟨(kU _ _ _ _ _ _ _ _ _).2 (hP1 p), (kV _ _ _ _ _ _ _ _ _).2 (hP2 p)⟩,
      (k2 _ _ _ _ _ _ _ _ _).2 h3⟩

end Global

/-! ### The Selmer group -/

section Sel

lemma sqfree_N (hm : Squarefree m) (hodd : Odd m) : Squarefree (2 * m) :=
  MonskyCount.sqfree_two_mul hm hodd

lemma even_N : Even (2 * m) := ⟨m, by ring⟩

/-- `Sel⁽²⁾(E_{2m})`. -/
noncomputable abbrev SelE (hm : Squarefree m) (hodd : Odd m) :=
  Selmer.selmer2 (ECN_isRoots (2 * m)) (CNLocal.ECN_ne₁₂ (sqfree_N hm hodd))
    (CNLocal.ECN_ne₁₃ (sqfree_N hm hodd)) (CNLocal.ECN_ne₂₃ (sqfree_N hm hodd))

/-- The parametrisation `X ↦ ([a], [b])`. -/
noncomputable def ΦE (X : IdxE m.primeFactors → ZMod 2) :
    Additive (SqClass ℚ) × Additive (SqClass ℚ) :=
  (Additive.ofMul (sqClass ((aE X : ℤ) : ℚ)), Additive.ofMul (sqClass ((bE X : ℤ) : ℚ)))

lemma supp_two_pow_prod {p : ℕ} (hp : p.Prime) (k k' : ℕ) (g : m.primeFactors → ℕ)
    (h : (p : ℤ) ∣ (-1) ^ k * (2 ^ k' * ∏ q : m.primeFactors, ((q : ℕ) : ℤ) ^ g q)) :
    p ∣ 2 * (2 * m) := by
  have hpz := Nat.prime_iff_prime_int.1 hp
  rcases hpz.dvd_or_dvd h with h | h
  · exact absurd h (not_dvd_neg_one_pow hp _)
  rcases hpz.dvd_or_dvd h with h | h
  · have h2 := hpz.dvd_of_dvd_pow h
    have : p ∣ 2 := by exact_mod_cast h2
    exact this.mul_right _
  · exact ((prime_dvd_prod hp _ h).mul_left 2).mul_left 2

lemma supp_aE (X : IdxE m.primeFactors → ZMod 2) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ aE X → p ∣ 2 * (2 * m) :=
  fun _ hp h => supp_two_pow_prod hp _ _ _ h

lemma supp_bE (X : IdxE m.primeFactors → ZMod 2) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ bE X → p ∣ 2 * (2 * m) :=
  fun _ hp h => supp_two_pow_prod hp _ _ _ h

lemma sign_trueE (X : IdxE m.primeFactors → ZMod 2) :
    (decide (0 < aE X) == decide (0 < bE X)) = true := by
  have h1 : 0 < aE X ↔ 0 < ((-1 : ℤ)) ^ (xsE X).val :=
    pos_iff_neg_one_pow (mul_pos (pow_pos (by norm_num) _) (prod_pos _))
  have h2 : 0 < bE X ↔ 0 < ((-1 : ℤ)) ^ (xsE X).val :=
    pos_iff_neg_one_pow (mul_pos (pow_pos (by norm_num) _) (prod_pos _))
  simp [h1, h2]

variable (hm : Squarefree m) (hodd : Odd m)
include hm hodd

/-- **`ΦE X ∈ Sel⁽²⁾(E_{2m})` iff `SME m X = 0`.** -/
theorem mem_selE_iff (X : IdxE m.primeFactors → ZMod 2) :
    ΦE X ∈ SelE hm hodd ↔ SME m *ᵥ X = 0 := by
  have hN0 : 2 * m ≠ 0 := by obtain ⟨k, hk⟩ := hodd; omega
  have hm0 : m ≠ 0 := by obtain ⟨k, hk⟩ := hodd; omega
  unfold ΦE
  rw [mem_selmer2_iff_selTestE (sqfree_N hm hodd) even_N (aE_ne_zero X) (bE_ne_zero X)
    (supp_aE X) (supp_bE X), ← raw_iffE hodd]
  unfold selTestE
  rw [sign_trueE, Bool.true_and, Bool.and_eq_true, List.all_eq_true, twoTestE_iff hodd hm]
  apply and_congr _ Iff.rfl
  constructor
  · intro h p
    have hp2 := odd_of_mem hodd p
    have hpl : (p : ℕ) ∈ (2 * m).primeFactorsList := by
      rw [Nat.mem_primeFactorsList hN0]
      exact ⟨Fact.out, (Nat.dvd_of_mem_primeFactors p.2).mul_left 2⟩
    have h' := h p hpl
    simp only [Bool.or_eq_true, beq_iff_eq, hp2, false_or] at h'
    exact (torsTestE_iff hodd p hm X).1 h'
  · intro h p hp
    rw [Nat.mem_primeFactorsList hN0] at hp
    by_cases hp2 : p = 2
    · simp [hp2]
    simp only [Bool.or_eq_true, beq_iff_eq, hp2, false_or]
    have hpm : p ∣ m := by
      rcases (Nat.Prime.dvd_mul hp.1).1 hp.2 with h' | h'
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_two).1 h') hp2
      · exact h'
    have hp' : p ∈ m.primeFactors := Nat.mem_primeFactors.2 ⟨hp.1, hpm, hm0⟩
    exact (torsTestE_iff hodd ⟨p, hp'⟩ hm X).2 (h ⟨p, hp'⟩)

end Sel

/-! ### Injectivity and surjectivity -/

section Count

variable (hm : Squarefree m) (hodd : Odd m)
include hm hodd

lemma sqfree_aE (X : IdxE m.primeFactors → ZMod 2) : Squarefree (aE X) := by
  refine (MonskyCount.sqfree_int_two_mul hm hodd).squarefree_of_dvd ?_
  unfold aE
  rw [(isUnit_neg_one.pow _).mul_left_dvd]
  push_cast
  refine mul_dvd_mul ?_ (MonskyCount.prod_dvd_n hm hodd _)
  have : (sE X).val ≤ 1 := Nat.lt_succ_iff.1 (ZMod.val_lt (sE X))
  calc (2 : ℤ) ^ (sE X).val ∣ 2 ^ 1 := pow_dvd_pow _ this
    _ = 2 := pow_one _

lemma sqfree_bE (X : IdxE m.primeFactors → ZMod 2) : Squarefree (bE X) := by
  refine (MonskyCount.sqfree_int_two_mul hm hodd).squarefree_of_dvd ?_
  unfold bE
  rw [(isUnit_neg_one.pow _).mul_left_dvd]
  push_cast
  refine mul_dvd_mul ?_ (MonskyCount.prod_dvd_n hm hodd _)
  have : (tE X).val ≤ 1 := Nat.lt_succ_iff.1 (ZMod.val_lt (tE X))
  calc (2 : ℤ) ^ (tE X).val ∣ 2 ^ 1 := pow_dvd_pow _ this
    _ = 2 := pow_one _

omit hm in
lemma eq_of_aE_bE {X X' : IdxE m.primeFactors → ZMod 2} (ha : aE X = aE X') (hb : bE X = bE X') :
    X = X' := by
  have hv : ∀ q, vE X q = vE X' q := fun q => by
    have := congrArg (fun z => (kap (q : ℕ) z).1) ha
    simpa [kp_aE hodd q] using this
  have hu : ∀ q, uE X q = uE X' q := fun q => by
    have := congrArg (fun z => (kap (q : ℕ) z).1) hb
    simpa [kp_bE hodd q] using this
  have hs : sE X = sE X' := by
    have := congrArg (fun z => (kap2 z).1) ha
    simpa [k2_aE hodd] using this
  have ht : tE X = tE X' := by
    have := congrArg (fun z => (kap2 z).1) hb
    simpa [k2_bE hodd] using this
  have hxs : xsE X = xsE X' := by
    have := congrArg (fun z => (kap2 z).2.1) ha
    simp only [k2_aE hodd, hv] at this
    exact add_right_cancel this
  have hw : wE X = wE X' := by
    unfold xsE at hxs
    simp only [hu] at hxs
    exact add_right_cancel hxs
  funext i
  rcases i with (q | q) | k
  · exact hu q
  · exact hv q
  · fin_cases k
    · exact ht
    · exact hs
    · exact hw

theorem ΦE_injective : Function.Injective (ΦE (m := m)) := by
  intro X X' h
  unfold ΦE at h
  rw [Prod.mk.injEq, Additive.ofMul.injective.eq_iff, Additive.ofMul.injective.eq_iff] at h
  exact eq_of_aE_bE hodd (SqfreeInj.eq_of_sqClass_eq (sqfree_aE hm hodd X) (sqfree_aE hm hodd X') h.1)
    (SqfreeInj.eq_of_sqClass_eq (sqfree_bE hm hodd X) (sqfree_bE hm hodd X') h.2)

omit hm hodd in
/-- The vector attached to `(a, b)`. -/
def mkXE (m : ℕ) (a b : ℤ) : IdxE m.primeFactors → ZMod 2
  | .inl (.inl q) => if (q : ℕ) ∣ b.natAbs then 1 else 0
  | .inl (.inr q) => if (q : ℕ) ∣ a.natAbs then 1 else 0
  | .inr k => if k = 0 then (if 2 ∣ b.natAbs then 1 else 0) else
      if k = 1 then (if 2 ∣ a.natAbs then 1 else 0) else
      (if a < 0 then 1 else 0) + ∑ q : m.primeFactors, eP q * (if (q : ℕ) ∣ b.natAbs then 1 else 0)

omit hm hodd in
lemma xsE_mkXE (a b : ℤ) : xsE (mkXE m a b) = if a < 0 then 1 else 0 := by
  unfold xsE
  simp only [mkXE, wE, uE]
  have h20 : ¬ (2 : Fin 3) = 0 := by decide
  have h21 : ¬ (2 : Fin 3) = 1 := by decide
  simp only [h20, h21, ite_false, add_assoc]
  generalize (∑ q : m.primeFactors, eP q * (if (q : ℕ) ∣ b.natAbs then (1 : ZMod 2) else 0)) = s
  rw [zmod2_add_self, add_zero]

lemma exists_XE {a b : ℤ} (ha : a.natAbs ∣ 2 * m) (hb : b.natAbs ∣ 2 * m)
    (hs : (decide (0 < a) == decide (0 < b)) = true) :
    aE (mkXE m a b) = a ∧ bE (mkXE m a b) = b := by
  have hN0 : 2 * m ≠ 0 := by obtain ⟨k, hk⟩ := hodd; omega
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha; exact hN0 (by omega)
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb; exact hN0 (by omega)
  have hsab : (a < 0 ↔ b < 0) := by
    simp only [beq_iff_eq, decide_eq_decide] at hs
    constructor
    · intro h; by_contra h'; exact (not_lt.2 h.le) (hs.2 (lt_of_le_of_ne (not_lt.1 h') (Ne.symm hb0)))
    · intro h; by_contra h'; exact (not_lt.2 h.le) (hs.1 (lt_of_le_of_ne (not_lt.1 h') (Ne.symm ha0)))
  have h10 : ¬ (1 : Fin 3) = 0 := by decide
  constructor
  · unfold aE
    rw [xsE_mkXE]
    simp only [sE, vE, mkXE, h10, ite_false, ite_true]
    rw [← MonskyCount.rep_even hm hodd ha]
    exact (MonskyCount.sign_rep ha0).symm
  · unfold bE
    rw [xsE_mkXE]
    simp only [uE, tE, mkXE, ite_true]
    rw [← MonskyCount.rep_even hm hodd hb]
    rw [show (if a < 0 then (1 : ZMod 2) else 0) = (if b < 0 then (1 : ZMod 2) else 0) by
      simp only [hsab]]
    exact (MonskyCount.sign_rep hb0).symm

theorem surjE {d : Additive (SqClass ℚ) × Additive (SqClass ℚ)} (hd : d ∈ SelE hm hodd) :
    ∃ X : IdxE m.primeFactors → ZMod 2, ΦE X = d := by
  have hN0 : 2 * m ≠ 0 := by obtain ⟨k, hk⟩ := hodd; omega
  obtain ⟨a, b, ha, hb, rfl⟩ := SelTestEven.selmer2_subset (sqfree_N hm hodd) even_N d hd
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha; exact hN0 (by omega)
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb; exact hN0 (by omega)
  have hsupp : ∀ z : ℤ, z.natAbs ∣ 2 * m → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ z → p ∣ 2 * (2 * m) :=
    fun z hz p _ hpz => ((Int.natAbs_dvd_natAbs.2 hpz).trans (by simpa using hz)).mul_left 2
  have hsel := (mem_selmer2_iff_selTestE (sqfree_N hm hodd) even_N ha0 hb0 (hsupp a ha)
    (hsupp b hb)).1 hd
  unfold selTestE at hsel
  simp only [Bool.and_eq_true] at hsel
  obtain ⟨h1, h1'⟩ := exists_XE hm hodd ha hb hsel.1.1
  exact ⟨mkXE m a b, by unfold ΦE; rw [h1, h1']⟩

/-- `ker SME m ≃ Sel⁽²⁾(E_{2m})`. -/
noncomputable def radEquivE : AltRank.rad (bil (SME m)) ≃ SelE hm hodd :=
  Equiv.ofBijective
    (fun X => ⟨ΦE X.1, (mem_selE_iff hm hodd X.1).2
      ((mem_rad_iff (SE_symm _ _ _ _ _) X.1).1 X.2)⟩)
    ⟨fun X Y h => Subtype.ext (ΦE_injective hm hodd (congrArg Subtype.val h)),
      fun d => by
        obtain ⟨X, hX⟩ := surjE hm hodd d.2
        refine ⟨⟨X, (mem_rad_iff (SE_symm _ _ _ _ _) X).2
          ((mem_selE_iff hm hodd X).1 (hX ▸ d.2))⟩, ?_⟩
        exact Subtype.ext hX⟩

/-- **`#Sel⁽²⁾(E_{2m}) = 2^d`, `d = dim ker SME m`.** -/
theorem card_selmer2E :
    Nat.card (SelE hm hodd) = 2 ^ finrank (ZMod 2) (AltRank.rad (bil (SME m))) := by
  rw [← Nat.card_congr (radEquivE hm hodd), Module.natCard_eq_pow_finrank (K := ZMod 2),
    Nat.card_zmod]

lemma ν_iff : νn m = 0 ↔ m % 4 = 1 := by
  rw [← (c4_c8_m hodd hm).1]
  unfold c4 g4
  have h8 : (m : ℤ) % 8 = ((m % 8 : ℕ) : ℤ) := by push_cast; rfl
  rw [h8]
  have : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by obtain ⟨k, hk⟩ := hodd; omega
  rcases this with h | h | h | h <;> rw [h] <;> simp <;> omega

/-- **Parity of `dim Sel⁽²⁾(E_{2m})`**: even iff `m ≡ 1 (mod 4)`. -/
theorem even_dimE_iff :
    Even (finrank (ZMod 2) (AltRank.rad (bil (SME m)))) ↔ m % 4 = 1 := by
  unfold SME
  rw [even_finrank_rad_iff (μ := νn m) (ψ := φn m) rfl rfl AP_row_sum, ν_iff hm hodd]

end Count

end BsdB.MonskyEven
