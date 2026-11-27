import BSDTrackA.EigenTwist
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Chinese remainder theorem for 2D discrete Fourier transforms; the Jacobi twist weight

* `dftN_crt`: for coprime `A, B` and `F(x) = f(x mod A) g(x mod B)` on `(ZMod (AB))²`,
  `F̂(y) = f̂(u y) ĝ(v y)` where `u B + v A = 1`.
* `dftN_jw`: for odd squarefree `n`, the weight `x ↦ J(x₁² + x₂² | n)` (Jacobi symbol) satisfies
  `ĵw = n · jw`.
-/

open Finset Complex

namespace BSDTrackA.TwistCRT

/-- 2D DFT on `ZMod N` with the standard character `e(z/N)`. -/
noncomputable def dftN (N : ℕ) [NeZero N] (f : ZMod N × ZMod N → ℂ) (y : ZMod N × ZMod N) : ℂ :=
  ∑ x, f x * ZMod.stdAddChar (x.1 * y.1 + x.2 * y.2)

variable {A B : ℕ} [NeZero A] [NeZero B]

/-- Reduction maps. -/
noncomputable def cA : ZMod (A * B) →+* ZMod A := ZMod.castHom (dvd_mul_right A B) _
noncomputable def cB : ZMod (A * B) →+* ZMod B := ZMod.castHom (dvd_mul_left B A) _

lemma cA_apply (z : ZMod (A * B)) : cA z = ((z.val : ℕ) : ZMod A) := by
  rw [cA, ZMod.castHom_apply, ZMod.cast_eq_val]

lemma cB_apply (z : ZMod (A * B)) : cB z = ((z.val : ℕ) : ZMod B) := by
  rw [cB, ZMod.castHom_apply, ZMod.cast_eq_val]

lemma crt_bij (h : A.Coprime B) :
    Function.Bijective (fun z : ZMod (A * B) ↦ (cA z, cB z)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun z z' hz ↦ ?_, by simp [ZMod.card]⟩
  simp only [Prod.mk.injEq, cA_apply, cB_apply, ZMod.natCast_eq_natCast_iff] at hz
  rw [← ZMod.natCast_zmod_val z, ← ZMod.natCast_zmod_val z', ZMod.natCast_eq_natCast_iff]
  exact (Nat.modEq_and_modEq_iff_modEq_mul h).1 hz

lemma stdAddChar_intCast (N : ℕ) [NeZero N] (j : ℤ) :
    ZMod.stdAddChar (j : ZMod N) = cexp (2 * Real.pi * I * j / N) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_intCast]

lemma char_split {u v : ℤ} (huv : u * B + v * A = 1) (z : ZMod (A * B)) :
    ZMod.stdAddChar z =
      ZMod.stdAddChar ((u : ZMod A) * cA z) * ZMod.stdAddChar ((v : ZMod B) * cB z) := by
  have hz : z = (((z.val : ℕ) : ℤ) : ZMod (A * B)) := by simp
  rw [cA_apply, cB_apply]
  rw [show (u : ZMod A) * ((z.val : ℕ) : ZMod A) = ((u * (z.val : ℤ) : ℤ) : ZMod A) by push_cast; ring,
    show (v : ZMod B) * ((z.val : ℕ) : ZMod B) = ((v * (z.val : ℤ) : ℤ) : ZMod B) by push_cast; ring]
  conv_lhs => rw [hz]
  rw [stdAddChar_intCast, stdAddChar_intCast, stdAddChar_intCast, ← Complex.exp_add]
  have hA : (A : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne A
  have hB : (B : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne B
  have huv' : (u : ℂ) * B + v * A = 1 := by exact_mod_cast huv
  congr 1
  push_cast
  field_simp
  linear_combination -(z.val : ℂ) * huv'

/-- **CRT factorisation of the 2D DFT.** -/
theorem dftN_crt (h : A.Coprime B) {u v : ℤ} (huv : u * B + v * A = 1)
    (f : ZMod A × ZMod A → ℂ) (g : ZMod B × ZMod B → ℂ) (y : ZMod (A * B) × ZMod (A * B)) :
    dftN (A * B) (fun x ↦ f (cA x.1, cA x.2) * g (cB x.1, cB x.2)) y =
      dftN A f ((u : ZMod A) * cA y.1, (u : ZMod A) * cA y.2) *
        dftN B g ((v : ZMod B) * cB y.1, (v : ZMod B) * cB y.2) := by
  set e : ZMod (A * B) ≃ ZMod A × ZMod B := Equiv.ofBijective _ (crt_bij h)
  let E : ZMod (A * B) × ZMod (A * B) ≃ (ZMod A × ZMod A) × (ZMod B × ZMod B) :=
    (e.prodCongr e).trans (Equiv.prodProdProdComm _ _ _ _)
  unfold dftN
  rw [sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv E _ _ fun x ↦ ?_
  simp only [E, e, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.ofBijective_apply,
    Equiv.prodProdProdComm_apply]
  rw [char_split huv]
  simp only [map_add, map_mul]
  ring_nf

/-! ## The Jacobi twist weight -/

/-- `jw n x = J(x₁² + x₂² | n)`. -/
noncomputable def jw (n : ℕ) [NeZero n] (x : ZMod n × ZMod n) : ℂ :=
  (jacobiSym ((x.1 ^ 2 + x.2 ^ 2 : ZMod n).val : ℤ) n : ℂ)

lemma J_val {n : ℕ} [NeZero n] (w : ZMod n) (k : ℤ) (hk : (k : ZMod n) = w) :
    jacobiSym (w.val : ℤ) n = jacobiSym k n := by
  apply jacobiSym.mod_left'
  rw [← ZMod.intCast_eq_intCast_iff', hk]
  simp

omit [NeZero A] [NeZero B] in
lemma jw_mul [NeZero A] [NeZero B] (x : ZMod (A * B) × ZMod (A * B)) :
    jw (A * B) x = jw A (cA x.1, cA x.2) * jw B (cB x.1, cB x.2) := by
  simp only [jw]
  rw [jacobiSym.mul_right, Int.cast_mul,
    J_val (n := A) _ ((x.1 ^ 2 + x.2 ^ 2 : ZMod (A * B)).val : ℤ) (by
      push_cast; rw [← cA_apply]; simp),
    J_val (n := B) _ ((x.1 ^ 2 + x.2 ^ 2 : ZMod (A * B)).val : ℤ) (by
      push_cast; rw [← cB_apply]; simp)]

lemma jw_scale {n : ℕ} [NeZero n] {u : ℤ} (hu : u.gcd n = 1) (y : ZMod n × ZMod n) :
    jw n ((u : ZMod n) * y.1, (u : ZMod n) * y.2) = jw n y := by
  simp only [jw]
  rw [J_val _ (u ^ 2 * ((y.1 ^ 2 + y.2 ^ 2 : ZMod n).val : ℤ)) (by push_cast; simp; ring),
    jacobiSym.mul_left, jacobiSym.sq_one' hu, one_mul]

lemma jw_prime (p : ℕ) [Fact p.Prime] (x : ZMod p × ZMod p) : jw p x = EigenTwist.ftw x := by
  simp only [jw, EigenTwist.ftw]
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym]
  simp

/-- **For odd squarefree `n`, `J(x₁² + x₂² | n)` is a 2D Fourier eigenvector with eigenvalue
`n`.** -/
theorem dftN_jw : ∀ n : ℕ, Squarefree n → Odd n →
    ∀ (_ : NeZero n) (y : ZMod n × ZMod n), dftN n (jw n) y = n * jw n y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hsq hodd _ y
  by_cases h1 : n = 1
  · subst h1
    have hy : y = 0 := Subsingleton.elim _ _
    simp [dftN, jw, Fintype.sum_subsingleton _ (0 : ZMod 1 × ZMod 1), hy]
  obtain ⟨p, hp, m, rfl⟩ : ∃ p, p.Prime ∧ p ∣ n := ⟨n.minFac, Nat.minFac_prime h1, n.minFac_dvd⟩
  have : Fact p.Prime := ⟨hp⟩
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  have : NeZero m := ⟨hm0⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcop : p.Coprime m := by
    rw [hp.coprime_iff_not_dvd]
    rintro ⟨k, rfl⟩
    exact hp.one_lt.ne' (Nat.isUnit_iff.1 (hsq p ⟨k, by ring⟩))
  have hp2 : p ≠ 2 := by
    rintro rfl; exact (Nat.not_even_iff_odd.2 hodd) (even_two_mul m)
  have hmlt : m < p * m := lt_mul_left (Nat.pos_of_ne_zero hm0) hp.one_lt
  have ihm := ih m hmlt (hsq.of_mul_right) (Nat.Odd.of_mul_right hodd) inferInstance
  -- Bezout
  set u : ℤ := Nat.gcdB p m
  set v : ℤ := Nat.gcdA p m
  have huv : u * m + v * p = 1 := by
    have := Nat.gcd_eq_gcd_ab p m
    rw [hcop.gcd_eq_one] at this
    push_cast at this; linarith
  have hu : u.gcd p = 1 := by
    rw [← Int.isCoprime_iff_gcd_eq_one]; exact ⟨m, v, by linarith⟩
  have hv : v.gcd m = 1 := by
    rw [← Int.isCoprime_iff_gcd_eq_one]; exact ⟨p, u, by linarith⟩
  have hfun : jw (p * m) = fun x ↦ jw p (cA x.1, cA x.2) * jw m (cB x.1, cB x.2) :=
    funext jw_mul
  rw [hfun, dftN_crt hcop huv, ihm]
  have hpr : ∀ z, dftN p (jw p) z = p * jw p z := by
    intro z
    have hf : jw p = EigenTwist.ftw := funext (jw_prime p)
    rw [hf]
    exact EigenTwist.dft_ftw hp2 (ZMod.isPrimitive_stdAddChar p) z
  dsimp only
  rw [hpr, jw_scale hu (cA y.1, cA y.2), jw_scale hv (cB y.1, cB y.2)]
  push_cast; ring

end BSDTrackA.TwistCRT
