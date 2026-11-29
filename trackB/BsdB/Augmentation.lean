import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.RingTheory.Ideal.Maps

/-!
# 群環の拡大イデアル：実係数では潰れ、整数係数では残る（B170）

Mazur–Tate 型の「拡大イデアル `I` の冪での位数」は、中心での消滅位数の代数的な影である。
- 標数 0 の体（例えば `ℝ`）上の有限群の群環では `I ^ 2 = I` となり、フィルトレーションは潰れる
  （`augIdeal_sq_eq_self`）。複素側（アルキメデス側）の Mazur–Tate 元が、有限レベルでは
  位数の情報を運べない理由である。
- `ℤ` 上では、可換群 `G` が非自明なら `I ^ 2 ≠ I`（`augIdeal_sq_ne_self`）。
  証明には `I → G` という「Fox 微分」型の写像を使う。これは `I/I² ≅ G` の片側である。
-/

namespace BsdB.Augmentation

open MonoidAlgebra

section General

variable (R : Type*) [CommRing R] (G : Type*) [Group G]

/-- 拡大写像 `R[G] → R`、`g ↦ 1`。 -/
noncomputable def aug : MonoidAlgebra R G →ₐ[R] R := MonoidAlgebra.lift R R G 1

/-- 拡大イデアル。 -/
noncomputable def augIdeal : Ideal (MonoidAlgebra R G) := RingHom.ker (aug R G)

variable {R G}

@[simp] lemma aug_single (g : G) (a : R) : aug R G (single g a) = a := by
  simp [aug, MonoidAlgebra.lift_single]

lemma mem_augIdeal {x : MonoidAlgebra R G} : x ∈ augIdeal R G ↔ aug R G x = 0 := by
  simp [augIdeal, RingHom.mem_ker]

end General

section Collapse

variable {K : Type*} [Field K] {G : Type*} [Group G] [Fintype G]

/-- 全ての元の和 `N = Σ g`。 -/
noncomputable def normElt (K G : Type*) [Field K] [Group G] [Fintype G] : MonoidAlgebra K G :=
  ∑ g : G, single g 1

lemma single_mul_normElt (h : G) (a : K) :
    single h a * normElt K G = a • normElt K G := by
  classical
  unfold normElt
  rw [Finset.mul_sum, Finset.smul_sum]
  simp only [MonoidAlgebra.single_mul_single, mul_one]
  rw [← Equiv.sum_comp (Equiv.mulLeft h) (fun g => (a • single g (1 : K)))]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  simp [MonoidAlgebra.smul_single]

lemma mul_normElt (x : MonoidAlgebra K G) : x * normElt K G = aug K G x • normElt K G := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, hx, hy, map_add, add_smul]
  | single g a => rw [single_mul_normElt, aug_single]

lemma aug_normElt : aug K G (normElt K G) = (Fintype.card G : K) := by
  simp [normElt, map_sum, Finset.card_univ]

/-- **潰れ**：`|G|` が可逆な体の上では `I ^ 2 = I`。 -/
theorem augIdeal_sq_eq_self (hG : (Fintype.card G : K) ≠ 0) :
    augIdeal K G ^ 2 = augIdeal K G := by
  refine le_antisymm (Ideal.pow_le_self two_ne_zero) (fun x hx => ?_)
  set e : MonoidAlgebra K G := (Fintype.card G : K)⁻¹ • normElt K G
  have hx0 : aug K G x = 0 := mem_augIdeal.mp hx
  have hxe : x * e = 0 := by
    simp only [e, mul_smul_comm, mul_normElt, hx0, zero_smul, smul_zero]
  have h1e : (1 - e) ∈ augIdeal K G := by
    rw [mem_augIdeal, map_sub, map_one]
    simp only [e, map_smul, aug_normElt, smul_eq_mul, inv_mul_cancel₀ hG, sub_self]
  have hxx : x * (1 - e) = x := by rw [mul_sub, mul_one, hxe, sub_zero]
  have hm := Ideal.mul_mem_mul hx h1e
  rw [hxx] at hm
  rw [show augIdeal K G ^ 2 = augIdeal K G * augIdeal K G from by rw [Submodule.pow_succ, Submodule.pow_one]]
  exact hm

end Collapse

section Integral

variable {G : Type*} [CommGroup G]

/-- Fox 微分型の写像 `ℤ[G] → G`（加法的に書く）、`n·g ↦ g^n`。 -/
noncomputable def fox : MonoidAlgebra ℤ G →+ Additive G :=
  (Finsupp.liftAddHom (fun g => zmultiplesHom (Additive G) (Additive.ofMul g))).comp
    MonoidAlgebra.coeffAddEquiv.toAddMonoidHom

@[simp] lemma fox_single (g : G) (n : ℤ) : fox (single g n) = n • Additive.ofMul g := by
  simp [fox, MonoidAlgebra.coeff_single, zmultiplesHom_apply]

/-- 微分の規則：`fox (x y) = aug x • fox y + aug y • fox x`。 -/
lemma fox_mul (x y : MonoidAlgebra ℤ G) :
    fox (x * y) = aug ℤ G x • fox y + aug ℤ G y • fox x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' hx hx' => rw [add_mul, map_add, hx, hx', map_add, map_add, add_smul, smul_add]; abel
  | single g a =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y y' hy hy' =>
      rw [mul_add, map_add, hy, hy', map_add, map_add, add_smul, smul_add]; abel
    | single h b =>
      rw [MonoidAlgebra.single_mul_single]
      simp only [fox_single, aug_single, ofMul_mul, smul_add, smul_smul]
      rw [mul_comm b a]; abel

/-- `I ^ 2` の上で `fox` は 0。 -/
lemma fox_eq_zero_of_mem_sq {z : MonoidAlgebra ℤ G} (hz : z ∈ augIdeal ℤ G ^ 2) : fox z = 0 := by
  rw [show augIdeal ℤ G ^ 2 = augIdeal ℤ G * augIdeal ℤ G from by rw [Submodule.pow_succ, Submodule.pow_one]] at hz
  refine Submodule.mul_induction_on hz (fun x hx y hy => ?_) (fun a b ha hb => ?_)
  · rw [fox_mul, mem_augIdeal.mp hx, mem_augIdeal.mp hy, zero_smul, zero_smul, add_zero]
  · rw [map_add, ha, hb, add_zero]

/-- **整数係数では残る**：非自明な可換群では `I ^ 2 ≠ I`。 -/
theorem augIdeal_sq_ne_self {g : G} (hg : g ≠ 1) : augIdeal ℤ G ^ 2 ≠ augIdeal ℤ G := by
  intro h
  have hmem : (single g 1 - single 1 1 : MonoidAlgebra ℤ G) ∈ augIdeal ℤ G := by
    rw [mem_augIdeal, map_sub, aug_single, aug_single, sub_self]
  rw [← h] at hmem
  have := fox_eq_zero_of_mem_sq hmem
  rw [map_sub, fox_single, fox_single, one_smul, one_smul, ofMul_one, sub_zero] at this
  exact hg (by simpa using this)

end Integral

end BsdB.Augmentation
