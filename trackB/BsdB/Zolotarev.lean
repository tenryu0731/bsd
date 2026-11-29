import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Zolotarev の補題（B166 の det ρ = χ_{p*} の組合せ部分）

奇素数 `p` と `a ∈ (ZMod p)ˣ` について、`x ↦ a x` の `ZMod p` 上の置換の符号は
Legendre 記号 `(a/p)` に等しい。

B166（点の p 等分体の根数）では、`p²` 点への置換表現の行列式が
`(det/p)` で与えられることを使う。その 1 次元の場合がこの補題である。
-/

namespace BsdB.Zolotarev

open Equiv Equiv.Perm

variable {p : ℕ} [Fact p.Prime]

/-- 単数 `u` 倍の置換。 -/
abbrev mulPerm : (ZMod p)ˣ →* Perm (ZMod p) := MulAction.toPermHom (ZMod p)ˣ (ZMod p)

/-- 符号の準同型。 -/
noncomputable abbrev signHom : (ZMod p)ˣ →* ℤˣ := Perm.sign.comp mulPerm

lemma mulPerm_apply (u : (ZMod p)ˣ) (x : ZMod p) : mulPerm u x = (u : ZMod p) * x := rfl

/-- 生成元の倍は `p - 1` 次の巡回置換で、符号は `-1`。 -/
lemma signHom_generator (hp : p ≠ 2) (g : (ZMod p)ˣ)
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) : signHom g = -1 := by
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  have hp2 : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm hp)
  have hg1 : g ≠ 1 := by
    intro h
    have : ∀ x : (ZMod p)ˣ, x = 1 := by
      intro x
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
      rw [← hk, h, one_zpow]
    have h1 : Fintype.card (ZMod p)ˣ ≤ 1 :=
      Fintype.card_le_one_iff.mpr (fun a b => by rw [this a, this b])
    omega
  have hfix : ∀ y : ZMod p, mulPerm g y ≠ y ↔ y ≠ 0 := by
    intro y
    rw [mulPerm_apply]
    constructor
    · intro h hy; exact h (by rw [hy, mul_zero])
    · intro hy h
      apply hg1
      have : ((g : ZMod p) - 1) * y = 0 := by rw [sub_mul, h, one_mul, sub_self]
      rcases mul_eq_zero.mp this with h' | h'
      · exact Units.ext (by simpa [sub_eq_zero] using h')
      · exact absurd h' hy
  have hcyc : IsCycle (mulPerm g) := by
    refine ⟨1, (hfix 1).mpr one_ne_zero, fun y hy => ?_⟩
    have hy0 : y ≠ 0 := (hfix y).mp hy
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 y hy0))
    refine ⟨k, ?_⟩
    rw [← map_zpow, mulPerm_apply, hk, Units.val_mk0, mul_one]
  have hsupp : (mulPerm g).support = Finset.univ.erase 0 := by
    ext y
    rw [mem_support, Finset.mem_erase, hfix]
    simp
  have hcardsupp : (mulPerm g).support.card = p - 1 := by
    rw [hsupp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  change Perm.sign (mulPerm g) = -1
  rw [hcyc.sign, hcardsupp]
  have : Even (p - 1) := by
    rcases (Fact.out : p.Prime).eq_two_or_odd' with h | h
    · exact absurd h hp
    · obtain ⟨m, hm⟩ := h; exact ⟨m, by omega⟩
  rw [this.neg_one_pow]

/-- 生成元は平方でない。 -/
lemma not_isSquare_generator (hp : p ≠ 2) (g : (ZMod p)ˣ)
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) : ¬ IsSquare (g : ZMod p) := by
  rintro ⟨b, hb⟩
  have hp2 : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm hp)
  have hb0 : b ≠ 0 := by
    intro h; rw [h, mul_zero] at hb; exact g.ne_zero hb
  set B : (ZMod p)ˣ := Units.mk0 b hb0
  have hgB : g = B ^ 2 := Units.ext (by simp [B, hb, pow_two])
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units p]
  have hodd : Odd p := (Fact.out : p.Prime).eq_two_or_odd'.resolve_left hp
  obtain ⟨m, hm⟩ := hodd
  have hpow : g ^ m = 1 := by
    rw [hgB, ← pow_mul]
    have : 2 * m = p - 1 := by omega
    rw [this, ZMod.units_pow_card_sub_one_eq_one]
  have hdvd := orderOf_dvd_of_pow_eq_one hpow
  rw [hord] at hdvd
  have hm0 : 0 < m := by omega
  have := Nat.le_of_dvd hm0 hdvd
  omega

/-- **Zolotarev の補題**：`x ↦ u x` の符号は `u` の平方剰余指標の値。 -/
theorem sign_mulPerm (hp : p ≠ 2) (u : (ZMod p)ˣ) :
    ((Perm.sign (mulPerm u) : ℤˣ) : ℤ) = quadraticChar (ZMod p) u := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
  have hs : Perm.sign (mulPerm g) = -1 := signHom_generator hp g hg
  have hq : quadraticChar (ZMod p) (g : ZMod p) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr (not_isSquare_generator hp g hg)
  have hU : (quadraticChar (ZMod p)).toUnitHom g = -1 :=
    Units.ext (by rw [MulChar.coe_toUnitHom, hq]; rfl)
  rw [← hk, map_zpow, map_zpow, hs, ← MulChar.coe_toUnitHom, map_zpow, hU]

/-- Legendre 記号での形。 -/
theorem sign_mul_eq_legendreSym (hp : p ≠ 2) (a : ℤ) (ha : (a : ZMod p) ≠ 0) :
    ((Perm.sign (mulPerm (Units.mk0 (a : ZMod p) ha)) : ℤˣ) : ℤ) = legendreSym p a := by
  rw [sign_mulPerm hp, Units.val_mk0]
  rfl

end BsdB.Zolotarev

/-! ## 2 次元版：`v ↦ M v` の `(ZMod p)²` 上の符号は `(det M / p)` -/

namespace BsdB.Zolotarev2

open Equiv Equiv.Perm Matrix

variable {p : ℕ} [Fact p.Prime]

/-- 可逆行列による `ZMod p` 値ベクトルの置換。 -/
noncomputable def matPerm (M : Matrix (Fin 2) (Fin 2) (ZMod p)) (h : M.det ≠ 0) :
    Perm (Fin 2 → ZMod p) where
  toFun v := M *ᵥ v
  invFun v := M⁻¹ *ᵥ v
  left_inv v := by
    simp [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h)]
  right_inv v := by
    simp [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h)]

lemma matPerm_apply (M) (h : M.det ≠ (0 : ZMod p)) (v) : matPerm M h v = M *ᵥ v := rfl

lemma matPerm_mul (A B : Matrix (Fin 2) (Fin 2) (ZMod p)) (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (hAB : (A * B).det ≠ 0) : matPerm (A * B) hAB = matPerm A hA * matPerm B hB := by
  ext v i
  simp [matPerm_apply, mulVec_mulVec]

lemma matPerm_one (h : (1 : Matrix (Fin 2) (Fin 2) (ZMod p)).det ≠ 0) : matPerm 1 h = 1 := by
  ext v i; simp [matPerm_apply]

/-- 奇素数 `p` で、`σ ^ p = 1` なら符号は 1。 -/
lemma sign_eq_one_of_pow (hp : p ≠ 2) {α : Type*} [DecidableEq α] [Fintype α] (σ : Perm α)
    (hσ : σ ^ p = 1) : Perm.sign σ = 1 := by
  have h1 : Perm.sign σ ^ p = 1 := by rw [← map_pow, hσ, map_one]
  obtain ⟨m, hm⟩ := (Fact.out : p.Prime).eq_two_or_odd'.resolve_left hp
  rw [hm, pow_succ, pow_mul, Int.units_sq, one_pow, one_mul] at h1
  exact h1

lemma transvection_pow (i j : Fin 2) (hij : i ≠ j) (c : ZMod p) (k : ℕ) :
    transvection i j c ^ k = transvection i j ((k : ZMod p) * c) := by
  induction k with
  | zero => simp [transvection_zero]
  | succ k ih =>
    rw [pow_succ, ih, transvection_mul_transvection_same i j hij]
    congr 1; push_cast; ring

lemma matPerm_pow_apply (M : Matrix (Fin 2) (Fin 2) (ZMod p)) (h : M.det ≠ 0) (k : ℕ)
    (v : Fin 2 → ZMod p) : (matPerm M h ^ k) v = (M ^ k) *ᵥ v := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Perm.mul_apply, ih, matPerm_apply, mulVec_mulVec, ← pow_succ]

lemma units_pow_odd (hp : p ≠ 2) (u : ℤˣ) : u ^ p = u := by
  obtain ⟨m, hm⟩ := (Fact.out : p.Prime).eq_two_or_odd'.resolve_left hp
  rw [hm, pow_succ, pow_mul, Int.units_sq, one_pow, one_mul]

lemma sign_transvection (hp : p ≠ 2) (t : TransvectionStruct (Fin 2) (ZMod p))
    (h : t.toMatrix.det ≠ 0) : Perm.sign (matPerm t.toMatrix h) = 1 := by
  apply sign_eq_one_of_pow hp
  have hp1 : t.toMatrix ^ p = 1 := by
    rw [TransvectionStruct.toMatrix, transvection_pow _ _ t.hij, ZMod.natCast_self, zero_mul,
      transvection_zero]
  ext v i
  rw [matPerm_pow_apply, hp1, one_mulVec]
  rfl

open BsdB.Zolotarev in
/-- `diag(a, 1)` の符号。 -/
lemma sign_diag_left (hp : p ≠ 2) (a : (ZMod p)ˣ)
    (h : (diagonal ![(a : ZMod p), 1]).det ≠ 0) :
    ((Perm.sign (matPerm (diagonal ![(a : ZMod p), 1]) h) : ℤˣ) : ℤ) =
      quadraticChar (ZMod p) a := by
  let e : (Fin 2 → ZMod p) ≃ ZMod p × ZMod p := piFinTwoEquiv _
  let Q : Perm (ZMod p × ZMod p) := Equiv.prodCongrLeft (fun _ => mulPerm a)
  have hQ : matPerm (diagonal ![(a : ZMod p), 1]) h = (e.trans Q).trans e.symm := by
    ext v i
    fin_cases i <;> simp [matPerm_apply, e, Q, mulVec, dotProduct, Fin.sum_univ_two,
      diagonal, mulPerm_apply, Units.smul_def]
  have hs : Perm.sign (matPerm (diagonal ![(a : ZMod p), 1]) h) = Perm.sign Q := by
    rw [hQ]; exact sign_symm_trans_trans Q e.symm
  rw [hs, sign_prodCongrLeft, Finset.prod_const, Finset.card_univ, ZMod.card, units_pow_odd hp]
  exact sign_mulPerm hp a

open BsdB.Zolotarev in
/-- `diag(1, a)` の符号。 -/
lemma sign_diag_right (hp : p ≠ 2) (a : (ZMod p)ˣ)
    (h : (diagonal ![1, (a : ZMod p)]).det ≠ 0) :
    ((Perm.sign (matPerm (diagonal ![1, (a : ZMod p)]) h) : ℤˣ) : ℤ) =
      quadraticChar (ZMod p) a := by
  let e : (Fin 2 → ZMod p) ≃ ZMod p × ZMod p := piFinTwoEquiv _
  let Q : Perm (ZMod p × ZMod p) := Equiv.prodCongrRight (fun _ => mulPerm a)
  have hQ : matPerm (diagonal ![1, (a : ZMod p)]) h = (e.trans Q).trans e.symm := by
    ext v i
    fin_cases i <;> simp [matPerm_apply, e, Q, mulVec, dotProduct, Fin.sum_univ_two,
      diagonal, mulPerm_apply, Units.smul_def]
  have hs : Perm.sign (matPerm (diagonal ![1, (a : ZMod p)]) h) = Perm.sign Q := by
    rw [hQ]; exact sign_symm_trans_trans Q e.symm
  rw [hs, sign_prodCongrRight, Finset.prod_const, Finset.card_univ, ZMod.card, units_pow_odd hp]
  exact sign_mulPerm hp a

/-- **2 次元の Zolotarev**：`v ↦ M v` の符号は `det M` の平方剰余指標の値。 -/
theorem sign_matPerm (hp : p ≠ 2) (M : Matrix (Fin 2) (Fin 2) (ZMod p)) (h : M.det ≠ 0) :
    ((Perm.sign (matPerm M h) : ℤˣ) : ℤ) = quadraticChar (ZMod p) M.det := by
  refine diagonal_transvection_induction_of_det_ne_zero
    (fun N => ∀ hN : N.det ≠ 0,
      ((Perm.sign (matPerm N hN) : ℤˣ) : ℤ) = quadraticChar (ZMod p) N.det) M h ?_ ?_ ?_ h
  · intro D hD hD'
    have h0 : D 0 ≠ 0 := by
      intro h0; apply hD; simp [det_diagonal, Fin.prod_univ_two, h0]
    have h1 : D 1 ≠ 0 := by
      intro h1; apply hD; simp [det_diagonal, Fin.prod_univ_two, h1]
    have hsplit : diagonal D = diagonal ![D 0, 1] * diagonal ![1, D 1] := by
      rw [diagonal_mul_diagonal]; congr 1; ext i; fin_cases i <;> simp
    have hA : (diagonal ![D 0, 1]).det ≠ 0 := by
      simp [det_diagonal, Fin.prod_univ_two, h0]
    have hB : (diagonal ![1, D 1]).det ≠ 0 := by
      simp [det_diagonal, Fin.prod_univ_two, h1]
    have hm : matPerm (diagonal D) hD' = matPerm _ hA * matPerm _ hB := by
      have := matPerm_mul _ _ hA hB (by rw [← hsplit]; exact hD')
      rw [← this]; congr 1
    rw [hm, map_mul, Units.val_mul]
    have e0 := sign_diag_left hp (Units.mk0 (D 0) h0) (by simpa using hA)
    have e1 := sign_diag_right hp (Units.mk0 (D 1) h1) (by simpa using hB)
    simp only [Units.val_mk0] at e0 e1
    rw [e0, e1, ← map_mul, det_diagonal, Fin.prod_univ_two]
  · intro t ht
    rw [sign_transvection hp t ht, TransvectionStruct.det, map_one]
    rfl
  · intro A B hA hB HA HB hAB
    rw [matPerm_mul A B hA hB hAB, map_mul, Units.val_mul, HA hA, HB hB, det_mul, map_mul]

/-- 平行移動 `v ↦ v + b` の符号は 1（位数 `p` が奇数）。 -/
lemma sign_addRight (hp : p ≠ 2) (b : Fin 2 → ZMod p) : Perm.sign (Equiv.addRight b) = 1 := by
  apply sign_eq_one_of_pow hp
  ext v i
  have : ∀ k : ℕ, ((Equiv.addRight b) ^ k) v = v + k • b := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Perm.mul_apply, ih, succ_nsmul]; simp [add_assoc]
  rw [this]
  simp

/-- **アフィン版**（B166 の `det ρ = χ_{p*}`）：`v ↦ M v + b` の `(ZMod p)²` 上の符号は
`(det M / p)`。 -/
theorem sign_affine (hp : p ≠ 2) (M : Matrix (Fin 2) (Fin 2) (ZMod p)) (h : M.det ≠ 0)
    (b : Fin 2 → ZMod p) :
    ((Perm.sign (Equiv.addRight b * matPerm M h) : ℤˣ) : ℤ) = quadraticChar (ZMod p) M.det := by
  rw [map_mul, sign_addRight hp, one_mul, sign_matPerm hp]

end BsdB.Zolotarev2
