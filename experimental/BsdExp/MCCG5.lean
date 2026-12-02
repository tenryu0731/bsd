import Mathlib
import BsdExp.Conjectures
import BsdExp.MCCG

/-!
# A-46: the square form of the matrix coefficient conjecture fails for `r = 5`

Campaign A-46 (experimental zone; review `bsd-research/review/A-46-mccg-rr.md`, log `A490`–,
data `trackA/a46/`).

**Setting** (A-45, `BsdExp.MCCG`). `X` is a `5 × 5` matrix whose height `X - ℓ cᵀ` is symmetric,
so `A = X - Xᵀ = ℓ cᵀ - c ℓᵀ`; Brumer_G `[AS-37]` makes the entries of `ℓ` and `X`
`ℚ`-linearly independent.

**Construction.** For a fixed integer map `Y : Λ³ℚ⁵ → ℚ⁵` put `T_Y(A) u := Y (u ∧ A)`.
Since `A e₀ ∈ span (ℓ, c)` and `A = ℓ ∧ c`, `T_Y(A) (A e₀) = 0`, so `M5 X := T_Y(X - Xᵀ)` is
singular, and its entries are `ℤ`-combinations of the `X i j`. A compression `wᵀ M5 v ≡ 0`
with rational `w, v ≠ 0` would be a rational solution of ten bilinear equations (`Sys`), which
have no solution with `w, v ≠ 0` modulo 2, hence none over `ℚ` (2-adic descent).

**Result.** `not_mccG_five` (experimental, a no-go): a symmetric height and Brumer_G `[AS-37]`
refute the square (`r × r`) form `MCCG 5` of the matrix coefficient conjecture `[AS-36]`.
No other hypothesis is used. These are statements about matrices, not about a curve.
-/

open Matrix

namespace BsdExp.MCCG5

section Equations

variable {R : Type*} [CommRing R]

/-- Coefficient of `X 0 1` in `wᵀ M5 v`. -/
def e01 (w v : Fin 5 → R) : R :=
  w 0 * v 2 + w 1 * v 4 + w 2 * v 4 + w 3 * v 3

/-- Coefficient of `X 0 2` in `wᵀ M5 v`. -/
def e02 (w v : Fin 5 → R) : R :=
  -(w 0 * v 1) + w 0 * v 3 + w 1 * v 3 + w 2 * v 4 + w 3 * v 3 + w 4 * v 3

/-- Coefficient of `X 0 3` in `wᵀ M5 v`. -/
def e03 (w v : Fin 5 → R) : R :=
  -(w 0 * v 2) - w 1 * v 2 - w 3 * v 1 - w 3 * v 2 - w 4 * v 2 + w 4 * v 4

/-- Coefficient of `X 0 4` in `wᵀ M5 v`. -/
def e04 (w v : Fin 5 → R) : R :=
  -(w 1 * v 1) - w 2 * v 1 - w 2 * v 2 - w 4 * v 3

/-- Coefficient of `X 1 2` in `wᵀ M5 v`. -/
def e12 (w v : Fin 5 → R) : R :=
  w 0 * v 0 + w 2 * v 3 + w 4 * v 3 + w 4 * v 4

/-- Coefficient of `X 1 3` in `wᵀ M5 v`. -/
def e13 (w v : Fin 5 → R) : R :=
  w 0 * v 4 - w 2 * v 2 + w 3 * v 0 - w 4 * v 2

/-- Coefficient of `X 1 4` in `wᵀ M5 v`. -/
def e14 (w v : Fin 5 → R) : R :=
  -(w 0 * v 3) + w 1 * v 0 + w 2 * v 0 - w 4 * v 2

/-- Coefficient of `X 2 3` in `wᵀ M5 v`. -/
def e23 (w v : Fin 5 → R) : R :=
  w 0 * v 0 + w 1 * v 0 + w 2 * v 1 + w 3 * v 0 + w 3 * v 4 + w 4 * v 0 + w 4 * v 1

/-- Coefficient of `X 2 4` in `wᵀ M5 v`. -/
def e24 (w v : Fin 5 → R) : R :=
  w 2 * v 0 - w 3 * v 3 + w 4 * v 1

/-- Coefficient of `X 3 4` in `wᵀ M5 v`. -/
def e34 (w v : Fin 5 → R) : R :=
  w 0 * v 1 + w 3 * v 2 + w 4 * v 0

/-- The ten compression equations (coefficients of `X p q`, `p < q`, in `wᵀ M5 v`). -/
abbrev Sys (w v : Fin 5 → R) : Prop :=
  e01 w v = 0 ∧
    e02 w v = 0 ∧
    e03 w v = 0 ∧
    e04 w v = 0 ∧
    e12 w v = 0 ∧
    e13 w v = 0 ∧
    e14 w v = 0 ∧
    e23 w v = 0 ∧
    e24 w v = 0 ∧
    e34 w v = 0

theorem sys_scale_left [IsDomain R] {s : R} (hs : s ≠ 0) (w v : Fin 5 → R) :
    Sys (fun i => s * w i) v ↔ Sys w v := by
  have h0 : e01 (fun i => s * w i) v = s * e01 w v := by simp only [e01]; ring
  have h1 : e02 (fun i => s * w i) v = s * e02 w v := by simp only [e02]; ring
  have h2 : e03 (fun i => s * w i) v = s * e03 w v := by simp only [e03]; ring
  have h3 : e04 (fun i => s * w i) v = s * e04 w v := by simp only [e04]; ring
  have h4 : e12 (fun i => s * w i) v = s * e12 w v := by simp only [e12]; ring
  have h5 : e13 (fun i => s * w i) v = s * e13 w v := by simp only [e13]; ring
  have h6 : e14 (fun i => s * w i) v = s * e14 w v := by simp only [e14]; ring
  have h7 : e23 (fun i => s * w i) v = s * e23 w v := by simp only [e23]; ring
  have h8 : e24 (fun i => s * w i) v = s * e24 w v := by simp only [e24]; ring
  have h9 : e34 (fun i => s * w i) v = s * e34 w v := by simp only [e34]; ring
  simp only [Sys, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, mul_eq_zero, hs, false_or]

theorem sys_scale_right [IsDomain R] {s : R} (hs : s ≠ 0) (w v : Fin 5 → R) :
    Sys w (fun i => s * v i) ↔ Sys w v := by
  have h0 : e01 w (fun i => s * v i) = s * e01 w v := by simp only [e01]; ring
  have h1 : e02 w (fun i => s * v i) = s * e02 w v := by simp only [e02]; ring
  have h2 : e03 w (fun i => s * v i) = s * e03 w v := by simp only [e03]; ring
  have h3 : e04 w (fun i => s * v i) = s * e04 w v := by simp only [e04]; ring
  have h4 : e12 w (fun i => s * v i) = s * e12 w v := by simp only [e12]; ring
  have h5 : e13 w (fun i => s * v i) = s * e13 w v := by simp only [e13]; ring
  have h6 : e14 w (fun i => s * v i) = s * e14 w v := by simp only [e14]; ring
  have h7 : e23 w (fun i => s * v i) = s * e23 w v := by simp only [e23]; ring
  have h8 : e24 w (fun i => s * v i) = s * e24 w v := by simp only [e24]; ring
  have h9 : e34 w (fun i => s * v i) = s * e34 w v := by simp only [e34]; ring
  simp only [Sys, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, mul_eq_zero, hs, false_or]

theorem sys_map_iff {S : Type*} [CommRing S] (f : R →+* S) (hf : Function.Injective f)
    (w v : Fin 5 → R) : Sys (fun i => f (w i)) (fun i => f (v i)) ↔ Sys w v := by
  have h0 : e01 (fun i => f (w i)) (fun i => f (v i)) = f (e01 w v) := by
    simp only [e01, map_add, map_sub, map_neg, map_mul]
  have h1 : e02 (fun i => f (w i)) (fun i => f (v i)) = f (e02 w v) := by
    simp only [e02, map_add, map_sub, map_neg, map_mul]
  have h2 : e03 (fun i => f (w i)) (fun i => f (v i)) = f (e03 w v) := by
    simp only [e03, map_add, map_sub, map_neg, map_mul]
  have h3 : e04 (fun i => f (w i)) (fun i => f (v i)) = f (e04 w v) := by
    simp only [e04, map_add, map_sub, map_neg, map_mul]
  have h4 : e12 (fun i => f (w i)) (fun i => f (v i)) = f (e12 w v) := by
    simp only [e12, map_add, map_sub, map_neg, map_mul]
  have h5 : e13 (fun i => f (w i)) (fun i => f (v i)) = f (e13 w v) := by
    simp only [e13, map_add, map_sub, map_neg, map_mul]
  have h6 : e14 (fun i => f (w i)) (fun i => f (v i)) = f (e14 w v) := by
    simp only [e14, map_add, map_sub, map_neg, map_mul]
  have h7 : e23 (fun i => f (w i)) (fun i => f (v i)) = f (e23 w v) := by
    simp only [e23, map_add, map_sub, map_neg, map_mul]
  have h8 : e24 (fun i => f (w i)) (fun i => f (v i)) = f (e24 w v) := by
    simp only [e24, map_add, map_sub, map_neg, map_mul]
  have h9 : e34 (fun i => f (w i)) (fun i => f (v i)) = f (e34 w v) := by
    simp only [e34, map_add, map_sub, map_neg, map_mul]
  simp only [Sys, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, map_eq_zero_iff f hf]

theorem sys_map {S : Type*} [CommRing S] (f : R →+* S) {w v : Fin 5 → R} (h : Sys w v) :
    Sys (fun i => f (w i)) (fun i => f (v i)) := by
  have h0 : e01 (fun i => f (w i)) (fun i => f (v i)) = f (e01 w v) := by
    simp only [e01, map_add, map_sub, map_neg, map_mul]
  have h1 : e02 (fun i => f (w i)) (fun i => f (v i)) = f (e02 w v) := by
    simp only [e02, map_add, map_sub, map_neg, map_mul]
  have h2 : e03 (fun i => f (w i)) (fun i => f (v i)) = f (e03 w v) := by
    simp only [e03, map_add, map_sub, map_neg, map_mul]
  have h3 : e04 (fun i => f (w i)) (fun i => f (v i)) = f (e04 w v) := by
    simp only [e04, map_add, map_sub, map_neg, map_mul]
  have h4 : e12 (fun i => f (w i)) (fun i => f (v i)) = f (e12 w v) := by
    simp only [e12, map_add, map_sub, map_neg, map_mul]
  have h5 : e13 (fun i => f (w i)) (fun i => f (v i)) = f (e13 w v) := by
    simp only [e13, map_add, map_sub, map_neg, map_mul]
  have h6 : e14 (fun i => f (w i)) (fun i => f (v i)) = f (e14 w v) := by
    simp only [e14, map_add, map_sub, map_neg, map_mul]
  have h7 : e23 (fun i => f (w i)) (fun i => f (v i)) = f (e23 w v) := by
    simp only [e23, map_add, map_sub, map_neg, map_mul]
  have h8 : e24 (fun i => f (w i)) (fun i => f (v i)) = f (e24 w v) := by
    simp only [e24, map_add, map_sub, map_neg, map_mul]
  have h9 : e34 (fun i => f (w i)) (fun i => f (v i)) = f (e34 w v) := by
    simp only [e34, map_add, map_sub, map_neg, map_mul]
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := h
  simp only [Sys, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, map_zero, and_self,
    eq_self_iff_true]

end Equations

/-- Modulo 2 the system has no solution with `w ≠ 0` and `v ≠ 0` (checked by the kernel). -/
theorem sys_zmod_two : ∀ w0 w1 w2 w3 w4 v0 v1 v2 v3 v4 : ZMod 2,
    Sys ![w0, w1, w2, w3, w4] ![v0, v1, v2, v3, v4] →
      (w0 = 0 ∧ w1 = 0 ∧ w2 = 0 ∧ w3 = 0 ∧ w4 = 0) ∨
        (v0 = 0 ∧ v1 = 0 ∧ v2 = 0 ∧ v3 = 0 ∧ v4 = 0) := by
  decide +kernel

theorem sys_zmod_two' {w v : Fin 5 → ZMod 2} (h : Sys w v) : w = 0 ∨ v = 0 := by
  have ew : w = ![w 0, w 1, w 2, w 3, w 4] := by
    funext i; fin_cases i <;> rfl
  have ev : v = ![v 0, v 1, v 2, v 3, v 4] := by
    funext i; fin_cases i <;> rfl
  rw [ew, ev] at h
  rcases sys_zmod_two _ _ _ _ _ _ _ _ _ _ h with ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩
  · left; funext i; fin_cases i <;> assumption
  · right; funext i; fin_cases i <;> assumption

/-- An integer solution reduces to `0` modulo 2 in `w` or in `v`. -/
theorem sys_int_even {w v : Fin 5 → ℤ} (h : Sys w v) :
    (∀ i, (2 : ℤ) ∣ w i) ∨ (∀ i, (2 : ℤ) ∣ v i) := by
  rcases sys_zmod_two' (sys_map (Int.castRingHom (ZMod 2)) h) with h0 | h0
  · left; intro i
    have hi : ((w i : ℤ) : ZMod 2) = 0 := congrFun h0 i
    first
    | exact (ZMod.intCast_zmod_eq_zero_iff_dvd (w i) 2).1 hi
    | exact (CharP.intCast_eq_zero_iff (ZMod 2) 2 (w i)).1 hi
  · right; intro i
    have hi : ((v i : ℤ) : ZMod 2) = 0 := congrFun h0 i
    first
    | exact (ZMod.intCast_zmod_eq_zero_iff_dvd (v i) 2).1 hi
    | exact (CharP.intCast_eq_zero_iff (ZMod 2) 2 (v i)).1 hi

/-- 2-adic descent for a predicate that is homogeneous in each argument. -/
theorem descent (P : (Fin 5 → ℤ) → (Fin 5 → ℤ) → Prop)
    (hl : ∀ w v, P (fun i => 2 * w i) v → P w v)
    (hr : ∀ w v, P w (fun i => 2 * v i) → P w v)
    (h2 : ∀ w v, P w v → (∀ i, (2 : ℤ) ∣ w i) ∨ (∀ i, (2 : ℤ) ∣ v i)) :
    ∀ w v, P w v → w = 0 ∨ v = 0 := by
  suffices H : ∀ n : ℕ, ∀ w v, ∑ i, (w i).natAbs + ∑ i, (v i).natAbs ≤ n → P w v →
      w = 0 ∨ v = 0 from fun w v hP => H _ w v le_rfl hP
  intro n
  induction n with
  | zero =>
    intro w v hn _
    left
    funext i
    have hle : (w i).natAbs ≤ ∑ j, (w j).natAbs :=
      Finset.single_le_sum (f := fun j => (w j).natAbs) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have h0 : (w i).natAbs = 0 := by omega
    exact Int.natAbs_eq_zero.1 h0
  | succ n ih =>
    intro w v hn hP
    by_contra hne
    rw [not_or] at hne
    obtain ⟨hw0, hv0⟩ := hne
    rcases h2 w v hP with hw | hv
    · have hw' : ∀ i, ∃ k, w i = 2 * k := fun i => hw i
      choose w' hw' using hw'
      have hww : w = fun i => 2 * w' i := funext hw'
      have hP' : P w' v := hl w' v (hww ▸ hP)
      have hw'0 : w' ≠ 0 := fun h => hw0 (funext fun i => by simp [hw' i, h])
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hw'0
      have hle : (w' i).natAbs ≤ ∑ j, (w' j).natAbs :=
        Finset.single_le_sum (f := fun j => (w' j).natAbs) (fun j _ => Nat.zero_le _)
          (Finset.mem_univ i)
      have hi' : 0 < (w' i).natAbs := Int.natAbs_pos.2 hi
      have hsum : ∑ j, (w j).natAbs = 2 * ∑ j, (w' j).natAbs := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [hw' j, Int.natAbs_mul]; rfl
      rcases ih w' v (by omega) hP' with h | h
      · exact hw'0 h
      · exact hv0 h
    · have hv' : ∀ i, ∃ k, v i = 2 * k := fun i => hv i
      choose v' hv' using hv'
      have hvv : v = fun i => 2 * v' i := funext hv'
      have hP' : P w v' := hr w v' (hvv ▸ hP)
      have hv'0 : v' ≠ 0 := fun h => hv0 (funext fun i => by simp [hv' i, h])
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hv'0
      have hle : (v' i).natAbs ≤ ∑ j, (v' j).natAbs :=
        Finset.single_le_sum (f := fun j => (v' j).natAbs) (fun j _ => Nat.zero_le _)
          (Finset.mem_univ i)
      have hi' : 0 < (v' i).natAbs := Int.natAbs_pos.2 hi
      have hsum : ∑ j, (v j).natAbs = 2 * ∑ j, (v' j).natAbs := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [hv' j, Int.natAbs_mul]; rfl
      rcases ih w v' (by omega) hP' with h | h
      · exact hw0 h
      · exact hv'0 h

theorem sys_int {w v : Fin 5 → ℤ} (h : Sys w v) : w = 0 ∨ v = 0 :=
  descent Sys (fun w v => (sys_scale_left two_ne_zero w v).1)
    (fun w v => (sys_scale_right two_ne_zero w v).1) (fun _ _ h => sys_int_even h) w v h

/-- Clearing denominators. -/
theorem exists_int_scale (w : Fin 5 → ℚ) :
    ∃ d : ℚ, d ≠ 0 ∧ ∃ wI : Fin 5 → ℤ, ∀ i, (wI i : ℚ) = d * w i := by
  refine ⟨∏ j, ((w j).den : ℚ), ?_, fun i => (w i).num * ∏ j ∈ Finset.univ.erase i, ((w j).den : ℤ),
    ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro j _
    exact_mod_cast (w j).den_nz
  · intro i
    have hq : ((w i).num : ℚ) = w i * (w i).den := (Rat.mul_den_eq_num (w i)).symm
    have hp : ((w i).den : ℚ) * ∏ j ∈ Finset.univ.erase i, ((w j).den : ℚ) = ∏ j, ((w j).den : ℚ) :=
      Finset.mul_prod_erase _ _ (Finset.mem_univ i)
    push_cast
    rw [hq, ← hp]
    ring

/-- The system has no rational solution with `w ≠ 0` and `v ≠ 0`. -/
theorem sys_rat {w v : Fin 5 → ℚ} (h : Sys w v) : w = 0 ∨ v = 0 := by
  obtain ⟨dw, hdw, wI, hwI⟩ := exists_int_scale w
  obtain ⟨dv, hdv, vI, hvI⟩ := exists_int_scale v
  have h2 : Sys (fun i => dw * w i) (fun i => dv * v i) :=
    (sys_scale_left hdw _ _).2 ((sys_scale_right hdv _ _).2 h)
  have e1 : (fun i => (Int.castRingHom ℚ) (wI i)) = fun i => dw * w i :=
    funext fun i => by simpa using hwI i
  have e2 : (fun i => (Int.castRingHom ℚ) (vI i)) = fun i => dv * v i :=
    funext fun i => by simpa using hvI i
  have h1 : Sys (fun i => (Int.castRingHom ℚ) (wI i)) (fun i => (Int.castRingHom ℚ) (vI i)) := by
    rw [e1, e2]; exact h2
  have hI : Sys wI vI := (sys_map_iff (Int.castRingHom ℚ) Int.cast_injective wI vI).1 h1
  rcases sys_int hI with h0 | h0
  · left; funext i
    have := hwI i
    rw [h0, Pi.zero_apply, Int.cast_zero, zero_eq_mul] at this
    exact this.resolve_left hdw
  · right; funext i
    have := hvI i
    rw [h0, Pi.zero_apply, Int.cast_zero, zero_eq_mul] at this
    exact this.resolve_left hdv

variable {K : Type*} [Field K] [CharZero K]

/-- `A = X - Xᵀ`. -/
def A5 (X : Matrix (Fin 5) (Fin 5) K) (i j : Fin 5) : K := X i j - X j i

/-- `M5 X = T_Y(X - Xᵀ)` for the integer map `Y` of `trackA/a46/r5_example.py`. -/
def M5 (X : Matrix (Fin 5) (Fin 5) K) : Matrix (Fin 5) (Fin 5) K :=
  !![A5 X 1 2 + A5 X 2 3, -A5 X 0 2 + A5 X 3 4, A5 X 0 1 - A5 X 0 3, A5 X 0 2 - A5 X 1 4, A5 X 1 3;
    A5 X 1 4 + A5 X 2 3, -A5 X 0 4, -A5 X 0 3, A5 X 0 2, A5 X 0 1;
    A5 X 1 4 + A5 X 2 4, -A5 X 0 4 + A5 X 2 3, -A5 X 0 4 - A5 X 1 3, A5 X 1 2, A5 X 0 1 + A5 X 0 2;
    A5 X 1 3 + A5 X 2 3, -A5 X 0 3, -A5 X 0 3 + A5 X 3 4, A5 X 0 1 + A5 X 0 2 - A5 X 2 4, A5 X 2 3;
    A5 X 2 3 + A5 X 3 4, A5 X 2 3 + A5 X 2 4, -A5 X 0 3 - A5 X 1 3 - A5 X 1 4, A5 X 0 2 - A5 X 0 4 + A5 X 1 2, A5 X 0 3 + A5 X 1 2]

/-- The coefficient of `X p q` in `wᵀ M5 v`. -/
def G (w v : Fin 5 → ℚ) : Matrix (Fin 5) (Fin 5) ℚ :=
  !![0, e01 w v, e02 w v, e03 w v, e04 w v;
    -e01 w v, 0, e12 w v, e13 w v, e14 w v;
    -e02 w v, -e12 w v, 0, e23 w v, e24 w v;
    -e03 w v, -e13 w v, -e23 w v, 0, e34 w v;
    -e04 w v, -e14 w v, -e24 w v, -e34 w v, 0]

theorem M5_mem_span (X : Matrix (Fin 5) (Fin 5) K) (a b : Fin 5) :
    M5 X a b ∈ Submodule.span ℚ (Set.range fun p : Fin 5 × Fin 5 => X p.1 p.2) := by
  have hA : ∀ i j, A5 X i j ∈ Submodule.span ℚ (Set.range fun p : Fin 5 × Fin 5 => X p.1 p.2) :=
    fun i j => Submodule.sub_mem _ (Submodule.subset_span ⟨(i, j), rfl⟩)
      (Submodule.subset_span ⟨(j, i), rfl⟩)
  fin_cases a <;> fin_cases b <;> simp [M5] <;>
    (repeat' first
      | exact hA _ _
      | apply Submodule.add_mem
      | apply Submodule.sub_mem
      | apply Submodule.neg_mem)

/-- `T_Y(A)` kills `A e₀` when the height is symmetric (no hypotheses). -/
theorem M5_mulVec (ℓ c : Fin 5 → K) (X : Matrix (Fin 5) (Fin 5) K)
    (hs : (X - vecMulVec ℓ c)ᵀ = X - vecMulVec ℓ c) :
    M5 X *ᵥ (fun b => A5 X b 0) = 0 := by
  have hA : ∀ i j, A5 X i j = ℓ i * c j - ℓ j * c i := fun i j =>
    BsdExp.MCCG.sub_transpose_apply ℓ c X hs i j
  funext a
  fin_cases a <;>
    first
    | (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, M5, hA]; ring)
    | simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, M5, hA]

theorem M5_det (ℓ c : Fin 5 → K) (X : Matrix (Fin 5) (Fin 5) K)
    (hs : (X - vecMulVec ℓ c)ᵀ = X - vecMulVec ℓ c) (hB : Conj.BrumerG ℓ X) :
    (M5 X).det = 0 := by
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun b => A5 X b 0, ?_, M5_mulVec ℓ c X hs⟩
  intro h
  have h1 : X 1 0 - X 0 1 = 0 := congrFun h 1
  have hli := (BsdExp.MCCG.linearIndependent_X hB).injective
  have h10 : ((1 : Fin 5), (0 : Fin 5)) = (0, 1) :=
    (hli.eq_iff (a := ((1 : Fin 5), (0 : Fin 5))) (b := (0, 1))).1 (sub_eq_zero.1 h1)
  exact absurd h10 (by decide)

theorem sum_G (X : Matrix (Fin 5) (Fin 5) K) (w v : Fin 5 → ℚ) :
    ∑ p : Fin 5 × Fin 5, G w v p.1 p.2 • X p.1 p.2 = ∑ a, ∑ b, (w a * v b) • M5 X a b := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_five]
  first
  | (simp [G, M5, A5, e01, e02, e03, e04, e12, e13, e14, e23, e24, e34, Rat.smul_def]; ring)
  | (simp only [G, M5, A5, e01, e02, e03, e04, e12, e13, e14, e23, e24, e34, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.tail_cons, Matrix.empty_val', Matrix.cons_val_fin_one]; module)

/-- A compression of `M5 X` is a rational solution of `Sys` (Brumer_G). -/
theorem sys_of_compression (ℓ : Fin 5 → K) (X : Matrix (Fin 5) (Fin 5) K)
    (hB : Conj.BrumerG ℓ X) (w v : Fin 5 → ℚ)
    (h : ∑ a, ∑ b, (w a * v b) • M5 X a b = 0) : Sys w v := by
  have hli := (Fintype.linearIndependent_iff).1 (BsdExp.MCCG.linearIndependent_X hB)
    (fun p => G w v p.1 p.2) ((sum_G X w v).trans h)
  first
  | exact ⟨hli (0, 1), hli (0, 2), hli (0, 3), hli (0, 4), hli (1, 2), hli (1, 3), hli (1, 4), hli (2, 3), hli (2, 4), hli (3, 4)⟩
  | exact ⟨by simpa [G] using hli (0, 1),
    by simpa [G] using hli (0, 2),
    by simpa [G] using hli (0, 3),
    by simpa [G] using hli (0, 4),
    by simpa [G] using hli (1, 2),
    by simpa [G] using hli (1, 3),
    by simpa [G] using hli (1, 4),
    by simpa [G] using hli (2, 3),
    by simpa [G] using hli (2, 4),
    by simpa [G] using hli (3, 4)⟩

/-- **No-go** (experimental): for `r = 5`, a symmetric height and Brumer_G `[AS-37]` refute
the square form `MCCG 5` of the matrix coefficient conjecture `[AS-36]`. -/
theorem not_mccG_five (ℓ c : Fin 5 → K) (X : Matrix (Fin 5) (Fin 5) K)
    (hs : (X - vecMulVec ℓ c)ᵀ = X - vecMulVec ℓ c) (hB : Conj.BrumerG ℓ X) :
    ¬ Conj.MCCG 5 X := by
  intro hM
  obtain ⟨w, v, hw, hv, hsum⟩ := hM (M5 X) (M5_mem_span X) (M5_det ℓ c X hs hB)
  rcases sys_rat (sys_of_compression ℓ X hB w v hsum) with h | h
  · exact hw h
  · exact hv h

end BsdExp.MCCG5
