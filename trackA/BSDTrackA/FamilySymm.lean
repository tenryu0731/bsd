import BSDTrackA.FamilyDual
import BSDTrackA.CM32Dirichlet

/-!
# Symmetrisation and the `(1 + i)`-rotation for twisted lattice theta series

All weights here are `w(x) · rad n s x`, where `rad n s x = J(x₁² + x₂² | n) e^{-π (x₁² + x₂²) s}`
is invariant under the symmetries of `ℤ²`. We relate the sums of
* `Ww(y) = y₁ χ₄(y₁) χ₄(y₂)²` (the dual weight, supported on `y₁, y₂` odd), and
* `kw(x) = aco(x)` (the primary-residue weight of the conductor-32 curve),
by pairing with reflections and pulling back along `R(x) = (x₁ - x₂, x₁ + x₂)`.
-/

open Complex

namespace BSDTrackA.Family

open CM32

/-! ## Symmetries and averaging -/

/-- `(x₁, x₂) ↦ (-x₁, x₂)`. -/
def ρ1 : ℤ × ℤ ≃ ℤ × ℤ := (Equiv.neg ℤ).prodCongr (Equiv.refl ℤ)
/-- `(x₁, x₂) ↦ (x₁, -x₂)`. -/
def ρ2 : ℤ × ℤ ≃ ℤ × ℤ := (Equiv.refl ℤ).prodCongr (Equiv.neg ℤ)

lemma ρ1_apply (x : ℤ × ℤ) : ρ1 x = (-x.1, x.2) := rfl
lemma ρ2_apply (x : ℤ × ℤ) : ρ2 x = (x.1, -x.2) := rfl

lemma hasSum_avg {f g : ℤ × ℤ → ℂ} (ρ : ℤ × ℤ ≃ ℤ × ℤ) {a : ℂ} (hf : HasSum f a)
    (h : ∀ y, f y + f (ρ y) = 2 * g y) : HasSum g a := by
  have h1 := (hf.add ((ρ.hasSum_iff).2 hf)).div_const 2
  convert h1 using 1
  · funext y; simp only [Function.comp, h y]; ring
  · ring

/-! ## Twist and radial factor -/

/-- `J(x₁² + x₂² | n)`. -/
noncomputable def tw (n : ℕ) (x : ℤ × ℤ) : ℂ := ((jacobiSym (x.1 ^ 2 + x.2 ^ 2) n : ℤ) : ℂ)

/-- The radial factor. -/
noncomputable def rad (n : ℕ) (s : ℝ) (x : ℤ × ℤ) : ℂ :=
  tw n x * (Real.exp (-Real.pi * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) * s) : ℂ)

lemma rad_ρ1 (n : ℕ) (s : ℝ) (x : ℤ × ℤ) : rad n s (-x.1, x.2) = rad n s x := by
  simp [rad, tw]
lemma rad_ρ2 (n : ℕ) (s : ℝ) (x : ℤ × ℤ) : rad n s (x.1, -x.2) = rad n s x := by
  simp [rad, tw]
lemma rad_swap (n : ℕ) (s : ℝ) (x : ℤ × ℤ) : rad n s x.swap = rad n s x := by
  simp only [rad, tw, Prod.fst_swap, Prod.snd_swap]
  rw [add_comm (x.2 ^ 2), add_comm ((x.2 : ℝ) ^ 2)]

lemma norm_tw_le (n : ℕ) (x : ℤ × ℤ) : ‖tw n x‖ ≤ 1 := by
  unfold tw
  rcases jacobiSym.trichotomy (x.1 ^ 2 + x.2 ^ 2) n with h | h | h <;> rw [h] <;> simp

lemma norm_rad_le (n : ℕ) (s : ℝ) (x : ℤ × ℤ) :
    ‖rad n s x‖ ≤ Real.exp (-Real.pi * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) * s) := by
  unfold rad
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (norm_tw_le n x)

/-- Summability of weights of linear growth. -/
lemma summable_lin {s : ℝ} (hs : 0 < s) (f : ℤ × ℤ → ℂ) (C : ℝ)
    (hf : ∀ x, ‖f x‖ ≤ C * ((|(x.1 : ℝ)| + |(x.2 : ℝ)|) *
      Real.exp (-Real.pi * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) * s))) : Summable f := by
  have h := ((summable_abs_gw (t := s / 2) (by positivity)).add
    (summable_abs_gw' (t := s / 2) (by positivity))).mul_left C
  refine Summable.of_norm_bounded h fun x ↦ (hf x).trans (le_of_eq ?_)
  simp only [gw]
  rw [show -(2 * Real.pi * (s / 2)) * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) =
    -Real.pi * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) * s by ring]
  ring

/-! ## The weights -/

/-- `χ₄` on integers. -/
def c4 (k : ℤ) : ℤ := sn4 (k : ZMod 4)

lemma abs_sn4_le (k : ZMod 4) : |sn4 k| ≤ 1 := by fin_cases k <;> decide

lemma abs_c4_le (k : ℤ) : |(c4 k : ℝ)| ≤ 1 := by
  unfold c4; exact_mod_cast abs_sn4_le _

/-- Primary residues mod 4, integer-valued. -/
def Φi (a b : ZMod 4) : ℤ := if (a = 1 ∧ b = 0) ∨ (a = 3 ∧ b = 2) then 1 else 0

lemma aco_eq (x : ℤ × ℤ) : aco x = x.1 * Φi x.1 x.2 := by
  unfold aco Φi
  have h1 : x.1 % 4 = 0 ∨ x.1 % 4 = 1 ∨ x.1 % 4 = 2 ∨ x.1 % 4 = 3 := by omega
  have h2 : x.2 % 4 = 0 ∨ x.2 % 4 = 1 ∨ x.2 % 4 = 2 ∨ x.2 % 4 = 3 := by omega
  have c1 : (x.1 : ZMod 4) = ((x.1 % 4 : ℤ) : ZMod 4) := (ZMod.intCast_mod _ _).symm
  have c2 : (x.2 : ZMod 4) = ((x.2 % 4 : ℤ) : ZMod 4) := (ZMod.intCast_mod _ _).symm
  rw [c1, c2]
  rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;>
    rw [h1, h2] <;> split_ifs <;> simp_all (config := {decide := true}) <;> omega

/-- The `K_n` weight `aco(x) · rad`. -/
noncomputable def kw (n : ℕ) (s : ℝ) (x : ℤ × ℤ) : ℂ := (aco x : ℂ) * rad n s x
/-- `x₁ χ₄(x₁) χ₄(x₂ + 1) · rad`. -/
noncomputable def Hw (n : ℕ) (s : ℝ) (x : ℤ × ℤ) : ℂ :=
  ((x.1 * c4 x.1 * c4 (x.2 + 1) : ℤ) : ℂ) * rad n s x
/-- Its symmetrisation under the swap. -/
noncomputable def F2w (n : ℕ) (s : ℝ) (x : ℤ × ℤ) : ℂ :=
  ((x.1 * c4 x.1 * c4 (x.2 + 1) + x.2 * c4 x.2 * c4 (x.1 + 1) : ℤ) : ℂ) * rad n s x
/-- The rotated dual weight. -/
noncomputable def Fw (n : ℕ) (s : ℝ) (x : ℤ × ℤ) : ℂ :=
  (((x.1 - x.2) * c4 (x.1 - x.2) * c4 (x.1 + x.2) ^ 2 : ℤ) : ℂ) * rad n s x
/-- The dual weight `y₁ χ₄(y₁) χ₄(y₂)² · rad`. -/
noncomputable def Ww (n : ℕ) (s : ℝ) (y : ℤ × ℤ) : ℂ :=
  ((y.1 * c4 y.1 * c4 y.2 ^ 2 : ℤ) : ℂ) * rad n s y

/-- `aco + aco ∘ ρ1 = x₁ χ₄(x₁) χ₄(x₂ + 1)`. -/
lemma hasSum_Hw {n : ℕ} {s : ℝ} {K : ℂ} (h : HasSum (kw n s) K) : HasSum (Hw n s) (2 * K) := by
  have key : ∀ a b : ZMod 4, Φi a b - Φi (-a) b = sn4 a * sn4 (b + 1) := by decide
  have h' := hasSum_avg ρ1 h (g := fun y ↦ Hw n s y / 2) fun y ↦ by
    have k := congrArg (fun z : ℤ ↦ (z : ℂ)) (key (y.1 : ZMod 4) (y.2 : ZMod 4))
    push_cast at k
    simp only [kw, Hw, aco_eq, c4, ρ1_apply, rad_ρ1]
    push_cast
    linear_combination (y.1 : ℂ) * rad n s y * k
  convert h'.mul_left 2 using 1
  funext y; ring

lemma hasSum_F2w {n : ℕ} {s : ℝ} {c : ℂ} (h : HasSum (Hw n s) c) : HasSum (F2w n s) (2 * c) := by
  have h2 := h.add (((Equiv.prodComm ℤ ℤ).hasSum_iff).2 h)
  convert h2 using 1
  · funext x
    simp only [F2w, Hw, Function.comp, Equiv.prodComm_apply, rad_swap, Prod.fst_swap,
      Prod.snd_swap]
    push_cast; ring
  · ring

lemma hasSum_F2w_of_Fw {n : ℕ} {s : ℝ} {d : ℂ} (h : HasSum (Fw n s) d) : HasSum (F2w n s) d := by
  have k1 : ∀ a b : ZMod 4, sn4 (a - b) * sn4 (a + b) ^ 2 + sn4 (a + b) * sn4 (a - b) ^ 2 =
      2 * sn4 a * sn4 (b + 1) := by decide
  have k2 : ∀ a b : ZMod 4, -(sn4 (a - b) * sn4 (a + b) ^ 2) + sn4 (a + b) * sn4 (a - b) ^ 2 =
      2 * sn4 b * sn4 (a + 1) := by decide
  refine hasSum_avg ρ2 h fun y ↦ ?_
  have e1 := congrArg (fun z : ℤ ↦ (z : ℂ)) (k1 (y.1 : ZMod 4) (y.2 : ZMod 4))
  have e2 := congrArg (fun z : ℤ ↦ (z : ℂ)) (k2 (y.1 : ZMod 4) (y.2 : ZMod 4))
  push_cast at e1 e2
  simp only [Fw, F2w, c4, ρ2_apply, rad_ρ2]
  push_cast
  simp only [sub_neg_eq_add, ← sub_eq_add_neg]
  linear_combination (y.1 : ℂ) * rad n s y * e1 + (y.2 : ℂ) * rad n s y * e2

/-- The `(1 + i)`-rotation. -/
def rot (x : ℤ × ℤ) : ℤ × ℤ := (x.1 - x.2, x.1 + x.2)

lemma rot_injective : Function.Injective rot := by
  intro x y h
  simp only [rot, Prod.mk.injEq] at h
  ext <;> omega

lemma c4_even {k : ℤ} (hk : Even k) : c4 k = 0 := by
  obtain ⟨j, rfl⟩ := hk
  have : ∀ a : ZMod 4, sn4 (a + a) = 0 := by decide
  simpa [c4] using this j

lemma Ww_rot (n : ℕ) (s : ℝ) (x : ℤ × ℤ) :
    Ww n s (rot x) = (jacobiSym 2 n : ℂ) * Fw n (2 * s) x := by
  simp only [Ww, Fw, rot, rad, tw]
  have he : Real.exp (-Real.pi * ((((x.1 - x.2 : ℤ)) : ℝ) ^ 2 + (((x.1 + x.2 : ℤ)) : ℝ) ^ 2) * s) =
      Real.exp (-Real.pi * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) * (2 * s)) := by
    congr 1; push_cast; ring
  rw [show (x.1 - x.2) ^ 2 + (x.1 + x.2) ^ 2 = 2 * (x.1 ^ 2 + x.2 ^ 2) by ring,
    jacobiSym.mul_left, he]
  push_cast
  ring

lemma hasSum_Fw_of_Ww {n : ℕ} (hn : Odd n) {s : ℝ} {e : ℂ} (h : HasSum (Ww n s) e) :
    HasSum (Fw n (2 * s)) ((jacobiSym 2 n : ℂ) * e) := by
  have hz : ∀ y ∉ Set.range rot, Ww n s y = 0 := by
    intro y hy
    have hodd : ¬ Even (y.1 + y.2) := by
      rintro ⟨j, hj⟩
      exact hy ⟨(j, j - y.1), by
        simp only [rot]; ext <;> simp <;> omega⟩
    simp only [Ww]
    rcases Int.even_or_odd y.1 with h1 | h1
    · simp [c4_even h1]
    · have h2 : Even y.2 := by
        rcases Int.even_or_odd y.2 with h2 | h2
        · exact h2
        · exact absurd (h1.add_odd h2) hodd
      simp [c4_even h2]
  have h1 := (rot_injective.hasSum_iff hz).2 h
  have hJ : (jacobiSym 2 n : ℂ) ^ 2 = 1 := by
    have := jacobiSym.sq_one (a := 2) (b := n) (by
      have := Nat.coprime_two_left.2 hn
      simpa [Int.gcd, Nat.Coprime] using this)
    exact_mod_cast this
  have h2 := h1.mul_left (jacobiSym 2 n : ℂ)
  convert h2 using 1
  funext x
  simp only [Function.comp, Ww_rot]
  linear_combination -(Fw n (2 * s) x) * hJ

/-- **Symmetrisation identity**: `Σ Ww(s) = 4 J(2|n) K_n(2s)`. -/
theorem sum_Ww {n : ℕ} (hn : Odd n) {s : ℝ} {K e : ℂ} (hk : HasSum (kw n (2 * s)) K)
    (hW : HasSum (Ww n s) e) : (jacobiSym 2 n : ℂ) * e = 4 * K := by
  have h1 := hasSum_F2w (hasSum_Hw hk)
  have h2 := hasSum_F2w_of_Fw (hasSum_Fw_of_Ww hn hW)
  rw [h2.unique h1]; ring

end BSDTrackA.Family
