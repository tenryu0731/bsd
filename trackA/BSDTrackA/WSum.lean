import BSDTrackA.WIntegral
import BSDTrackA.WEstar

/-!
# The twisted sum `S = Σ Ψ(p) E₁*(z_p)` and its Galois-twisted versions (`n = 41`)

Track E (E-01).  Notation: `p ∈ (ℤ/164)²`, `z_p = (p₁ + p₂ i)/164`, `Ψ = Ψn 41`.

* `Ysum ε z = Σ_{k<164} λ((k + ε i) z, z)` (chord slopes in normalised coordinates) equals
  `-164 E₁*(z)/v` when `41 ∤ N(164 z)` (`Ysum_eq`).
* `sum_twist`: for `ε = ±1` and `β` such that `p ↦ β·p^ε` is injective on `(ℤ/164)²`
  (`p^ε = (p₁, ε p₂)`), `Σ_p Ψ(p) Ysum ε (z_{β p^ε}) = -(164/v) · c · S` with `|c| = 1`.
* `S_real`: `S` is real, and `Ln 41 1 = S / 164`.
-/

open Complex PeriodPair

noncomputable section

namespace BSDTrackA.WSum

open BSDTrackA.WUnif BSDTrackA.WAdd BSDTrackA.ZhaoW BSDTrackA.WInt BSDTrackA.WEstar
open BSDTrackA.Family BSDTrackA.WZeta BSDTrackA.TwistCRT
open scoped ComplexConjugate

abbrev N4 : ℕ := 4 * 41
abbrev ZZ := ZMod N4 × ZMod N4

/-- Gaussian multiplication on `(ℤ/164)²`. -/
def gm (p q : ZZ) : ZZ := (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1)

/-- `p ↦ (p₁, ε p₂)`. -/
def cje (ε : ℤ) (p : ZZ) : ZZ := (p.1, (ε : ZMod N4) * p.2)

/-- The division point with integer coordinates `(a + b i)/164`. -/
def zi (a b : ℤ) : ℂ := (a + b * I) / 164

lemma zp_eq (q : ZZ) : zp N4 q = zi q.1.val q.2.val := by
  simp only [zp, zi]; push_cast; ring

lemma zi_mem_iff (a b : ℤ) : zi a b ∈ Lg.lattice ↔ (164 : ℤ) ∣ a ∧ (164 : ℤ) ∣ b := by
  rw [mem_lattice_iff]
  constructor
  · rintro ⟨m, n, h⟩
    have h' : (a : ℂ) + b * I = (164 * m : ℤ) + (164 * n : ℤ) * I := by
      rw [zi, div_eq_iff (by norm_num)] at h; rw [h]; push_cast; ring
    have hre := congrArg Complex.re h'
    have him := congrArg Complex.im h'
    simp at hre him
    exact ⟨⟨m, Int.cast_injective (α := ℝ) (by push_cast; linarith)⟩,
      ⟨n, Int.cast_injective (α := ℝ) (by push_cast; linarith)⟩⟩
  · rintro ⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩
    exact ⟨m, n, by rw [zi]; push_cast; ring⟩

lemma zi_sub_mem {a b a' b' : ℤ} (h1 : (a : ZMod N4) = a') (h2 : (b : ZMod N4) = b') :
    zi a b - zi a' b' ∈ Lg.lattice := by
  have e : zi a b - zi a' b' = zi (a - a') (b - b') := by simp only [zi]; push_cast; ring
  rw [e, zi_mem_iff]
  constructor
  · have := (ZMod.intCast_eq_intCast_iff_dvd_sub a' a N4).1 h1.symm
    simpa using this
  · have := (ZMod.intCast_eq_intCast_iff_dvd_sub b' b N4).1 h2.symm
    simpa using this

lemma zi_sub_zp {a b : ℤ} {q : ZZ} (h1 : (a : ZMod N4) = q.1) (h2 : (b : ZMod N4) = q.2) :
    zi a b - zp N4 q ∈ Lg.lattice := by
  rw [zp_eq]
  exact zi_sub_mem (by rw [h1]; simp) (by rw [h2]; simp)

lemma gauss_mul_zi (c d a b : ℤ) : ((c : ℂ) + d * I) * zi a b = zi (c * a - d * b) (c * b + d * a) := by
  simp only [zi]; push_cast; ring_nf; rw [I_sq]; ring

/-! ### The non-degeneracy conditions -/

lemma dvd_norm_of {t ε u v : ℤ} (hε : ε ^ 2 = 1) (hA : (41 : ℤ) ∣ t * u - ε * v)
    (hB : (41 : ℤ) ∣ t * v + ε * u) : (41 : ℤ) ∣ u ^ 2 + v ^ 2 := by
  have e : u ^ 2 + v ^ 2 = (-ε * (v + ε * t * u) + u * t) * (t * u - ε * v) + (u * ε) * (t * v + ε * u) := by
    linear_combination (-(u ^ 2) - v ^ 2 + t ^ 2 * u ^ 2 - u * v * t * ε) * hε
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_right hA _) (dvd_mul_of_dvd_right hB _)

lemma cond_notMem {t ε u v : ℤ} (hε : ε ^ 2 = 1) (h41 : ¬ (41 : ℤ) ∣ u ^ 2 + v ^ 2) :
    ((t : ℂ) + ε * I) * zi u v ∉ Lg.lattice := by
  rw [gauss_mul_zi, zi_mem_iff]
  rintro ⟨hA, hB⟩
  exact h41 (dvd_norm_of hε ((Int.dvd_trans (by norm_num) hA)) (Int.dvd_trans (by norm_num) hB))

/-! ### Periodicity of the slope -/

lemma yF_add_coe (z : ℂ) {l : ℂ} (hl : l ∈ Lg.lattice) : yF (z + l) = yF z := by
  rw [yF, yF, Lg.derivWeierstrassP_add_coe z ⟨l, hl⟩]

lemma slp_shift {z w l l' : ℂ} (hl : l ∈ Lg.lattice) (hl' : l' ∈ Lg.lattice) :
    slp (z + l) (w + l') = slp z w := by
  rw [slp, slp, xF_add_coe _ hl, xF_add_coe _ hl', yF_add_coe _ hl, yF_add_coe _ hl']

/-! ### The slope sums -/

/-- `Σ_{k<164} λ((k + ε i) z, z)`. -/
def Ysum (ε : ℤ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range 164, slp (((k : ℤ) + ε * I) * z) z

lemma Ysum_shift (ε : ℤ) (z : ℂ) {l : ℂ} (hl : l ∈ Lg.lattice) : Ysum ε (z + l) = Ysum ε z := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_add]
  exact slp_shift (gmul_mem k ε hl) hl

theorem Ysum_eq {ε : ℤ} (hε : ε ^ 2 = 1) {z : ℂ} (h164 : (164 : ℂ) * z ∈ Lg.lattice)
    (hc : ∀ t : ℤ, ((t : ℂ) + ε * I) * z ∉ Lg.lattice) :
    Ysum ε z = -164 * Estar z / vS := by
  have hε' : (ε : ℂ) ^ 2 = 1 := by exact_mod_cast hε
  have hz : z ∉ Lg.lattice := by
    intro h; apply hc 0
    have := I_mul_mem (natCast_mul_mem ε h)
    convert this using 1; push_cast; ring
  have hb : ∀ k : ℕ, k < 164 → ε * I * z + (k : ℂ) * z ∉ Lg.lattice := by
    intro k _
    have := hc k
    rwa [show ((k : ℤ) : ℂ) + ε * I = ε * I + k by push_cast; ring, add_mul] at this
  have hb' : ∀ k : ℕ, k < 164 → ℘[Lg] (ε * I * z + (k : ℂ) * z) ≠ ℘[Lg] z := by
    intro k hk h
    rcases eq_or_eq_neg_of_wp_eq Lg (hb k hk) hz h with h' | h'
    · apply hc ((k : ℤ) - 1)
      convert h' using 1; push_cast; ring
    · apply hc ((k : ℤ) + 1)
      convert h' using 1; push_cast; ring
  have hs := sum_slope (N := 164) (b := ε * I * z) hz (by exact_mod_cast h164) hb hb'
  unfold Ysum
  have e : ∀ k ∈ Finset.range 164, slp (((k : ℤ) + ε * I) * z) z =
      slopeW Lg (ε * I * z + k * z) z / vS := by
    intro k hk
    have hk' : (((k : ℤ) : ℂ) + ε * I) * z = ε * I * z + k * z := by push_cast; ring
    rw [slp, ← slope_eq (hb' k (Finset.mem_range.1 hk)), hk']
  rw [Finset.sum_congr rfl e, ← Finset.sum_div, hs]
  push_cast; ring

/-! ### The weight `Ψ = Φ₄ · jw` -/

instance fact41 : Fact (Nat.Prime 41) := ⟨by decide⟩

lemma jw_eq (x : ZMod 41 × ZMod 41) :
    jw 41 x = ((quadraticChar (ZMod 41) (x.1 ^ 2 + x.2 ^ 2) : ℤ) : ℂ) := by
  rw [jw, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym]
  congr 2
  simp

lemma jw_ne_zero_iff (x : ZMod 41 × ZMod 41) : jw 41 x ≠ 0 ↔ x.1 ^ 2 + x.2 ^ 2 ≠ 0 := by
  rw [jw_eq, Ne, Int.cast_eq_zero, quadraticChar_eq_zero_iff]

lemma jw_sq {x : ZMod 41 × ZMod 41} (h : jw 41 x ≠ 0) : jw 41 x ^ 2 = 1 := by
  rw [jw_ne_zero_iff] at h
  rw [jw_eq]; exact_mod_cast quadraticChar_sq_one h

/-- Gaussian multiplication mod `41`. -/
def gm41 (x y : ZMod 41 × ZMod 41) : ZMod 41 × ZMod 41 :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

lemma jw_gm (x y : ZMod 41 × ZMod 41) : jw 41 (gm41 x y) = jw 41 x * jw 41 y := by
  rw [jw_eq, jw_eq, jw_eq]
  have e : (gm41 x y).1 ^ 2 + (gm41 x y).2 ^ 2 = (x.1 ^ 2 + x.2 ^ 2) * (y.1 ^ 2 + y.2 ^ 2) := by
    simp only [gm41]; ring
  rw [e, map_mul]; push_cast; ring

/-- Gaussian multiplication mod `4`. -/
def gm4 (x y : ZMod 4 × ZMod 4) : ZMod 4 × ZMod 4 :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Reductions. -/
def rA (p : ZZ) : ZMod 4 × ZMod 4 := (cA p.1, cA p.2)
def rB (p : ZZ) : ZMod 41 × ZMod 41 := (cB p.1, cB p.2)

lemma rA_gm (p q : ZZ) : rA (gm p q) = gm4 (rA p) (rA q) := by
  simp [rA, gm, gm4, map_sub, map_mul, map_add]

lemma rB_gm (p q : ZZ) : rB (gm p q) = gm41 (rB p) (rB q) := by
  simp [rB, gm, gm41, map_sub, map_mul, map_add]

lemma Ψ_eq (p : ZZ) : Ψn 41 p = (Φi (rA p).1 (rA p).2 : ℂ) * jw 41 (rB p) := by
  rw [Ψn, Φ₄_eq]; rfl

lemma eq_of_rA_rB {x y : ZZ} (hA : rA x = rA y) (hB : rB x = rB y) : x = y := by
  have hb := (crt_bij (A := 4) (B := 41) (by norm_num)).1
  simp only [rA, rB, Prod.mk.injEq] at hA hB
  exact Prod.ext (hb (Prod.ext hA.1 hB.1)) (hb (Prod.ext hA.2 hB.2))

/-- The unit table. -/
def tab (a b : ZMod 4) : Fin 4 :=
  if (a, b) = (0, 1) then 3 else if (a, b) = (0, 3) then 1 else if (a, b) = (1, 2) then 2 else
  if (a, b) = (2, 1) then 1 else if (a, b) = (2, 3) then 3 else if (a, b) = (3, 0) then 2 else 0

def u4 : Fin 4 → ZMod 4 × ZMod 4 := ![(1, 0), (0, 1), (3, 0), (0, 3)]
def uZ : Fin 4 → ZZ := ![(1, 0), (0, 1), (-1, 0), (0, -1)]
def uC : Fin 4 → ℂ := ![1, I, -1, -I]
def jbar : Fin 4 → Fin 4 := ![0, 3, 2, 1]

lemma Φi_tab : ∀ r1 r2 b1 b2 : ZMod 4, (b1 + b2 = 1 ∨ b1 + b2 = 3) →
    Φi r1 r2 = Φi (gm4 (gm4 (r1, r2) (b1, b2)) (u4 (tab b1 b2))).1
      (gm4 (gm4 (r1, r2) (b1, b2)) (u4 (tab b1 b2))).2 := by
  decide

lemma rA_uZ (j : Fin 4) : rA (uZ j) = u4 j := by
  fin_cases j <;> simp [rA, uZ, u4, map_neg] <;> rfl

lemma jw_rB_uZ (j : Fin 4) : jw 41 (rB (uZ j)) = 1 := by
  rw [jw_eq]
  have : (rB (uZ j)).1 ^ 2 + (rB (uZ j)).2 ^ 2 = 1 := by
    fin_cases j <;> simp [rB, uZ, map_neg]
  rw [this, map_one]; simp

/-- **The twisting identity** `Ψ(p) = jw(β) Ψ(β p u_β)`. -/
lemma Ψ_twist (β : ZZ) (hodd : (rA β).1 + (rA β).2 = 1 ∨ (rA β).1 + (rA β).2 = 3)
    (h41 : jw 41 (rB β) ≠ 0) (p : ZZ) :
    Ψn 41 p = jw 41 (rB β) * Ψn 41 (gm (gm p β) (uZ (tab (rA β).1 (rA β).2))) := by
  rw [Ψ_eq, Ψ_eq, rA_gm, rA_gm, rB_gm, rB_gm, jw_gm, jw_gm, jw_rB_uZ, rA_uZ]
  have h := Φi_tab (rA p).1 (rA p).2 (rA β).1 (rA β).2 hodd
  simp only [Prod.mk.eta] at h
  rw [← h]
  have := jw_sq h41
  linear_combination -(Φi (rA p).1 (rA p).2 : ℂ) * jw 41 (rB p) * this

lemma gm_uZ_jbar (r : ZZ) (j : Fin 4) : gm (gm r (uZ (jbar j))) (uZ j) = r := by
  fin_cases j <;> simp [gm, uZ, jbar]

lemma gm_jbar_uZ (r : ZZ) (j : Fin 4) : gm (gm r (uZ j)) (uZ (jbar j)) = r := by
  fin_cases j <;> simp [gm, uZ, jbar]

lemma conj_uC_jbar (j : Fin 4) : conj (uC (jbar j)) = uC j := by
  fin_cases j <;> simp [uC, jbar]

lemma uC_ne_zero (j : Fin 4) : uC j ≠ 0 := by
  fin_cases j <;> simp [uC, I_ne_zero]

lemma Estar_uC (j : Fin 4) (z : ℂ) : Estar (uC j * z) = conj (uC j) * Estar z := by
  fin_cases j
  · simp [uC]
  · simp [uC, Estar_I_mul]
  · simp [uC, Estar_neg]
  · simp only [uC]
    show Estar (-I * z) = conj (-I) * Estar z
    rw [neg_mul, Estar_neg, Estar_I_mul, map_neg, conj_I]; ring

lemma zp_gm_uZ (r : ZZ) (j : Fin 4) : zp N4 (gm r (uZ j)) - uC j * zp N4 r ∈ Lg.lattice := by
  rw [zp_eq r]
  set a : ℤ := ((r.1.val : ℕ) : ℤ)
  set b : ℤ := ((r.2.val : ℕ) : ℤ)
  have ha : (a : ZMod N4) = r.1 := by simp [a]
  have hb : (b : ZMod N4) = r.2 := by simp [b]
  have key : ∀ (c d : ℤ), uC j = c + d * I → ((c : ZMod N4), (d : ZMod N4)) = uZ j →
      zp N4 (gm r (uZ j)) - uC j * zi a b ∈ Lg.lattice := by
    intro c d hc hd
    rw [hc, gauss_mul_zi, ← neg_sub]
    refine neg_mem (zi_sub_zp ?_ ?_)
    · rw [← hd]; simp [gm, ha, hb]; ring
    · rw [← hd]; simp [gm, ha, hb]; ring
  fin_cases j
  · exact key 1 0 (by simp [uC]) (by simp [uZ])
  · exact key 0 1 (by simp [uC]) (by simp [uZ])
  · exact key (-1) 0 (by simp [uC]) (by simp [uZ])
  · exact key 0 (-1) (by simp [uC]) (by simp [uZ])

lemma zp_mem_iff (r : ZZ) : zp N4 r ∈ Lg.lattice ↔ r = 0 := by
  rw [zp_eq, zi_mem_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have v1 := r.1.val_lt; have v2 := r.2.val_lt
    have e1 : r.1.val = 0 := by
      obtain ⟨k, hk⟩ := h1; have : (r.1.val : ℤ) < 164 := by exact_mod_cast v1
      have : 0 ≤ (r.1.val : ℤ) := by positivity
      have : k = 0 := by omega
      subst this; exact_mod_cast (by rw [hk]; ring : (r.1.val : ℤ) = 0)
    have e2 : r.2.val = 0 := by
      obtain ⟨k, hk⟩ := h2; have : (r.2.val : ℤ) < 164 := by exact_mod_cast v2
      have : 0 ≤ (r.2.val : ℤ) := by positivity
      have : k = 0 := by omega
      subst this; exact_mod_cast (by rw [hk]; ring : (r.2.val : ℤ) = 0)
    exact Prod.ext ((ZMod.val_eq_zero _).1 e1) ((ZMod.val_eq_zero _).1 e2)
  · rintro rfl; simp

lemma Ψ_zero : Ψn 41 (0 : ZZ) = 0 := by
  rw [Ψ_eq]; simp [rA, show Φi 0 0 = 0 by decide]

lemma notMem_of_Ψ {r : ZZ} (h : Ψn 41 r ≠ 0) : zp N4 r ∉ Lg.lattice := by
  rw [zp_mem_iff]; rintro rfl; exact h Ψ_zero

lemma Estar_zp_gm_uZ {r : ZZ} (hr : zp N4 r ∉ Lg.lattice) (j : Fin 4) :
    Estar (zp N4 (gm r (uZ j))) = conj (uC j) * Estar (zp N4 r) := by
  have hl := zp_gm_uZ r j
  have hu : uC j * zp N4 r ∉ Lg.lattice := by
    intro h; apply hr
    fin_cases j
    · simpa [uC] using h
    · simpa [uC] using (I_mul_mem_iff _).1 h
    · simpa [uC] using neg_mem h
    · have : I * zp N4 r ∈ Lg.lattice := by simpa [uC] using neg_mem h
      exact (I_mul_mem_iff _).1 this
  rw [show zp N4 (gm r (uZ j)) = uC j * zp N4 r + (zp N4 (gm r (uZ j)) - uC j * zp N4 r) by ring,
    Estar_add hu hl, Estar_uC]

/-- The main sum. -/
def S : ℂ := ∑ p : ZZ, Ψn 41 p * Estar (zp N4 p)

/-- `T(β) = jw(β) u_β S`. -/
theorem T_eq (β : ZZ) (hodd : (rA β).1 + (rA β).2 = 1 ∨ (rA β).1 + (rA β).2 = 3)
    (h41 : jw 41 (rB β) ≠ 0) (hinj : Function.Injective fun p ↦ gm p β) :
    ∑ p : ZZ, Ψn 41 p * Estar (zp N4 (gm p β)) =
      jw 41 (rB β) * uC (tab (rA β).1 (rA β).2) * S := by
  set j := tab (rA β).1 (rA β).2
  set M := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)
  have h1 : ∑ p : ZZ, Ψn 41 p * Estar (zp N4 (gm p β)) =
      jw 41 (rB β) * ∑ q : ZZ, Ψn 41 (gm q (uZ j)) * Estar (zp N4 q) := by
    rw [Finset.mul_sum]
    have hM := M.sum_comp (fun q ↦ jw 41 (rB β) * (Ψn 41 (gm q (uZ j)) * Estar (zp N4 q)))
    rw [← hM]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hMp : M p = gm p β := rfl
    rw [hMp, Ψ_twist β hodd h41 p]; ring
  have hV : Function.Bijective fun r : ZZ ↦ gm r (uZ (jbar j)) := by
    refine ⟨fun r r' h ↦ ?_, fun q ↦ ⟨gm q (uZ j), gm_jbar_uZ q j⟩⟩
    have := congrArg (fun x ↦ gm x (uZ j)) h
    simpa [gm_uZ_jbar] using this
  set V := Equiv.ofBijective _ hV
  have h2 : ∑ q : ZZ, Ψn 41 (gm q (uZ j)) * Estar (zp N4 q) =
      ∑ r : ZZ, Ψn 41 r * (uC j * Estar (zp N4 r)) := by
    have hV' := V.sum_comp (fun q ↦ Ψn 41 (gm q (uZ j)) * Estar (zp N4 q))
    rw [← hV']
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hVr : V r = gm r (uZ (jbar j)) := rfl
    rw [hVr, gm_uZ_jbar]
    by_cases hr : Ψn 41 r = 0
    · simp [hr]
    · rw [Estar_zp_gm_uZ (notMem_of_Ψ hr), conj_uC_jbar]
  rw [h1, h2, S, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-! ### Conjugation `p ↦ (p₁, ε p₂)` -/

lemma eps_sq_cast {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {R : Type*} [CommRing R] : (ε : R) ^ 2 = 1 := by
  rcases hε with rfl | rfl <;> simp

lemma cje_cje {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (p : ZZ) : cje ε (cje ε p) = p := by
  simp only [cje, ← mul_assoc, ← sq, eps_sq_cast hε, one_mul]

lemma Ψ_cje {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (p : ZZ) : Ψn 41 (cje ε p) = Ψn 41 p := by
  rcases hε with rfl | rfl
  · simp [cje]
  · rw [Ψ_eq, Ψ_eq]
    have hA : rA (cje (-1) p) = ((rA p).1, -(rA p).2) := by simp [rA, cje, map_neg]
    have hB : rB (cje (-1) p) = ((rB p).1, -(rB p).2) := by simp [rB, cje, map_neg]
    have hΦ : ∀ a b : ZMod 4, Φi a (-b) = Φi a b := by decide
    rw [hA, hB, hΦ, jw_eq, jw_eq]
    simp only [neg_sq]

lemma sum_cje {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (F : ZZ → ℂ) :
    ∑ p : ZZ, Ψn 41 p * F (cje ε p) = ∑ p : ZZ, Ψn 41 p * F p := by
  let e : ZZ ≃ ZZ := (Function.Involutive.toPerm (cje ε) (cje_cje hε))
  have h := e.sum_comp (fun q ↦ Ψn 41 q * F q)
  rw [← h]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  show Ψn 41 p * F (cje ε p) = Ψn 41 (cje ε p) * F (cje ε p)
  rw [Ψ_cje hε]

/-! ### Consequences of injectivity -/

lemma rA_zero : rA (0 : ZZ) = 0 := by simp [rA]
lemma rB_zero : rB (0 : ZZ) = 0 := by simp [rB]

lemma gm_zero_left (β : ZZ) : gm 0 β = 0 := by simp [gm]
lemma cje_zero (ε : ℤ) : cje ε (0 : ZZ) = 0 := by simp [cje]

lemma hodd_of_inj {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {β : ZZ}
    (hinj : Function.Injective fun p ↦ gm (cje ε p) β) :
    (rA β).1 + (rA β).2 = 1 ∨ (rA β).1 + (rA β).2 = 3 := by
  by_contra h
  have h' : (rA β).1 + (rA β).2 = 0 ∨ (rA β).1 + (rA β).2 = 2 := by
    have key : ∀ x : ZMod 4, ¬(x = 1 ∨ x = 3) → x = 0 ∨ x = 2 := by decide
    exact key _ h
  set p0 : ZZ := (82, 82)
  have hp0 : p0 ≠ 0 := by
    intro h0
    have := congrArg (fun x : ZZ ↦ cA x.1) h0
    simp only [p0, Prod.fst_zero, map_zero] at this
    exact absurd this (by rw [map_ofNat]; decide)
  have he : (ε : ZMod 4) = 1 ∨ (ε : ZMod 4) = 3 := by
    rcases hε with rfl | rfl
    · left; simp
    · right; simp; decide
  apply hp0
  apply hinj
  simp only [cje_zero, gm_zero_left]
  apply eq_of_rA_rB
  · rw [rA_gm, rA_zero]
    have hrA : rA (cje ε p0) = (2, (ε : ZMod 4) * 2) := by
      simp only [rA, cje, p0, map_mul, map_intCast, map_ofNat, show (82 : ZMod 4) = 2 by decide]
    rw [hrA]
    have key : ∀ e b1 b2 : ZMod 4, (e = 1 ∨ e = 3) → (b1 + b2 = 0 ∨ b1 + b2 = 2) →
        gm4 (2, e * 2) (b1, b2) = 0 := by decide
    exact key _ _ _ he h'
  · rw [rB_gm, rB_zero]
    have hrB : rB (cje ε p0) = (0, 0) := by
      simp only [rB, cje, p0, map_mul, map_ofNat, show (82 : ZMod 41) = 0 by decide, mul_zero]
    rw [hrB]; simp [gm41]

lemma h41_of_inj {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {β : ZZ}
    (hinj : Function.Injective fun p ↦ gm (cje ε p) β) : jw 41 (rB β) ≠ 0 := by
  rw [jw_ne_zero_iff]
  intro hN
  have e41 : ((ε : ZMod 41)) ^ 2 = 1 := eps_sq_cast hε
  have hc4 : (cA (4 : ZMod N4) : ZMod 4) = 0 := by rw [map_ofNat]; decide
  have hc4' : (cB (4 : ZMod N4) : ZMod 41) ≠ 0 := by rw [map_ofNat]; decide
  by_cases hb : rB β = 0
  · set p0 : ZZ := (4, 0)
    have hp0 : p0 ≠ 0 := by
      intro h0; have := congrArg (fun x : ZZ ↦ cB x.1) h0
      simp only [p0, Prod.fst_zero, map_zero] at this; exact hc4' this
    apply hp0; apply hinj
    simp only [cje_zero, gm_zero_left]
    apply eq_of_rA_rB
    · rw [rA_gm, rA_zero]; simp [rA, cje, p0, hc4, gm4]
    · rw [rB_gm, rB_zero, hb]; simp [gm41]
  · set p0 : ZZ := (4 * β.1, -(ε : ZMod N4) * 4 * β.2)
    have hp0 : p0 ≠ 0 := by
      intro h0
      apply hb
      have h1 := congrArg (fun x : ZZ ↦ cB x.1) h0
      have h2 := congrArg (fun x : ZZ ↦ cB x.2) h0
      simp only [p0, Prod.fst_zero, Prod.snd_zero, map_zero, map_mul, map_neg, map_intCast] at h1 h2
      have hε0 : (ε : ZMod 41) ≠ 0 := by intro h; rw [h] at e41; simp at e41
      have b1 : cB β.1 = 0 := (mul_eq_zero.1 h1).resolve_left hc4'
      have b2 : cB β.2 = 0 := by
        rcases mul_eq_zero.1 h2 with h | h
        · rcases mul_eq_zero.1 h with h | h
          · exact absurd (neg_eq_zero.1 h) hε0
          · exact absurd h hc4'
        · exact h
      simp [rB, b1, b2]
    apply hp0; apply hinj
    simp only [cje_zero, gm_zero_left]
    apply eq_of_rA_rB
    · rw [rA_gm, rA_zero]
      simp [rA, cje, p0, hc4, gm4]
    · rw [rB_gm, rB_zero]
      simp only [rB, cje, p0, gm41, map_mul, map_neg, map_intCast]
      simp only [rB] at hN
      ext
      · show cB (4 : ZMod N4) * cB β.1 * cB β.1 -
          (ε : ZMod 41) * (-(ε : ZMod 41) * cB (4 : ZMod N4) * cB β.2) * cB β.2 = 0
        linear_combination cB (4 : ZMod N4) * hN + cB (4 : ZMod N4) * (cB β.2) ^ 2 * e41
      · show cB (4 : ZMod N4) * cB β.1 * cB β.2 +
          (ε : ZMod 41) * (-(ε : ZMod 41) * cB (4 : ZMod N4) * cB β.2) * cB β.1 = 0
        linear_combination -cB (4 : ZMod N4) * cB β.1 * cB β.2 * e41

/-! ### The twisted slope sums -/

lemma zi_lattice_mul (a b : ℤ) : (164 : ℂ) * zi a b ∈ Lg.lattice := by
  rw [mem_lattice_iff]; exact ⟨a, b, by rw [zi]; field_simp⟩

lemma not_dvd_of_jw {q : ZZ} (h : jw 41 (rB q) ≠ 0) :
    ¬ (41 : ℤ) ∣ ((q.1.val : ℕ) : ℤ) ^ 2 + ((q.2.val : ℕ) : ℤ) ^ 2 := by
  rw [jw_ne_zero_iff] at h
  intro hd
  apply h
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd
    (((q.1.val : ℕ) : ℤ) ^ 2 + ((q.2.val : ℕ) : ℤ) ^ 2) 41).2 hd
  simp only [rB, cB_apply]
  push_cast at this
  exact this

theorem sum_twist {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {β : ZZ}
    (hinj : Function.Injective fun p ↦ gm (cje ε p) β) :
    ∑ p : ZZ, Ψn 41 p * Ysum ε (zp N4 (gm (cje ε p) β)) =
      -164 / vS * (jw 41 (rB β) * uC (tab (rA β).1 (rA β).2) * S) := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hodd := hodd_of_inj hε hinj
  have h41 := h41_of_inj hε hinj
  have hinj' : Function.Injective fun p ↦ gm p β := by
    intro p q h
    have := @hinj (cje ε p) (cje ε q) (by simpa only [cje_cje hε] using h)
    simpa only [cje_cje hε] using congrArg (cje ε) this
  have step1 : ∀ p : ZZ, Ψn 41 p * Ysum ε (zp N4 (gm (cje ε p) β)) =
      Ψn 41 p * (-164 * Estar (zp N4 (gm (cje ε p) β)) / vS) := by
    intro p
    by_cases hp : Ψn 41 p = 0
    · simp [hp]
    set q := gm (cje ε p) β
    have hjq : jw 41 (rB q) ≠ 0 := by
      have hp' : Ψn 41 (cje ε p) ≠ 0 := by rwa [Ψ_cje hε]
      rw [Ψ_eq] at hp'
      simp only [q, rB_gm, jw_gm]
      exact mul_ne_zero (right_ne_zero_of_mul hp') h41
    rw [Ysum_eq hε2 (by rw [zp_eq]; exact zi_lattice_mul _ _)
      (fun t ↦ by rw [zp_eq]; exact cond_notMem hε2 (not_dvd_of_jw hjq))]
  rw [Finset.sum_congr rfl fun p _ ↦ step1 p]
  have step2 := sum_cje hε (fun q ↦ Estar (zp N4 (gm q β)))
  have e : ∑ p : ZZ, Ψn 41 p * (-164 * Estar (zp N4 (gm (cje ε p) β)) / vS) =
      -164 / vS * ∑ p : ZZ, Ψn 41 p * Estar (zp N4 (gm (cje ε p) β)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_; ring
  rw [e, step2, T_eq β hodd h41 hinj']

/-! ### `S` is real and `L(E₄₁, 1) = S / 164` -/

lemma Ψ_conj (p : ZZ) : conj (Ψn 41 p) = Ψn 41 p := by
  rw [Ψ_eq, jw_eq]
  simp only [map_mul, map_intCast]

lemma conj_S : conj S = S := by
  rw [S, map_sum]
  have h := sum_cje (ε := -1) (Or.inr rfl) (fun q ↦ Estar (zp N4 q))
  rw [← h]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_mul, Ψ_conj, ← Estar_conj]
  by_cases hp : Ψn 41 p = 0
  · simp [hp]
  have hz := notMem_of_Ψ hp
  have hcz : conj (zp N4 p) ∉ Lg.lattice := fun h ↦ hz (by simpa using conj_mem h)
  have hl : zp N4 (cje (-1) p) - conj (zp N4 p) ∈ Lg.lattice := by
    have e : conj (zp N4 p) = zi ((p.1.val : ℕ) : ℤ) (-((p.2.val : ℕ) : ℤ)) := by
      rw [zp_eq]
      simp only [zi, map_div₀, map_add, map_mul, map_intCast, conj_I, map_ofNat]
      push_cast; ring
    rw [e, ← neg_sub]
    refine neg_mem (zi_sub_zp ?_ ?_)
    · simp [cje]
    · simp [cje]
  have hE : Estar (zp N4 (cje (-1) p)) = Estar (conj (zp N4 p)) := by
    rw [show zp N4 (cje (-1) p) = conj (zp N4 p) + (zp N4 (cje (-1) p) - conj (zp N4 p)) by ring,
      Estar_add hcz hl]
  rw [hE]

lemma S_eq_re : S = ((S.re : ℝ) : ℂ) := by
  have h := conj_S
  rw [Complex.conj_eq_iff_re] at h
  exact h.symm

theorem Ln_one_eq_S (hsq : Squarefree 41) (hn : Odd 41) : Family.Ln 41 hsq hn 1 = S / 164 := by
  rw [Ln_one_eq_sum_re hsq hn]
  have e : ∑ p : ZZ, Ψn 41 p * (((Estar (zp N4 p)).re : ℝ) : ℂ) = ((S.re : ℝ) : ℂ) := by
    rw [S, Complex.re_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Ψ_eq, jw_eq]
    set a : ℤ := Φi (rA p).1 (rA p).2
    set b : ℤ := quadraticChar (ZMod 41) ((rB p).1 ^ 2 + (rB p).2 ^ 2)
    have e1 : (a : ℂ) * (b : ℂ) = (((a * b : ℤ) : ℝ) : ℂ) := by push_cast; ring
    rw [e1, Complex.re_ofReal_mul]; push_cast; ring
  rw [e, ← S_eq_re]
  push_cast; ring

end BSDTrackA.WSum
