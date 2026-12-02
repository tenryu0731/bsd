import Mathlib

/-!
# Multiplicity one over a division ring (A-58)

Campaign A-58 (ticket `bsd-research/review/S-55-tickets.md` §1, project files; write-up
`bsd-research/review/A-58-division.md`).

Setting (not formalised). Let `G = Gal(L/ℚ)` be finite, `ρ` an irreducible representation of `G`
whose Schur index over `ℚ_p` is `d`, `W` the corresponding simple `ℚ_p[G]`-module and
`D = End_G(W)`, a division algebra of index `d` over `ℚ_p(χ_ρ)`. For an elliptic curve `E/ℚ`
with good ordinary reduction at `p` and `L ∩ ℚ_∞ = ℚ`, the `ρ`-part
`M = Hom_G(W, X(E/Lℚ_∞) ⊗ ℚ_p)` of the Iwasawa module is a right `D`-module and `γ - 1 = T`
acts `D`-linearly. Over `ℚ̄_p` the Jordan type of `T` on the multiplicity space of `ρ` is the
Jordan type of `T` on `M` over `D` with every part repeated `d` times. In particular, if
`ord_T char(X^ρ) = d` (the smallest nonzero value), the `T`-primary part of `M` is one-dimensional
over `D`, and then `T` acts on it as zero: no Jordan block, so the `ρ`-part of the Selmer corank
equals `d` (the `ρ`-part of `Sch^Sel`).

This file proves the linear-algebra core (Mathlib only, no hypotheses):
* `eq_zero_of_isNilpotent_of_span_one`: a nilpotent `D`-linear endomorphism of a `D`-module
  spanned by one nonzero vector is zero (`f v = c • v` with `c` nilpotent, and `D` has no
  nonzero nilpotents);
* `eq_zero_of_isNilpotent_of_finrank_eq_one`: the same with `finrank D V = 1`;
* `finrank_eq_one_of_finrank_eq` and `eq_zero_of_isNilpotent_of_finrank_eq`: the version counted
  over a field `K` under `D` (`dim_K V = dim_K D` forces `dim_D V = 1`);
* `finrank_dvd_of_division`: `dim_K D ∣ dim_K V` (the divisibility of multiplicities by the
  Schur index, the classical fact behind the lemma);
* `corank_eq_ord_of_dvd`: the arithmetic shadow used in A-58: if the Selmer corank `r` is a
  positive multiple of `d` and `r ≤ e = d` then `r = e`.

Honest scope. The last item shows that, once the divisibility `d ∣ r` is known, the lemma
"`ord_T = d ⇒` no Jordan block" is the trivial rank-one case `r = 1` read over `D`; it is the
mechanism D (multiplicity one) of principle 38 with multiplicities counted over `D`, not a new
mechanism. It says nothing about the trivial representation (`d = 1`), i.e. about `E/ℚ` itself.
-/

namespace BsdB.DivisionMultiplicity

section Core

variable {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module D V]

/-- A nilpotent `D`-linear endomorphism of a `D`-module spanned by one nonzero vector is zero. -/
theorem eq_zero_of_isNilpotent_of_span_one {v : V} (hv : v ≠ 0)
    (hspan : ∀ w : V, ∃ c : D, c • v = w) (f : V →ₗ[D] V) (hf : IsNilpotent f) : f = 0 := by
  obtain ⟨c, hc⟩ := hspan (f v)
  have hpow : ∀ n : ℕ, (f ^ n) v = c ^ n • v := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, one_smul] <;> rfl
    | succ k ih =>
      have hstep : (f ^ (k + 1)) v = f ((f ^ k) v) := by rw [pow_succ'] <;> rfl
      rw [hstep, ih, LinearMap.map_smul, ← hc, smul_smul, ← pow_succ]
  obtain ⟨n, hn⟩ := hf
  have h0 : c ^ n • v = 0 := by rw [← hpow n, hn, LinearMap.zero_apply]
  have hcn : c ^ n = 0 := by
    by_contra hne
    apply hv
    calc v = (c ^ n)⁻¹ • (c ^ n • v) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = 0 := by rw [h0, smul_zero]
  have hc0 : c = 0 := (pow_eq_zero_iff'.mp hcn).1
  have hfv : f v = 0 := by rw [← hc, hc0, zero_smul]
  refine LinearMap.ext fun w => ?_
  obtain ⟨a, rfl⟩ := hspan w
  rw [LinearMap.map_smul, hfv, smul_zero, LinearMap.zero_apply]

/-- A nilpotent `D`-linear endomorphism of a one-dimensional `D`-module is zero. -/
theorem eq_zero_of_isNilpotent_of_finrank_eq_one (h : Module.finrank D V = 1)
    (f : V →ₗ[D] V) (hf : IsNilpotent f) : f = 0 := by
  obtain ⟨v, hv, hspan⟩ := (finrank_eq_one_iff' (K := D) (V := V)).mp h
  exact eq_zero_of_isNilpotent_of_span_one hv hspan f hf

end Core

section OverField

variable {K D V : Type*} [Field K] [DivisionRing D] [AddCommGroup V] [Module D V]
  [Module K D] [Module K V] [IsScalarTower K D V]

/-- Multiplicities are divisible by the dimension of the division algebra:
`dim_K D ∣ dim_K V`. -/
theorem finrank_dvd_of_division : Module.finrank K D ∣ Module.finrank K V :=
  Dvd.intro _ (Module.finrank_mul_finrank K D V)

/-- If `dim_K V = dim_K D > 0` then `V` is one-dimensional over `D`. -/
theorem finrank_eq_one_of_finrank_eq (hD : 0 < Module.finrank K D)
    (h : Module.finrank K V = Module.finrank K D) : Module.finrank D V = 1 := by
  have hmul := Module.finrank_mul_finrank K D V
  rw [h] at hmul
  exact Nat.eq_of_mul_eq_mul_left hD (by rw [hmul, mul_one])

/-- The form used in A-58: if the `K`-dimension of the `D`-module `V` equals that of `D`
(the smallest nonzero value allowed by `finrank_dvd_of_division`), every nilpotent `D`-linear
endomorphism of `V` is zero. -/
theorem eq_zero_of_isNilpotent_of_finrank_eq (hD : 0 < Module.finrank K D)
    (h : Module.finrank K V = Module.finrank K D) (f : V →ₗ[D] V) (hf : IsNilpotent f) :
    f = 0 :=
  eq_zero_of_isNilpotent_of_finrank_eq_one (finrank_eq_one_of_finrank_eq hD h) f hf

end OverField

/-- The arithmetic shadow of the lemma: the Selmer corank `r` of the `ρ`-part is a positive
multiple of the Schur index `d` and at most `e = ord_T char`; if `e = d` then `r = e`
(no Jordan block). For `d = 1` this is the rank-one case. -/
theorem corank_eq_ord_of_dvd {d r e : ℕ} (hd : d ∣ r) (hr : 0 < r) (hle : r ≤ e) (he : e = d) :
    r = e := by
  subst he
  exact le_antisymm hle (Nat.le_of_dvd hr hd)

end BsdB.DivisionMultiplicity
