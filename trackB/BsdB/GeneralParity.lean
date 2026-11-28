import BsdB.MonskyCount
import BsdB.ParityFinite

/-!
# Track B: parity for every odd squarefree congruent-number curve, unconditionally

For `E_n : y² = x³ - n²x` with `n` odd and squarefree:

* `ECN_selmer_parity`: `#Sel⁽²⁾(E_n) = 2^d` with `d ≡ 0 (mod 2)` iff `n ≡ 1, 3 (mod 8)`
  (Monsky's matrix, `MonskyCount`).
* `ECN_parity`: with `k = ord_{s=1} L(E_n, s)` (finite) and `#Ш(E_n)[2] = 2^t` (the index of the
  descent image in `Sel⁽²⁾`), `rank E_n(ℚ) + t ≡ k (mod 2)`.

This holds for every rank. With Cassels–Tate (`t` even) it is the parity conjecture for this
family; it is not proven here, so the statement keeps `t`.
-/

open Complex Filter Topology BSDTrackA BSDTrackA.Family WeierstrassCurve

namespace BsdB.GeneralParity

variable {n : ℕ}

/-- **2-Selmer parity for `E_n`, `n` odd squarefree.** -/
theorem ECN_selmer_parity (hn : Squarefree n) (hodd : Odd n) :
    ∃ d : ℕ, Nat.card (MonskySelmer.SelN hn) = 2 ^ d ∧ (Even d ↔ (n % 8 = 1 ∨ n % 8 = 3)) :=
  ⟨_, MonskyCount.card_selmer2_eq hn hodd, MonskyCount.even_dim_iff hn hodd⟩

/-- **Parity for every odd squarefree `n`**: `rank E_n(ℚ) + dim_{𝔽₂} Ш(E_n)[2] ≡
ord_{s=1} L(E_n, s) (mod 2)`, with `#Ш[2] = 2^t` read as the index of the descent image in
the 2-Selmer group and `ord` finite. -/
theorem ECN_parity (hn : Squarefree n) (hodd : Odd n) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∀ z : ℂ, 3 / 2 < z.re → (BsdB.ECN n).LSeries z = L z) ∧
      ∃ k t : ℕ, analyticOrderAt L 1 = k ∧
        ((descentHom (BsdB.ECN n) 0 (n : ℚ) (-(n : ℚ)) (BsdB.ECN_isRoots n) two_ne_zero
          (BsdB.CNLocal.ECN_ne₁₂ hn) (BsdB.CNLocal.ECN_ne₁₃ hn)
          (BsdB.CNLocal.ECN_ne₂₃ hn)).range.addSubgroupOf
          (MonskySelmer.SelN hn)).index = 2 ^ t ∧
        (Even (Module.finrank ℤ (BsdB.ECN n).toAffine.Point + t) ↔ Even k) := by
  obtain ⟨d, hd, hpar⟩ := ECN_selmer_parity hn hodd
  obtain ⟨L, hL, hLS, hord⟩ := OrderParity.ECN_order_even_or_odd hn hodd
  have hne := ParityFinite.order_ne_top hn hodd hL hLS
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hne
  have hform := Selmer.two_pow_rank_add_two_mul_index (BsdB.ECN_isRoots n)
    (BsdB.CNLocal.ECN_ne₁₂ hn) (BsdB.CNLocal.ECN_ne₁₃ hn) (BsdB.CNLocal.ECN_ne₂₃ hn)
  rw [hd] at hform
  set r := Module.finrank ℤ (BsdB.ECN n).toAffine.Point
  set idx := ((descentHom (BsdB.ECN n) 0 (n : ℚ) (-(n : ℚ)) (BsdB.ECN_isRoots n) two_ne_zero
    (BsdB.CNLocal.ECN_ne₁₂ hn) (BsdB.CNLocal.ECN_ne₁₃ hn)
    (BsdB.CNLocal.ECN_ne₂₃ hn)).range.addSubgroupOf (MonskySelmer.SelN hn)).index
  obtain ⟨t, -, ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left _ hform)
  rw [ht, ← pow_add] at hform
  have hrt : r + 2 + t = d := Nat.pow_right_injective (le_refl 2) hform
  refine ⟨L, hL, hLS, k, t, hk.symm, ht, ?_⟩
  rw [hord k hk.symm, ← hpar, ← hrt]
  constructor
  · rintro ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
  · rintro ⟨m, hm⟩; exact ⟨m - 1, by omega⟩

end BsdB.GeneralParity
