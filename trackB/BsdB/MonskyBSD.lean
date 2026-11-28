import BsdB.GeneralParity
import BSDTrackA.ConditionalSelmer2

/-!
# Monsky's matrix and the rank part of BSD for `E_n` (`n` odd squarefree)

* `rank_add_le`: `rank E_n(ℚ) + 2 ≤ dim ker S(n)` (any rank).
* `bsdRank_ECN_of_kernel`: if `dim ker S(n) ≤ r + 2` (a finite 𝔽₂-linear-algebra condition on the
  Legendre symbols of the primes of `n`), `ord_{s=1} L(E_n, s) = r`, and `E_n(ℚ)` has `r`
  independent points, then the rank part of BSD holds for `E_n`. Via Track A's
  `bsdRank_of_selmer2_bound`.
-/

open BSDTrackA Module

namespace BsdB.MonskyBSD

open MonskyMatrix MonskySelmer

variable {n : ℕ}

theorem rank_add_le (hn : Squarefree n) (hodd : Odd n) :
    finrank ℤ (BsdB.ECN n).toAffine.Point + 2 ≤ finrank (ZMod 2) (AltRank.rad (bil (SM n))) := by
  have h := Selmer.two_pow_rank_add_two_le (ECN_isRoots n) (CNLocal.ECN_ne₁₂ hn)
    (CNLocal.ECN_ne₁₃ hn) (CNLocal.ECN_ne₂₃ hn)
  rw [MonskyCount.card_selmer2_eq hn hodd] at h
  exact (Nat.pow_le_pow_iff_right (le_refl 2)).1 h

lemma isElliptic_ECN (hn0 : n ≠ 0) : (BsdB.ECN n).IsElliptic :=
  ⟨by rw [ECN_Δ]; exact Ne.isUnit (by exact_mod_cast (by positivity : 2 ^ 6 * n ^ 6 ≠ 0))⟩

theorem bsdRank_ECN_of_kernel (hn : Squarefree n) (hodd : Odd n) (r : ℕ)
    (hker : finrank (ZMod 2) (AltRank.rad (bil (SM n))) ≤ r + 2)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hL : ∀ s : ℂ, 3 / 2 < s.re → f s = (BsdB.ECN n).LSeries s)
    (hord : analyticOrderAt f 1 = (r : ℕ∞))
    (hpts : ∃ P : Fin r → (BsdB.ECN n).toAffine.Point, LinearIndependent ℤ P) :
    BSDRank (BsdB.ECN n) := by
  have := isElliptic_ECN (n := n) (by rintro rfl; exact not_squarefree_zero hn)
  refine bsdRank_of_selmer2_bound (BsdB.ECN n) (ECN_isRoots n) (CNLocal.ECN_ne₁₂ hn)
    (CNLocal.ECN_ne₁₃ hn) (CNLocal.ECN_ne₂₃ hn) r f hf hL hord hpts ?_
  rw [MonskyCount.card_selmer2_eq hn hodd]
  exact Nat.pow_le_pow_right (by norm_num) hker

end BsdB.MonskyBSD
