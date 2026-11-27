import BSDTrackA.BSDFamily
import BsdB.Tunnell

/-!
# Track B: Tunnell's criterion implies the BSD rank statement for every prime `p ≡ 3 (mod 8)`

`TunnellCriterion` is the "only if" half of Tunnell's theorem (proved by Tunnell in 1983 from
Waldspurger's theorem, not formalized here). It is a **hypothesis** of the theorem below, not
an axiom: for every odd square-free `n`, `L(E_n, 1) = 0` forces `A(n) = 2 B(n)`.

Combining
* Track A's `bsdRank_ECN_iff` (`BSDRank (E_p) ↔ L(E_p, 1) ≠ 0`, using the rank-0 descent), and
* `tunnellA_ne_two_mul_tunnellB` (`A(p) ≠ 2 B(p)`, proved here by counting mod 8),

the BSD rank statement holds for the whole family once Tunnell's criterion is available.
-/

namespace BsdB

open BSDTrackA

/-- The "only if" half of Tunnell's theorem for odd square-free `n`: if the (entire
continuation of) Mathlib's `L`-series of `y² = x³ - n²x` vanishes at `s = 1`, then
`A(n) = 2 B(n)`. The continuation is any entire function agreeing with `LSeries` on
`Re s > 3/2` (it is unique, and exists by Track A's `ECN_analytic`). -/
def TunnellCriterion : Prop :=
  ∀ n : ℕ, Squarefree n → Odd n → ∀ f : ℂ → ℂ, Differentiable ℂ f →
    (∀ s : ℂ, 3 / 2 < s.re → f s = (ECN n).LSeries s) → f 1 = 0 →
      tunnellA n = 2 * tunnellB n

/-- **Tunnell's criterion ⇒ BSD (rank part) for `y² = x³ - p²x`, every prime `p ≡ 3 (mod 8)`.** -/
theorem bsdRank_ECN_of_tunnell (hT : TunnellCriterion) {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3) :
    BSDRank (ECN p) := by
  have hsq := hp.squarefree
  have hn := hp.odd_of_ne_two (by rintro rfl; norm_num at h8)
  refine (bsdRank_ECN_iff hp h8).mpr fun h0 ↦ tunnellA_ne_two_mul_tunnellB hp h8 ?_
  exact hT p hsq hn _ (Family.differentiable_Ln hsq hn)
    (fun s hs ↦ (LSeries_ECN_eq_Ln hsq hn hs).symm) h0

end BsdB
