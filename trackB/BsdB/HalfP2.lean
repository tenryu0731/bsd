import BsdB.Pencil

/-!
# B150: the "half P2" principle — an injective cycle class into a pencil gives `rank ≤ ord`

Abstract form of the algebraic part of Kato's proof of `rank E(ℚ) ≤ ord L_p`
(Kummer map + Jordan inequality + divisibility of the analytic function by the algebraic
characteristic function):

* `W` (points ⊗ K) injects into `ker A₀` of a pencil `A₀ + X A₁` (Kummer map / cycle class);
* `det (A₀ + X A₁) ∣ L` (Euler system + reciprocity law);

then `dim W ≤ ord_{X=0} L`.  No positivity is needed.  For the complex `L(E, s)` the missing
input is the pencil itself (a family over the `s`-direction), see `trackB/iwasawa-R-prototype.md`.
(Methods log B150.)
-/

namespace BsdB.HalfP2

open Module Polynomial BsdB.Pencil

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W]

theorem rank_le_ord {ι : Type*} [Fintype ι] [DecidableEq ι] (b c : Basis ι K V)
    (A₀ A₁ : V →ₗ[K] V) (ι' : W →ₗ[K] LinearMap.ker A₀) (hι : Function.Injective ι')
    (L : K[X]) (hL : L ≠ 0) (hdiv : (pencil b c A₀ A₁).det ∣ L) :
    finrank K W ≤ L.rootMultiplicity 0 := by
  have h1 : finrank K W ≤ finrank K (LinearMap.ker A₀) :=
    LinearMap.finrank_le_finrank_of_injective hι
  have h2 : X ^ finrank K (LinearMap.ker A₀) ∣ L :=
    (X_pow_dvd_det_pencil b c A₀ A₁).trans hdiv
  have h3 : finrank K (LinearMap.ker A₀) ≤ L.rootMultiplicity 0 := by
    rw [le_rootMultiplicity_iff hL]; simpa using h2
  exact h1.trans h3

end BsdB.HalfP2
