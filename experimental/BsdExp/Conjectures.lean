import Mathlib
import BSDTrackA.Statement
import BSDTrackA.TwistOrbit
import BsdExp.RealizationAxioms
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.PowerSeries.Order

/-!
# Conjectures used as hypotheses in the experimental zone

Every unproven statement that an experimental theorem relies on is stated here once, as a
`def … : Prop` in the namespace `BsdExp.Conj`, and is used **only as a hypothesis** of a theorem
(`theorem foo (hX : Conj.X) : …`). Declaring it as an `axiom` is forbidden here as everywhere
else; `tools/AxiomScan.lean` scans this library too.

Each definition carries its ledger ID (`[AS-nn]`) from `bsd-research/assumptions-ledger.md`
(project files), which records the source of the statement, its strength
(known but not formalised / open / BSD-hard) and the experimental theorems that use it.

Rules (see `experimental/README.md`):
* State the conjecture as in the literature, with a reference in the docstring. A statement of
  our own (a working hypothesis, not a published conjecture) is marked `[hypothesis]`.
* Use Mathlib's definitions and the main-line ones (`BSDTrackA.mwRank`, `BSDTrackA.BSDRank`).
  Do not weaken or reshape a conjecture to make it easier to use.
-/

open WeierstrassCurve TensorProduct

namespace BsdExp.Conj

/-- **[AS-01] The (weak) BSD conjecture, rank part**, exactly the main-line statement
`BSDTrackA.BSDConjecture`: for every elliptic curve over `ℚ`, the L-series has an entire
continuation whose order of vanishing at `s = 1` is the Mordell–Weil rank. Strength: BSD itself.
Used to record consequences of BSD (`BSD ⇒ X`) and as the target of `X ⇒ BSD` statements. -/
def BSD : Prop := BSDTrackA.BSDConjecture

/-- **[AS-02] The parity conjecture (analytic form)**: for every elliptic curve `W/ℚ` there is an
entire continuation `f` of the L-series whose order of vanishing at `s = 1` is finite and has the
same parity as the Mordell–Weil rank. (With the functional equation, the parity of the analytic
rank is given by the root number, so this is the usual `(-1)^rank = w(E)`; see Dokchitser–
Dokchitser, Ann. of Math. 172 (2010), where it is proved for Selmer ranks, not for the rank.)
Strength: open in general (it would follow from finiteness of `Ш[p^∞]`). -/
def Parity : Prop :=
  ∀ (W : WeierstrassCurve ℚ), W.IsElliptic →
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) ∧
      ∃ n : ℕ, analyticOrderAt f 1 = (n : ℕ∞) ∧ n % 2 = BSDTrackA.mwRank W % 2

/-- `n` is a **congruent number**: the area of a right triangle with rational sides
(`a, b > 0`, `a² + b² = c²`, area `ab/2 = n`). Checked against the classical values in
`BsdExp.CongruentParity` (`6` is congruent, `1` is not). -/
def IsCongruent (n : ℕ) : Prop :=
  ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = n

/-- **[AS-03] The congruent number conjecture in the odd root-number classes**: every squarefree
`n ≡ 5, 6, 7 (mod 8)` is a congruent number. Classical (see e.g. Tunnell, Invent. Math. 72 (1983);
Tian, Camb. J. Math. 2 (2014)); known for primes `p ≡ 5, 7 (mod 8)` (Heegner, Stephens, Monsky)
and for many other `n` (Tian, Smith), open in general. References recalled from memory, not
re-checked. Squarefree is no restriction: an odd
square is `≡ 1 (mod 8)`, so `n` and its squarefree part lie in the same class.
Strength: open, implied by the parity conjecture (`BsdExp.congruent567_of_parity`). -/
def CongruentNumber567 : Prop :=
  ∀ n : ℕ, Squarefree n → (n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) → IsCongruent n

/-- **[AS-04] [hypothesis] Every elliptic curve has a central realization with surjective cycle
class** (X-02): an entire continuation `f` of `L(W, s)` and a finite-dimensional real space `V`
with `(Θ, B, μ, cl)` satisfying the axioms `(Det) (Sim) (Cl) (Inj) (Ht)` of
`Virtual.IsCentralRealization` and `(Surj)` `Virtual.ClSurj`. Our own formulation of what a
hypothetical "characteristic-zero Frobenius" would have to supply at the centre; not a published
conjecture. Strength: BSD-hard — it is *equivalent* to `[AS-01]`
(`BsdExp.Virtual.bsd_of_centralRealization`, `BsdExp.Virtual.centralRealization_of_bsd`). -/
def CentralRealization : Prop :=
  ∀ (W : WeierstrassCurve ℚ), W.IsElliptic →
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) ∧
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V) (_ : FiniteDimensional ℝ V)
        (Θ : Module.End ℝ V) (B : LinearMap.BilinForm ℝ V) (μ : ℝ)
        (cl : W.toAffine.Point →+ V),
        Virtual.IsCentralRealization W f Θ B μ cl ∧ Virtual.ClSurj Θ μ cl

/-- **[AS-05] [hypothesis] Every elliptic curve has a central realization** (X-02), without the
surjectivity axiom `(Surj)`: the "`(Σ)` half" of `[AS-04]`. Strength: equivalent to
`[AS-06] RankLeOrd` (`BsdExp.Virtual.rankLeOrd_of_sigmaRealization`,
`BsdExp.Virtual.sigmaRealization_of_rankLeOrd`). -/
def SigmaRealization : Prop :=
  ∀ (W : WeierstrassCurve ℚ), W.IsElliptic →
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) ∧
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V) (_ : FiniteDimensional ℝ V)
        (Θ : Module.End ℝ V) (B : LinearMap.BilinForm ℝ V) (μ : ℝ)
        (cl : W.toAffine.Point →+ V),
        Virtual.IsCentralRealization W f Θ B μ cl

/-- **[AS-06] The rank is at most the analytic rank**: for every elliptic curve `W/ℚ` the
L-series has an entire continuation whose order of vanishing at `s = 1` is finite and at least the
Mordell–Weil rank. One half of BSD (rank part). Known when the analytic rank is `≤ 1`
(Gross–Zagier, Kolyvagin); open in general. Strength: BSD-hard (half of `[AS-01]`). -/
def RankLeOrd : Prop :=
  ∀ (W : WeierstrassCurve ℚ), W.IsElliptic →
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) ∧
      ∃ n : ℕ, analyticOrderAt f 1 = (n : ℕ∞) ∧ BSDTrackA.mwRank W ≤ n

/-- **[AS-09] Galois invariance of central vanishing for twists (depth 0)**: for a Dirichlet
character `χ` with values in a field `E`, an embedding `j : E → ℂ` and a field endomorphism `τ`
of `E`, and entire continuations `f` of `L(W, j∘χ, s)` and `g` of `L(W, j∘τ∘χ, s)`:
`L(W, χ, 1) = 0 ↔ L(W, χ^τ, 1) = 0`. Known: Shimura's algebraicity of
`L(f, χ, 1)/(G(χ) Ω^±)` and its `Aut(ℂ)`-equivariance (Shimura; modular symbols, Manin;
citation details recalled from memory). Stated explicitly for twists of `E/ℚ` in
Fearnley–Kisilevsky–Kuwata arXiv:0711.1771 §1, §3 and David–Fearnley–Kisilevsky
arXiv:math/0406012 Lemma 3.1 (read in A-18, `bsd-research/review/A-18-giao-twist.md`). The
extension to imprimitive `χ` (extra Euler factors at `p ∣ m`, Galois-equivariant) is our own
remark.
Strength: known theorem, not formalised (Mathlib has neither modular symbols nor the continuation
of `L(W, χ, s)`). -/
def TwistCentralVanishingGalois (W : WeierstrassCurve ℚ) (m : ℕ) {E : Type*} [Field E]
    (j : E →+* ℂ) : Prop :=
  ∀ (χ : DirichletCharacter E m) (τ : E →+* E) (f g : ℂ → ℂ),
    BSDTrackA.TwistOrbit.IsTwistContinuation W (χ.ringHomComp j) f →
    BSDTrackA.TwistOrbit.IsTwistContinuation W ((χ.ringHomComp τ).ringHomComp j) g →
    (analyticOrderAt f 1 = 0 ↔ analyticOrderAt g 1 = 0)

/-- **[AS-10] Perrin-Riou's conjecture for a Dirichlet twist (`PR_χ`)**, relative to given local
data: if `L(W, χ, 1) = 0`, then the `χ`-component of the localized Kato element is nonzero iff
`L′(W, χ, 1) ≠ 0`, i.e. iff the order of vanishing at `s = 1` is exactly `1`.

The data `(K, L, M, ρ, z, ι)` stand for: `K = ℚ_p`, `L = ℚ_p(ζ_m)`, `M = H¹(ℚ_p, V_p W ⊗ ℚ_p[G])`
with the `G = (ℤ/m)ˣ`-action `ρ`, `z = res_p` of Kato's element, `ι : E → L` an embedding of the
field of values (`p ∤ m`, `p` good ordinary for `W`). Mathlib has no Galois cohomology and no
Kato element, so this identification is **not checked by Lean**: the statement is the conjecture
only when the data are the right ones. "Non-torsion" is "nonzero" since `M` is a vector space.

Source: Perrin-Riou, *Fonctions L p-adiques d'une courbe elliptique et points rationnels*,
Ann. Inst. Fourier 43 (1993) §3.3.2, for `χ = 1`; stated as Conj. 1.1 in Büyükboduk
arXiv:1511.06131. For `χ = 1` both directions are known through Gross–Zagier (Kato, Skinner–Urban,
Wan for "if"; Skinner, Skinner–Zhang, Venerucci for "only if": Büyükboduk Thm 1.2, 1.3). The
`χ`-version with `χ² ≠ 1` is our formulation (A-20); no reference states it (A-20, A-22).
Strength: open for `χ² ≠ 1` (no Gross–Zagier formula for non-self-dual twists, A-22, principle 37).
-/
def PerrinRiouChi (W : WeierstrassCurve ℚ) {m : ℕ} [NeZero m] {E : Type*} [Field E]
    (j : E →+* ℂ) {K L M : Type*} [Field K] [Field L] [Algebra K L] [AddCommGroup M]
    [Module K M] (ρ : (ZMod m)ˣ → M →ₗ[K] M) (z : M) (ι : E →+* L)
    (χ : DirichletCharacter E m) : Prop :=
  ∀ f : ℂ → ℂ, BSDTrackA.TwistOrbit.IsTwistContinuation W (χ.ringHomComp j) f →
    1 ≤ analyticOrderAt f 1 →
      (BSDTrackA.TwistOrbit.component ρ (fun g => ι (χ (g : ZMod m))) z ≠ 0 ↔
        analyticOrderAt f 1 = 1)

/-! ### The `p`-adic route (X-08): Iwasawa main conjecture, Schneider, `Ш[p^∞]`, `ord_p = ord_∞`

The objects below are not in Mathlib: `Λ = ℤ_p[[T]]` is `PowerSeries ℤ_[p]`, and the data are
* `Lp : PowerSeries ℤ_[p]`: the Mazur–Swinnerton-Dyer `p`-adic L-function of `W` at a good
  ordinary prime `p`, in the variable `T = γ - 1` (`γ = 1 + p` a topological generator of
  `Γ = Gal(ℚ_∞/ℚ)`), so that `s = 1` corresponds to `T = 0`;
* `charSeries : PowerSeries ℤ_[p]`: a generator of the characteristic ideal of the Pontryagin
  dual `X_∞` of the `p^∞`-Selmer group of `W` over the cyclotomic `ℤ_p`-extension `ℚ_∞`;
* `kummer : ℚ_p ⊗ W(ℚ) → Sel`: the Kummer map into `Sel = V_p Sel_{p^∞}(W/ℚ)`
  (`= T_p Sel_{p^∞} ⊗ ℚ_p`);
* `height`: the `ℚ_p`-bilinear extension of the cyclotomic `p`-adic height on `W(ℚ)`
  (Mazur–Tate, Schneider).
Lean checks the deductions made from these statements, **not** that the data are the true
Iwasawa-theoretic objects (as for `[AS-10]`). The known theorems that tie the data together
are collected in `BsdExp.PadicRoute.IwasawaInputs`. Ledger IDs `[AS-11]`–`[AS-24]`, `[AS-27]`,
`[AS-28]`.
-/

/-- **[AS-11] Kato's divisibility** `char_Λ(X_∞) ∣ L_p` in `Λ[1/p] = Λ ⊗_{ℤ_p} ℚ_p` (one
inclusion of the main conjecture, up to a power of `p`): `p^k · L_p = char_Λ(X_∞) · q` for some
`k : ℕ` and `q ∈ Λ`. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*,
Astérisque 295 (2004), Thm 17.4, checked against the original by F-15: (1) `X_∞` is `Λ`-torsion;
(2) `L_p ∈ Λ ⊗ ℚ` and `length_P X_∞ ≤ ord_P L_p` for every height-one prime `P ∌ p` (this is the
divisibility in `Λ[1/p]`, the form stated here); (3) for `p ≠ 2`, good `ω, γ` and the large-image
condition (12.5.2) (the image of `Gal(ℚ̄/ℚ(ζ_{p^∞}))` contains `SL₂(ℤ_p)` for some basis),
`L_p ∈ Λ` and the inequality holds at every height-one prime (the divisibility in `Λ`).
Strength: known theorem, not formalised.

L-08: until L-08 this was the integral divisibility `charSeries ∣ Lp`, which is stronger than
what Kato proves for a general `(W, p)` (walls map, literature notes, S-19). The `Λ[1/p]` form is
enough for every use: the factor `p^k` is a unit of `ℚ_p` and does not change `ord_{T=0}`
(`BsdExp.PadicRoute.order_C_mul`). The integral form implies it
(`BsdExp.PadicRoute.katoDivisibility_of_dvd`). -/
def KatoDivisibility {p : ℕ} [Fact p.Prime] (charSeries Lp : PowerSeries ℤ_[p]) : Prop :=
  ∃ (k : ℕ) (q : PowerSeries ℤ_[p]), PowerSeries.C ((p : ℤ_[p]) ^ k) * Lp = charSeries * q

/-- **[AS-12] The cyclotomic Iwasawa main conjecture** for a good ordinary `p`, in
`Λ[1/p] = Λ ⊗_{ℤ_p} ℚ_p`: `char_Λ(X_∞) = (L_p)` as ideals of `Λ[1/p]`, written as the two
divisibilities `p^k · L_p = char_Λ(X_∞) · q` (Kato, `[AS-11]`) and `p^k' · char_Λ(X_∞) = L_p · q'`
(Skinner–Urban, `[AS-27]`) with `q, q' ∈ Λ = ℤ_p[[T]]`. Kato (one divisibility) and Skinner–Urban,
Invent. Math. 195 (2014), Thm 3.33 (elliptic curves; manuscript Thm 3.6.9), a corollary of
Thm 3.29 = Thm 1 (for `f`; manuscript Thm 3.6.4): equality in `Λ ⊗ ℚ_p` under `p` odd, good
ordinary, `E[p]` irreducible, a prime `q ‖ N` with `E[p]` ramified at `q` (the other divisibility
is `[AS-27]`). Without `q ‖ N`: Yan–Zhu, Thm 5.2 (J. Algebra, DOI
10.1016/j.jalgebra.2026.01.016; `p` odd, good ordinary, `E[p]` irreducible), also in
`Λ ⊗ ℚ_p`. The integral equality needs in addition `(Im)` or an image containing `SL₂(ℤ_p)`.
Hypotheses first checked by F-18 through Jetchev–Skinner–Wan arXiv:1512.06894 Thm 7.2.1; the
Skinner–Urban manuscript read (A-32), published text not seen; the manuscript ↔ published
numbering is in `bsd-research/review/A-32-selmer-inputs.md` §1 (3.33 ↔ 3.6.9 inferred by
counting). Strength: known in many cases (for a given `(W, p)` the hypotheses can be checked),
open in general.

L-20 (L-19 finding D1): until L-20 this was the integral equality
`Ideal.span {L_p} = Ideal.span {char}` in `Λ`, stronger than what Skinner–Urban and Yan–Zhu prove.
It is now the `Λ[1/p]` form, which is by definition `[AS-11] ∧ [AS-27]`
(`BsdExp.PadicRoute.imc_iff_kato_su`); the integral form implies it
(`BsdExp.PadicRoute.imc_of_span_eq`) and not conversely (`BsdExp.PadicRoute.imc_not_integral`).
Every use reads only `ord_{T=0}` (`BsdExp.PadicRoute.order_eq_of_imc`). -/
def IMC {p : ℕ} [Fact p.Prime] (charSeries Lp : PowerSeries ℤ_[p]) : Prop :=
  KatoDivisibility charSeries Lp ∧
    ∃ (k : ℕ) (q : PowerSeries ℤ_[p]), PowerSeries.C ((p : ℤ_[p]) ^ k) * charSeries = Lp * q

/-- **[AS-13] Schneider's conjecture**: the cyclotomic `p`-adic height pairing on `W(ℚ)` is
non-degenerate (equivalently the `p`-adic regulator, the Gram determinant on a basis of
`W(ℚ)/tors`, is nonzero). Schneider, Invent. Math. 79 (1985); Mazur–Tate–Teitelbaum,
Invent. Math. 84 (1986) §II (recalled from memory). Strength: open (no case of rank `≥ 2` is known
unconditionally in general; for a given `(W, p)` it is checked by computing the regulator to
finite precision). -/
def Schneider {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℚ)
    (height : LinearMap.BilinForm ℚ_[p] (ℚ_[p] ⊗[ℤ] W.toAffine.Point)) : Prop :=
  LinearMap.BilinForm.Nondegenerate height

/-- **[AS-14] Finiteness of `Ш(W/ℚ)[p^∞]`** (O1 at `p`), in its `ℚ_p`-linear form: the Kummer map
`ℚ_p ⊗ W(ℚ) → V_p Sel_{p^∞}(W/ℚ)` is surjective. Its cokernel is `V_p Ш[p^∞]`, which vanishes iff
the cofinitely generated `ℤ_p`-module `Ш[p^∞]` is finite. Strength: open in rank `≥ 2` (for a given
`(W, p)` it can be checked by Iwasawa theory: `BsdExp.PadicRoute.sha_schneider_of_padicRankUpper`). -/
def ShaPrimaryFinite {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℚ) {Sel : Type*}
    [AddCommGroup Sel] [Module ℚ_[p] Sel]
    (kummer : ℚ_[p] ⊗[ℤ] W.toAffine.Point →ₗ[ℚ_[p]] Sel) : Prop :=
  Function.Surjective kummer

/-- **[AS-15] `W2-ord` at `p`**: `L(W, s)` has an entire continuation whose order of vanishing at
`s = 1` equals the order of vanishing of `L_p` at `T = 0`. Not stated as a separate conjecture in
the literature that we know of: it is the conjunction of BSD (rank part) and the rank part of the
`p`-adic BSD conjecture of Mazur–Tate–Teitelbaum (`ord L_p = rank`). Known when
`ord_{s=1} L(W,s) = 0` (interpolation, `[AS-19]`). (L-08 correction: X-08 wrote "known when
`ord ≤ 1`"; for `ord_{s=1} = 1` the half `ord_p ≥ 1` is known but `ord_p ≤ 1` is the non-vanishing
of the `p`-adic height of a Heegner point, `[AS-24]`, open in general.) It splits into the halves
`[AS-17]` and `[AS-18]` (`BsdExp.PadicRoute.w2Ord_iff_w2OrdLe_and_w2OrdGe`).
Strength: open; modulo `[AS-12]`–`[AS-14]` it is *equivalent* to `BSDTrackA.BSDRank W`
(`BsdExp.PadicRoute.bsdRank_of_padic`, `BsdExp.PadicRoute.w2Ord_of_bsdRank`), so BSD-hard. -/
def W2Ord {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℚ) (Lp : PowerSeries ℤ_[p]) : Prop :=
  ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) ∧
    analyticOrderAt f 1 = Lp.order

/-- **[AS-16] Upper half of the rank part of the `p`-adic BSD conjecture**: `ord_{T=0} L_p ≤ rank`.
Mazur–Tate–Teitelbaum, Invent. Math. 84 (1986) (`ord L_p = rank`; recalled from memory). The other
half, `rank ≤ ord L_p`, is a theorem (Kato; `BsdExp.PadicRoute.mwRank_le_order_of_kato`).
Strength: open in general; implied by `[AS-12] ∧ [AS-13] ∧ [AS-14]`; for a given `(W, p)` it is
checked by exhibiting `rank` independent points and a nonzero coefficient of `T^rank` in `L_p`
(the method of Stein–Wuthrich, Math. Comp. 82 (2013), recalled from memory). -/
def PadicRankUpper {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℚ) (Lp : PowerSeries ℤ_[p]) :
    Prop :=
  Lp.order ≤ (BSDTrackA.mwRank W : ℕ∞)

/-! ### The two halves of `W2-ord` (L-08)

`W2-ord` (`[AS-15]`) is split into the half `ord_p ≤ ord_∞` (`[AS-17]`, the `(Σ)` side: with
Kato it gives `rank ≤ ord_∞`, the BSD-hard half) and the half `ord_∞ ≤ ord_p` (`[AS-18]`, the
`(T)` side: with `[AS-16]` it gives `ord_∞ ≤ rank`). The known range of each half is recorded as
three known theorems `[AS-19]`–`[AS-21]`, stated for every entire continuation of `L(W,s)` (there
is at most one: `BsdExp.PadicRoute.continuation_unique`). The root number `ε` is not in Mathlib;
"`ε = +1`" is written as "`ord_∞` is even" (equivalent by the functional equation, which is known
by modularity). `[AS-22]`–`[AS-24]` name the first open cases (walls map, principle 19 (2)).
Here `ord_∞ = analyticOrderAt f 1` and `ord_p = Lp.order`.
-/

/-- **[AS-17] The `(Σ)` half of `W2-ord`**: `ord_{T=0} L_p ≤ ord_{s=1} L(W,s)` for an entire
continuation. With Kato `[AS-11]` it gives `rank ≤ ord_{s=1} L(W,s)`
(`BsdExp.PadicRoute.rankLeOrd_of_kato_of_w2OrdLe`). Known only when `ord_∞ = 0` (`[AS-19]`); for
`ord_∞ = 1` it is the non-vanishing of the `p`-adic height of a Heegner point (`[AS-24]`).
Strength: BSD-hard (it gives the BSD-hard half `rank ≤ ord`). -/
def W2OrdLe {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℚ) (Lp : PowerSeries ℤ_[p]) : Prop :=
  ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) ∧
    Lp.order ≤ analyticOrderAt f 1

/-- **[AS-18] The `(T)` half of `W2-ord`**: `ord_{s=1} L(W,s) ≤ ord_{T=0} L_p` for an entire
continuation. With `[AS-16]` it gives `ord_{s=1} L(W,s) ≤ rank`
(`BsdExp.PadicRoute.ordLeRank_of_w2OrdGe_of_padicRankUpper`). Known when `ord_∞ ≤ 3`
(`BsdExp.PadicRoute.w2OrdGe_of_order_le_three`, from `[AS-19]`–`[AS-21]`). Strength: open; the
first open case is `[AS-23]`. -/
def W2OrdGe {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℚ) (Lp : PowerSeries ℤ_[p]) : Prop :=
  ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) ∧
    analyticOrderAt f 1 ≤ Lp.order

/-- **[AS-19] Interpolation at `T = 0`**: `ord_∞ = 0 ↔ ord_p = 0`. From the interpolation
formula `L_p(0) = (1 - 1/α)^2 · L(W,1)/Ω⁺` with `(1 - 1/α)^2 ≠ 0` (`α` the unit root of
`X^2 - a_p X + p`, `α ≠ 1` by the Hasse bound). Mazur–Tate–Teitelbaum, Invent. Math. 84 (1986)
§14 (the `p`-adic multiplier; checked against the original by F-17). Strength: known theorem, not
formalised. -/
def W2OrdInterp {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℚ) (Lp : PowerSeries ℤ_[p]) : Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → (∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) →
    (analyticOrderAt f 1 = 0 ↔ Lp.order = 0)

/-- **[AS-20] First derivative**: `2 ≤ ord_∞ → 2 ≤ ord_p`. For `ε = +1` it follows from `[AS-19]`
and `[AS-21]`. For `ε = -1`: `L'(W,1) = 0` makes the Heegner point torsion (Gross–Zagier,
Invent. Math. 84 (1986)), and Perrin-Riou's `p`-adic Gross–Zagier formula (Invent. Math. 89
(1987), Thm 1.3, Cor 1.7, formula (1.1) `L_p(W/K) = L_p(W) L_p(W^K)`; hypotheses: `p` odd,
`p ∤ N`, `p` ordinary, every prime dividing `Np` split in `K`, `disc K` odd) then gives
`L_p'(0) = 0`, for an imaginary quadratic `K` with `L(W^K,1) ≠ 0`. Such a `K` exists by
Waldspurger (as cited by Perrin-Riou, p.463) / Friedberg–Hoffstein, Ann. of Math. 142 (1995),
Thm B. Perrin-Riou makes the same argument herself (p.463–464). Checked against the original by
F-17.
Strength: known theorem for `p` odd, not formalised; `p = 2` not checked (outside Perrin-Riou's
hypotheses). -/
def W2OrdHeegner {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℚ) (Lp : PowerSeries ℤ_[p]) :
    Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → (∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) →
    2 ≤ analyticOrderAt f 1 → 2 ≤ Lp.order

/-- **[AS-21] Parity**: `ord_∞ ≡ ord_p mod 2` (when both are finite). Both have the parity of
`(1 - ε)/2`: for `L(W,s)` by the functional equation (modularity), for `L_p` by its functional
equation under `T ↦ (1+T)^{-1} - 1` with the same sign (Mazur–Tate–Teitelbaum, Invent. Math. 84
(1986), §17 Cor. 2 and the Proposition of §18: the `p`-adic sign equals the classical sign iff the
`p`-adic multiplier is nonzero, which holds at good ordinary `p`; checked against the original by
F-17). Strength: known theorem, not formalised. -/
def W2OrdParity {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℚ) (Lp : PowerSeries ℤ_[p]) :
    Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → (∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) →
    ∀ m n : ℕ, analyticOrderAt f 1 = m → Lp.order = n → m % 2 = n % 2

/-- **[AS-22] First open case of the `(Σ)` half beyond Heegner points** (`ε = +1`):
`ord_∞ = 2 → ord_p ≤ 2`. With Kato it gives `rank ≤ 2` for every `W` of analytic rank `2`
(`BsdExp.PadicRoute.mwRank_le_two_of_kato_of_leFirstOpen`), which is open. Walls map,
principle 19 (2). Strength: open (no case known in general; BSD-hard in analytic rank 2). -/
def W2OrdLeFirstOpen {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℚ) (Lp : PowerSeries ℤ_[p]) :
    Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → (∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) →
    analyticOrderAt f 1 = 2 → Lp.order ≤ 2

/-- **[AS-23] First open case of the `(T)` half** (`ε = +1`): for even `m ≥ 4`,
`ord_∞ = m → 4 ≤ ord_p`. With `[AS-19]`–`[AS-21]` it extends `[AS-18]` to `ord_∞ ≤ 4`
(`BsdExp.PadicRoute.w2OrdGe_of_order_le_four`). Walls map, principle 19 (2). Strength: open. -/
def W2OrdGeFirstOpen {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℚ) (Lp : PowerSeries ℤ_[p]) :
    Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → (∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) →
    ∀ m : ℕ, analyticOrderAt f 1 = m → m % 2 = 0 → 4 ≤ m → 4 ≤ Lp.order

/-- **[AS-24] The `(Σ)` half in analytic rank one** (`ε = -1`): `ord_∞ = 1 → ord_p ≤ 1`.
Given Gross–Zagier–Kolyvagin (`rank = 1`, `Ш` finite), it is equivalent to the non-vanishing of
the cyclotomic `p`-adic height of a generator (Perrin-Riou's `p`-adic Gross–Zagier formula and
Kato), i.e. Schneider's conjecture in rank one. Known for CM curves at good ordinary odd `p`:
Perrin-Riou 1987 (remark after Cor. 1.7, p.463–464), using Bertrand, LNM 1068 (1984) (checked
against Perrin-Riou's text by F-17; Bertrand's paper itself not read). It does not bound the rank (the rank is already known to be
`1`): it is a `p`-adic-only input in the sense of procedure 22 (iii). Strength: open in general. -/
def W2OrdLeRankOne {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℚ) (Lp : PowerSeries ℤ_[p]) :
    Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → (∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) →
    analyticOrderAt f 1 = 1 → Lp.order ≤ 1

/-- **[AS-17(3)] The `(Σ)` half in analytic rank three** (`ε = -1`): `ord_∞ = 3 → ord_p ≤ 3`.
The specialisation of `[AS-17]` (`W2OrdLe`) to `ord_∞ = 3` (`BsdExp.RemainingForm.
w2OrdLeRankThree_of_w2OrdLe`); row W3 of the table v3 of I-15 (`bsd-research/review/
I-15-first-open-v3.md` §1), whose rows W1 and W2 are `[AS-24]` (`W2OrdLeRankOne`) and `[AS-22]`
(`W2OrdLeFirstOpen`). With Kato it gives `rank ≤ 3` for every `W` of analytic rank `3`
(`BsdExp.RemainingForm.mwRank_le_three_of_kato_of_leRankThree`), which is open. Not a separate
ledger entry (L-21 named it so that the rows W1–W3 have Lean names). The opposite direction
`X₃⁻` (`ord_∞ = 3 ⇒ r_p ≥ 3`) is known (F-20). Strength: open (BSD-hard in analytic rank `3`). -/
def W2OrdLeRankThree {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℚ) (Lp : PowerSeries ℤ_[p]) :
    Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → (∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) →
    analyticOrderAt f 1 = 3 → Lp.order ≤ 3

/-- **[AS-46] The Selmer-corank form of the rank part of BSD** at `p` (L-21, from I-15):
`L(W,s)` has an entire continuation whose order of vanishing at `s = 1` is the `p^∞`-Selmer corank
`r_p = dim_{ℚ_p} V_p Sel_{p^∞}(W/ℚ)`. `Sel` stands for `V_p Sel_{p^∞}(W/ℚ)` (abstract data, as in
`PConverseSelmer`; the theorems that use it tie `Sel` to `W` by an injective Kummer map,
`BsdExp.RemainingForm.SelmerSide`). It is the rank part of BSD with the rank replaced by `r_p`
(the two differ by `dim V_p Ш[p^∞]`); this form is standard in the `p`-converse literature
(recalled from memory, no single reference checked). Relations (Lean, `BsdExp/RemainingForm.lean`):
`W2-ord ∧ [AS-12] ∧ [AS-28] ⇒ [AS-46]` (`selmerRankBSD_of_w2Ord_selmerNoJordan`); given `[AS-46]`,
`BSDRank W ⇔ [AS-14]` (`bsdRank_iff_sha_of_selmerRankBSD`). Known when `r_p ≤ 1` under the
hypotheses of `[AS-29]`. Strength: BSD-hard (with `[AS-14]` it is `BSDRank W`); used only as a
hypothesis of the equivalence with `BSDRank`.

**`[AS-46]` is `W2-ϱ`** (X-31): the third version of `W2`, stated with `r_p` (it is `ord_∞ = ϱ` for
the Kurihara order `ϱ := ord(δ̃)` under the hypotheses of Kim arXiv:2505.09121 Main Theorem I,
F-52 M4), next to `W2-ord` (`α`, `[AS-15]`) and `W2-ord^D` (`[AS-62]`). The cost
table is `BsdExp/W2Versions.lean`: given `W2_v`, `BSDRank W ⇔ Cost_v` with
`Cost_α = [AS-32] ∧ [AS-33] ∧ [AS-14]`, `Cost_D = [AS-32] ∧ [AS-14]`, `Cost_ϱ = [AS-14]`
(`W2Versions.bsdRank_iff_of_w2Ord`, `W2Versions.bsdRank_iff_of_w2OrdD`, and
`RemainingForm.bsdRank_iff_sha_of_selmerRankBSD` for `ϱ`); under BSD, `[AS-46] ⇔ [AS-14]`
(`W2Versions.selmerRankBSD_iff_of_bsdRank`). The half `r_p ≤ ord_∞` already gives
`rank ≤ ord_∞` (`W2Versions.rankLe_of_finrank_le`), so it is BSD-hard by itself. -/
def SelmerRankBSD (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℚ) (Sel : Type*)
    [AddCommGroup Sel] [Module ℚ_[p] Sel] : Prop :=
  ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) ∧
    analyticOrderAt f 1 = (Module.finrank ℚ_[p] Sel : ℕ∞)

/-! ### The Selmer side of the `(T)` half (L-09, from I-09)

`[AS-18]` bounds `ord_p` from below. To turn a lower bound for `ord_{T=0} L_p` into a lower bound for
the Selmer corank `r_p = dim_{ℚ_p} V_p Sel_{p^∞}(W/ℚ)` without `Ш[p^∞]` finite, one needs the
other divisibility of the main conjecture (`L_p ∣ char`, Skinner–Urban, `[AS-27]`) and the absence
of a Jordan block at `T = 0` (`[AS-28]`), which is the non-degeneracy of the Bockstein (`p`-adic
height) pairing on the whole Selmer group, not only on `W(ℚ)`. -/

/-- **[AS-27] The Skinner–Urban divisibility** `L_p ∣ char_Λ(X_∞)` in `Λ[1/p]`: `p^k · char_Λ(X_∞)
= L_p · q` for some `k : ℕ` and `q ∈ Λ` (the direction `char_Λ(X_∞) ⊂ (L_p)`, opposite to Kato's
`[AS-11]`). Skinner–Urban, Invent. Math. 195 (2014), Thm 3.33 (elliptic curves; manuscript
Thm 3.6.9), a corollary of Thm 3.29 = Thm 1 (for `f`; manuscript Thm 3.6.4), under: `p` odd, `p`
good ordinary, `E[p]` irreducible, a prime `q ‖ N` with `E[p]` ramified at `q`. Skinner–Urban do
not state `L_p ∣ char` for `E` alone: it comes with the equality, from the product divisibility
(Cor. 3.28) and Kato. Without `q ‖ N`: Yan–Zhu, Thm 5.2 (J. Algebra, DOI
10.1016/j.jalgebra.2026.01.016; `p` odd, good ordinary, `E[p]` irreducible). Hypotheses first
checked by F-18 through Jetchev–Skinner–Wan arXiv:1512.06894 Thm 7.2.1; manuscript read (A-32);
published text not seen (numbering ↔ manuscript: `bsd-research/review/A-32-selmer-inputs.md` §1).
Stated in `Λ[1/p]` (weaker than the integral form) since only `ord_{T=0}` is used.
Strength: known theorem under the hypotheses above (refereed), not formalised; open in general
(e.g. for Eisenstein `p`). Implied by `[AS-12]` (`BsdExp.PadicRoute.suDivisibility_of_imc`). -/
def SUDivisibility {p : ℕ} [Fact p.Prime] (charSeries Lp : PowerSeries ℤ_[p]) : Prop :=
  ∃ (k : ℕ) (q : PowerSeries ℤ_[p]), PowerSeries.C ((p : ℤ_[p]) ^ k) * charSeries = Lp * q

/-- **[AS-28] No Jordan block at `T = 0` on `X_∞ ⊗ ℚ_p`** (the Selmer-form Schneider conjecture) (semisimplicity of `γ - 1` at `0`): for
`T = γ - 1` acting on `V = X_∞ ⊗ ℚ_p`, `T² v = 0 → T v = 0`. Under the known inputs
(`BsdExp.PadicRoute.IwasawaInputs`, field `bockstein`: Schneider 1985 §1, Perrin-Riou 1992 §0.2,
Thms 3.3.4 / 3.4.2) it is equivalent to the non-degeneracy of the Bockstein (`p`-adic height)
pairing on the whole Selmer group `V_p Sel_{p^∞}(W/ℚ)`
(`BsdExp.PadicRoute.selmerNoJordan_iff_sepLeft`), and then `dim V_p Sel = ord_{T=0} char_Λ(X_∞)`.
It is implied by Schneider `[AS-13]` and `Ш[p^∞]` finite `[AS-14]`
(`BsdExp.PadicRoute.selmerNoJordan_of_schneider_sha`) but does not need `Ш[p^∞]` finite.
Conversely `[AS-28] ∧ [AS-14] ⇒ [AS-13]` (`BsdExp.PadicRoute.schneider_of_selmerNoJordan_sha`);
without `[AS-14]` the two are independent (`BsdExp.PadicRoute.schneider_selmer_independent`, models
M1/M2 of A-32), so `[AS-28]` is a statement about logarithms of points only modulo `Ш[p^∞]` finite.
I-09 named it as the input of `X₃⁻`. Conjectured (Howard arXiv:1202.6343 §4, after Cor. 4.3: for
the cyclotomic `ℤ_p`-extension the height `h^{(1)}` on the Selmer group is conjectured to be
non-degenerate; Cor. 4.3(a), attributed to Perrin-Riou 1992, is the equivalence with the absence
of Jordan blocks): the Selmer-form Schneider conjecture. Until L-11 it was marked
`[hypothesis]`; A-32 found the published statement. No falsification test: it holds
whenever `[AS-13] ∧ [AS-14]` hold, e.g. for every `(W, p)` where `ord_{T=0} L_p = rank` has been
certified (`BsdExp.PadicRoute.sha_schneider_of_padicRankUpper`).
Strength: open (a `p`-adic-only statement, checkable for a given `(W, p)` by computing the
Selmer height to finite precision; procedure 22 (iii)). -/
def SelmerNoJordan {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
    (T : Module.End ℚ_[p] V) : Prop :=
  ∀ v : V, T (T v) = 0 → T v = 0

/-! ### The `p`-converse route to `X₃⁻` (X-12)

X-12 found that `X₃⁻` (`ord_∞ = 3 ⇒ r_p ≥ 3`) does not need `[AS-27]` or `[AS-28]`: the
`p`-parity theorem `[AS-30]` makes `r_p` odd, and the `p`-converse in Selmer form `[AS-29]` rules
out `r_p = 1`. This is the route "through `∞` at depth `≤ 1`" of I-09 §3.4 (b). The Selmer group
is abstract data here (a finite-dimensional `ℚ_p`-space `Sel` standing for `V_p Sel_{p^∞}(W/ℚ)`),
as in `BsdExp.PadicRoute`. -/

/-- **[AS-29] The `p`-converse in Selmer form, ranks `0` and `1`**: if
`r_p = dim_{ℚ_p} V_p Sel_{p^∞}(W/ℚ) ≤ 1`, then `ord_{s=1} L(W,s) = r_p` for every entire
continuation. Here `Sel` stands for `V_p Sel_{p^∞}(W/ℚ)`. No finiteness of `Ш[p^∞]` and no
rank hypothesis is assumed. References: Yan–Zhu, arXiv:2412.20078 (v4), Cor. 1.4 (`r ≤ 1`, `p ∤ 2N`
good ordinary, `E[p]` irreducible; the irreducibility is not in the statement of Cor. 1.4 but is
used in its proof, §5.1–5.2; it rests on Burungale–Skinner–Tian–Wan and Wan's Heegner point main
conjecture); published in J. Algebra. Proof structure checked (F-20); the Skinner–Urban inputs
Thm 7.7 / Prop. 13.6(1) checked in the manuscript (A-32); the two-variable equivalence (Yan–Zhu
Thm 4.7) cites Burungale–Skinner–Tian–Wan arXiv:2409.01350 §9.3.2 (preprint) via
Burungale–Castella–Skinner BCS25 Thm 4.1.3. CM: Burungale–Castella–Skinner–Tian, Theorem A (rank `1`,
good ordinary, a conductor condition). Kim, arXiv:2109.12344, Cor. 1.2 gives rank `1` for
`p > 3` under the extra hypothesis `(res)`, which holds when `Ш[p^∞]` is finite.
Strength: known theorem under these hypotheses (refereed), not formalised. It is not
known for every `p` (for example Eisenstein or supersingular `p` in general). -/
def PConverseSelmer (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℚ) (Sel : Type*)
    [AddCommGroup Sel] [Module ℚ_[p] Sel] : Prop :=
  Module.finrank ℚ_[p] Sel ≤ 1 → ∀ f : ℂ → ℂ, Differentiable ℂ f →
    (∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) →
      analyticOrderAt f 1 = (Module.finrank ℚ_[p] Sel : ℕ∞)

/-- **[AS-30] `p`-parity against the analytic order**: `r_p ≡ ord_{s=1} L(W,s) mod 2`, where `Sel`
stands for `V_p Sel_{p^∞}(W/ℚ)`. This combines the `p`-parity theorem
`(-1)^{r_p} = w(W/ℚ)` (Dokchitser–Dokchitser, Ann. of Math. 172 (2010) 567–596, abstract:
"the `p`-parity conjecture for all elliptic curves over `ℚ` and all primes `p`") with
`w(W/ℚ) = (-1)^{ord_{s=1} L(W,s)}` (the functional equation, by modularity).
Strength: known theorem for every `W/ℚ` and every `p`, not formalised. -/
def SelmerParity (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℚ) (Sel : Type*)
    [AddCommGroup Sel] [Module ℚ_[p] Sel] : Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → (∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) →
    ∀ m : ℕ, analyticOrderAt f 1 = m → Module.finrank ℚ_[p] Sel % 2 = m % 2

/-! ### The depth ladder of the `(T)` half (L-10)

`[AS-18]` (`W2OrdGe`, `ord_∞ ≤ ord_p`) is cut into rungs by the depth of the derivative at which
the vanishing is transferred from `s = 1` to `T = 0`. Depth `0` is interpolation `[AS-19]`, depth
`1` is `[AS-20]` (Perrin-Riou), depth `2` is `[AS-23]` (A-26). The ladder lemma is
`BsdExp.PadicRoute.kappa_le_order` (file `BsdExp/DepthLadder.lean`). -/

/-- **[AS-31] Depth-`d` transfer of vanishing `∞ → p`** (the rung `D_d` of the depth ladder,
L-10): for an entire continuation `f` of `L(W,s)` with `ord_{s=1} f = m`, `m ≡ d mod 2` and
`m ≥ d + 1`, one has `ord_{T=0} L_p ≥ d + 1`. In words: if `L^{(j)}(W,1) = 0` for all `j ≤ d`,
then `L_p^{(j)}(0) = 0` for all `j ≤ d`. Only the parity `m ≡ d` is stated, i.e. the root number
`ε = (-1)^d` (`ε = +1` for even `d`, `ε = -1` for odd `d`): for the other parity the conclusion
follows from depth `d - 1` and the parity `[AS-21]` (and depth `0` from `[AS-19]`).
Relation to the named inputs (Lean, `BsdExp/DepthLadder.lean`): depth `0` follows from `[AS-19]`
(`w2OrdDepth_zero_of_interp`); depth `1` follows from `[AS-20]` (`w2OrdDepth_one_of_heegner`),
known for odd `p`; depth `2` is equivalent to `[AS-23]` given `[AS-21]`
(`w2OrdDepth_two_iff_geFirstOpen`); every depth follows from `[AS-18]`
(`w2OrdDepth_of_w2OrdGe`).
Strength: known for `d ≤ 1` (odd good ordinary `p`); open for every `d ≥ 2` (no case known in
general; A-26 found no published result at depth `2`). For a single `W` with `ord_∞ = m ≥ 3`,
the rung `D_{m-2}` alone is equivalent to `[AS-18]` given `[AS-19]` and `[AS-21]`
(`w2OrdGe_iff_depth`), so the ladder has content only uniformly in `W`. -/
def W2OrdDepth (d : ℕ) {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℚ)
    (Lp : PowerSeries ℤ_[p]) : Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → (∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) →
    ∀ m : ℕ, analyticOrderAt f 1 = m → m % 2 = d % 2 → d + 1 ≤ m →
      ((d + 1 : ℕ) : ℕ∞) ≤ Lp.order

/-! ### Leopoldt_G and the unit-root bit (X-17)

A-36 (proposition A) split Schneider's conjecture `[AS-13]` into two `ℚ_p`-linear statements about
the `p`-adic logarithms of the points on the extension `G` of `E` by `G_m^r` whose extension classes
are a basis `P_1, …, P_r` of `E(ℚ) ⊗ ℚ`. Mathlib has no `p`-adic logarithm on `G`, so both are
stated on abstract data (as `[AS-28]` is): a field `K` (standing for `ℚ_p`), the elliptic logarithms
`ℓ_i = log_E P_i`, and the matrix `X` whose row `i` is the `G_m^r`-part of `log_G P̃_i` read in a
`ℚ`-rational splitting of `Lie G` (equivalently: the Coleman–Gross height matrix computed with the
`ℚ`-rational complement `⟨[x dx/y]⟩` instead of the unit-root subspace; `P̃_i` is the lift that is
Néron-integral at every prime). The unit-root splitting differs from the rational one by
`c ∈ K^r` (`c = κ ℓ`, `κ` the unit-root slope, the value of Katz's `p`-adic `E₂`), and the
cyclotomic height matrix is `h = X - ℓ cᵀ`. The identity `det h ≠ 0 ↔ [AS-32] ∧ [AS-33]` is
`BsdExp.LeopoldtG.det_ne_zero_iff` (no hypotheses). -/

/-- **[AS-32] Leopoldt_G** `[hypothesis]`: the vectors `log_G P̃_i = (ℓ_i, X_i) ∈ K × K^r` are
`K`-linearly independent, i.e. the `p`-adic closure of `Γ = ⟨P̃_1, …, P̃_r⟩ ⊂ G(ℚ_p)` has dimension
`r` (the `p`-adic logarithm is injective on `Γ ⊗ ℤ_p`), the shape of Leopoldt's conjecture.
Our formulation (A-36, X-17); not a published conjecture. Nearest published statements
(X-17, `bsd-research/review/X-17-leopoldtG.md`): Waldschmidt, arXiv:1012.4823, Conj. 1 (simple
abelian varieties only, trivial for `g = 1`); Poonen's bound `dim Γ̄ ≤ d(Γ)` (an inequality only;
equality fails in general, Waldschmidt §7.3); Roy's structural rank (stated for linear groups).
It follows from `AU_p` (X-15) and implies nothing about `L(E,s)`. For `r = 1` it holds whenever
`ℓ_1 ≠ 0` (`BsdExp.LeopoldtG.leopoldtG_of_unique`). Strength: open for `r ≥ 2`.
(F-54 N1, S-65; Lean L-27) For `ℓ ≠ 0` (automatic for `r ≥ 1`, `log_ω` of a point of infinite order
being nonzero) and any splitting `c`, `[AS-32]` holds iff `adj(h) ℓ ≠ 0` for `h = X - ℓ cᵀ`
(`BSDTrackA.AdjWidthNR.adjugate_mulVec_ne_zero_iff_linearIndependent`, no hypotheses). By BKS
(arXiv:1910.07404, Thm 5.6 and Lemma 5.9, original) `adj(h) ℓ` is their Bockstein regulator element
`R^Boc_ω`, so the hypothesis `R^Boc_ω ≠ 0` of their Thm 7.6 is `[AS-32]`. For `ℓ = 0` the
equivalence fails (`adj(h) 0 = 0`, while `RadInfKer h 0 ↔ det h ≠ 0`,
`BSDTrackA.AdjWidthNR.radInfKer_zero_iff`). -/
def LeopoldtG {K : Type*} [Field K] {ι : Type*} (ℓ : ι → K) (X : Matrix ι ι K) : Prop :=
  LinearIndependent K (fun i => (ℓ i, X i))

/-- **[AS-33] The unit-root bit** `[hypothesis]`: the unit-root lift of `Lie E` in `Lie G`, the
vector `(1, c)`, does not lie in the `K`-span of the logarithms `(ℓ_i, X_i)` of the points, i.e. the
Lie algebra of the `p`-adic closure of `Γ` is transverse to the unit-root splitting. Given
`[AS-32]` and `c = κ ℓ` with `X` symmetric it excludes exactly one value of `κ`
(`BsdExp.LeopoldtG.bad_slope_subsingleton`). Our formulation (A-36, X-17). Strength: open; for
`r = 1` it is the whole of `[AS-13]` (known for CM curves by Bertrand, recalled from memory).
(S-64 A-63; S-65 F-54 M3) The normalised universal norm `u* = adj(h) ℓ` (`h = X - ℓ cᵀ` the
cyclotomic height) is BKS's Bockstein regulator element `R^Boc_ω` (arXiv:1910.07404, Thm 5.6 and
Lemma 5.9, original; an identity, not a conjecture), and under `[AS-32]` their Thm 6.2 gives
`κ_∞ ∈ K·u*` without conjectures. `u* ≠ 0 ↔ [AS-32]` for `ℓ ≠ 0`
(`BSDTrackA.AdjWidthNR.adjugate_mulVec_ne_zero_iff_radInfKer`). This statement is unchanged. -/
def UnitRootTransverse {K : Type*} [Field K] {ι : Type*} (ℓ : ι → K) (X : Matrix ι ι K)
    (c : ι → K) : Prop :=
  ((1 : K), c) ∉ Submodule.span K (Set.range fun i => (ℓ i, X i))

/-- **[AS-37] Brumer_G** `[hypothesis]` (A-41: a proposition of ours, unrefereed): the `r(r+1)`
coordinates `ℓ_i, X_ij` of the logarithms `log_G P̃_i` in a `ℚ`-rational splitting are linearly
independent over `ℚ` (A-41 states it over `ℚ̄`, as an application of Fuchs–Pham,
arXiv:1502.00768, Thm 2.2, for `E` without CM; here only the weaker `ℚ`-version is used).
Abstract data as in `LeopoldtG`. Strength: proved on paper in A-41 (non-CM), not formalised. -/
def BrumerG {K : Type*} [Field K] [CharZero K] {ι : Type*} (ℓ : ι → K) (X : Matrix ι ι K) :
    Prop :=
  LinearIndependent ℚ (Sum.elim ℓ (fun p : ι × ι => X p.1 p.2))

/-- **[AS-36] MCC_G(n)** `[hypothesis]`: the matrix coefficient conjecture of Dasgupta–Kakde
(arXiv:2408.08178, Conj. 1.2: a singular `n × n` matrix with entries in the `ℚ`-span `L_p` of
`p`-adic logarithms of algebraic numbers has `⟨w, M v⟩ = 0` for some nonzero rational `w, v`),
with `L_p` replaced by the `ℚ`-span of the coordinates `X_ij` of `log_G P̃_i` (I-12; our
transport to the extension `G` of `E` by `G_m^r`, not a published conjecture). I-12's
`MCC_G(r)` is `MCCG r`; Dasgupta–Kakde's form is `∀ n, MCCG n`. A-45: the latter is false for
`r ≥ 6` under `[AS-37]` and the symmetry of heights (`BsdExp.MCCG.not_mccG_three`). -/
def MCCG {K : Type*} [Field K] [CharZero K] {ι : Type*} (n : ℕ) (X : Matrix ι ι K) : Prop :=
  ∀ M : Matrix (Fin n) (Fin n) K,
    (∀ a b, M a b ∈ Submodule.span ℚ (Set.range fun p : ι × ι => X p.1 p.2)) →
    M.det = 0 →
    ∃ w v : Fin n → ℚ, w ≠ 0 ∧ v ≠ 0 ∧ ∑ a, ∑ b, (w a * v b) • M a b = 0

/-! ### The supersingular `p`-adic route (L-13, from A-40) -/

/-- **[AS-34] Main conjecture at a supersingular prime, order at `T = 0`**: the `D_p`-valued
`p`-adic `L`-function of Perrin-Riou (Amice–Vélu, Vishik; `ordLp` is its order at `T = 0`) and the
`D_p`-valued characteristic series `f_E` of the Selmer group (Stein–Wuthrich, Math. Comp. 82 (2013)
§6; `ordChar` is its order at `T = 0`) vanish to the same order. This is the order consequence of
Perrin-Riou's `D_p`-valued main conjecture, equivalently of Kobayashi's `±` (Sprung's `♯/♭`) main
conjectures; only the consequence is assumed here. Abstract data: `ordLp`, `ordChar` are not
computed from Mathlib objects (Mathlib has neither). Strength: known in many cases (Kobayashi's
divisibility and its converse by Wan and others, for good supersingular `p` under hypotheses;
recalled from memory, A-40 §3, not checked), open in general. -/
def MainConjSSOrder (ordChar ordLp : ℕ∞) : Prop :=
  ordLp = ordChar

/-- **[AS-35] `W2-ord` at a supersingular prime** (`W2_ss`): `L(W, s)` has an entire continuation
whose order of vanishing at `s = 1` equals the order of vanishing at `T = 0` of the `D_p`-valued
`p`-adic `L`-function (`ordLp`). The supersingular analogue of `[AS-15]`
(`Conj.W2Ord`); not stated separately in the literature that we know of: it is the conjunction of
the rank part of BSD and the rank part of the supersingular `p`-adic BSD conjecture
(Bernardi–Perrin-Riou, CRAS 317 (1993); Stein–Wuthrich §6; recalled via A-40). Strength: open;
modulo `[AS-34]`, `[AS-14]`, `[AS-32]` it is equivalent to `BSDTrackA.BSDRank W`
(`BsdExp.SupersingularRoute.bsdRank_iff_of_supersingular`), so BSD-hard. -/
def W2OrdSS (W : WeierstrassCurve ℚ) (ordLp : ℕ∞) : Prop :=
  ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s : ℂ, 3 / 2 < s.re → f s = W.LSeries s) ∧
    analyticOrderAt f 1 = ordLp

/-! ### The `r = 4` square form of `MCC_G` (A-46 §1, L-17) -/

/-- The Pfaffian of the antisymmetric part `X - Xᵀ` of a generic `4 × 4` matrix, as a polynomial
in the 16 entries `X (i, j)`: with `a i j = X (i, j) - X (j, i)`,
`Pf = a₀₁ a₂₃ - a₀₂ a₁₃ + a₀₃ a₁₂`. -/
noncomputable def pfAntisymm4 : MvPolynomial (Fin 4 × Fin 4) ℚ :=
  (MvPolynomial.X (0, 1) - MvPolynomial.X (1, 0)) * (MvPolynomial.X (2, 3) - MvPolynomial.X (3, 2)) -
    (MvPolynomial.X (0, 2) - MvPolynomial.X (2, 0)) * (MvPolynomial.X (1, 3) - MvPolynomial.X (3, 1)) +
    (MvPolynomial.X (0, 3) - MvPolynomial.X (3, 0)) * (MvPolynomial.X (1, 2) - MvPolynomial.X (2, 1))

/-- **[AS-43] Only the forced relation, `r = 4`** `[hypothesis]` (A-46 §1, the working hypothesis
of its theorem 1, "AU_p type"): the ideal of `ℚ`-polynomial relations among the 16 entries of the
`4 × 4` height-type matrix `X` (the `X^Lie` coordinates of `log_G P̃_i` in a `ℚ`-rational
splitting) is the principal ideal generated by `Pf(X - Xᵀ)`. The relation `Pf(X - Xᵀ) = 0` itself
is forced by the symmetry of heights (`X - Xᵀ = ℓ cᵀ - c ℓᵀ` has rank `≤ 2`, A-45); the hypothesis
says there is no other. It is the `r = 4` analogue of A-45's "the 9 coordinates are
algebraically independent" (`r = 3`). Our formulation, not a published conjecture.

Relation to `AU_p` (F-33 M4, checked independently by F-34 §4): since `Pf(X - Xᵀ)` is irreducible
and `ℚ[x_ij]` is a UFD, `[AS-43]` is equivalent to `trdeg_ℚ ℚ(X_ij) = 15`. This follows from
`AU_p` (X-15) together with "the 6 Plücker coordinates of `ℓ ∧ c` have transcendence degree `5`"
(a Schanuel-type statement for `p`-adic elliptic logarithms on `W_{-1}`), and does not follow from
`AU_p` alone: `AU_p` says nothing about the relations among the Plücker coordinates. So it is an
open `p`-adic transcendence conjecture strictly stronger than `AU_p`, independent of BSD.

Consistency (F-34 n3, L-20): the hypothesis is satisfiable over an abstract field of
characteristic `0`: `K = Frac(ℚ[x_ij]/(Pf))` with `X` the generic point
(`BsdExp.MatrixWitnesses.forcedRelationsPf4_satisfiable`, which uses that `Pf(X - Xᵀ)` is prime,
`BsdExp.MatrixWitnesses.prime_pfAntisymm4`). This says nothing about the actual `p`-adic values,
for which the statement stays open. Strength: open (a `p`-adic transcendence statement). -/
def ForcedRelationsPf4 {K : Type*} [Field K] [CharZero K] (X : Matrix (Fin 4) (Fin 4) K) :
    Prop :=
  ∀ P : MvPolynomial (Fin 4 × Fin 4) ℚ,
    MvPolynomial.aeval (fun p : Fin 4 × Fin 4 => X p.1 p.2) P = 0 ↔ pfAntisymm4 ∣ P

/-! ### X-24: the elliptic Gras-type statement and the `∃ p` form of Schneider's conjecture

A-55 (`bsd-research/review/A-55-fermat.md`, project files) showed that the normalised `p`-adic
regulator `Reg_p / p^r` is, modulo `p`, the determinant of Fermat quotients of numerators of
`x(nP)`, so "`Reg_p / p^r` is a `p`-adic unit for some good ordinary `p`" can be checked by a finite
computation for each curve. X-24 states it here (ledger `[AS-47]`), with the weaker `∃ p` form of
Schneider's conjecture `[AS-48]` and the supersingular analogue `[AS-49]`.

The primes are a parameter `P : Set ℕ` (in the intended reading: the good ordinary primes `p ≥ 3`
with `E[p]` irreducible, where `[AS-12]` is known; for `[AS-49]`, the good supersingular primes),
and the data at each prime are a family indexed by `p ∈ P`. Lean does not check that `P` is that
set, nor that the heights are the true `p`-adic heights (as everywhere in the `p`-adic route). -/

/-- The `p`-adic regulator of `height` on the points `Q 0, …, Q (r-1)`: the Gram determinant
`det (height (1 ⊗ Q i) (1 ⊗ Q j))`. -/
noncomputable def padicRegulator {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℚ} {r : ℕ}
    (height : LinearMap.BilinForm ℚ_[p] (ℚ_[p] ⊗[ℤ] W.toAffine.Point))
    (Q : Fin r → W.toAffine.Point) : ℚ_[p] :=
  (Matrix.of fun i j => height ((1 : ℚ_[p]) ⊗ₜ[ℤ] Q i) ((1 : ℚ_[p]) ⊗ₜ[ℤ] Q j)).det

/-- `Q` is a `ℤ`-basis of `W(ℚ)` modulo torsion: every point is, up to a torsion point, a unique
`ℤ`-combination of the `Q i`. (The regulator on such a basis is well defined up to the square of a
unit of `ℤ`, i.e. exactly.) -/
def IsFreeBasisModTorsion {W : WeierstrassCurve ℚ} {r : ℕ} (Q : Fin r → W.toAffine.Point) :
    Prop :=
  ∀ R : W.toAffine.Point, ∃! n : Fin r → ℤ, IsOfFinAddOrder (R - ∑ i, n i • Q i)

/-- **[AS-47] Elliptic Gras-type statement `E-Gras`** `[hypothesis]` (A-55 §4, S-52, X-24): for
some prime `p ∈ P` the normalised `p`-adic regulator is a `p`-adic unit,
`‖Reg_p‖_p = p^{-r}` with `r = rank W(ℚ)`, the regulator taken on a `ℤ`-basis of `W(ℚ)/tors`.
Normalisation: `height` is the cyclotomic height `log_p (σ_p / d)` of Mazur–Stein–Tate (values in
`p ℤ_p` at a good ordinary, non-anomalous `p` not dividing the Tamagawa numbers); the condition is
insensitive to a unit scalar. By A-55 (proposition F) it is decided by the Fermat quotients of the
numerators of `x(nP)` modulo `p`, a finite computation for each `(W, p)` (all 52 rank-`2` curves of
A-55 have such a `p ≤ 13`).

The `G_m` analogue is the `∃ p` form of Gras's conjecture (Gras, *Class field theory*, Conj. 8.11:
a number field is `p`-rational for all large `p`); for unit groups with a component of dimension
`≥ 2` it is open even under `abc` (Maire–Rougnant, arXiv:1903.11271). Our formulation, not a
published conjecture. It implies `[AS-48]` (`BsdExp.EGras.existsSchneider_of_ellipticGras`); the
deductions use only `Reg_p ≠ 0`. Strength: open (classification in
`bsd-research/review/X-24-egras.md`). -/
def EllipticGras (W : WeierstrassCurve ℚ) (P : Set ℕ)
    (height : ∀ (p : ℕ) [Fact p.Prime], p ∈ P →
      LinearMap.BilinForm ℚ_[p] (ℚ_[p] ⊗[ℤ] W.toAffine.Point)) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (hp : p ∈ P) (Q : Fin (BSDTrackA.mwRank W) → W.toAffine.Point),
    IsFreeBasisModTorsion Q ∧
      ‖padicRegulator (height p hp) Q‖ = (p : ℝ) ^ (-(BSDTrackA.mwRank W : ℤ))

/-- **[AS-48] Schneider's conjecture at one prime** (`∃ p` form of `[AS-13]`) `[hypothesis]`:
the cyclotomic `p`-adic height pairing on `W(ℚ)` is non-degenerate for some `p ∈ P`. Implied by
`[AS-47]` and by `[AS-13]` at any single `p ∈ P`. Our formulation (X-24). Strength: open for
rank `≥ 2` (for rank `1` it is the non-vanishing of `h_p(P)` at one ordinary `p`, open in general;
at supersingular primes see `[AS-49]`). -/
def ExistsSchneider (W : WeierstrassCurve ℚ) (P : Set ℕ)
    (height : ∀ (p : ℕ) [Fact p.Prime], p ∈ P →
      LinearMap.BilinForm ℚ_[p] (ℚ_[p] ⊗[ℤ] W.toAffine.Point)) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (hp : p ∈ P), Schneider W (height p hp)

/-- **[AS-49] Supersingular `E-Gras_ss`** `[hypothesis]` (X-24 (iii)): Leopoldt_G `[AS-32]` holds
at some prime `p ∈ S` (intended: the good supersingular primes), for the data `ℓ = log_W P_i`,
`X = h_η(P_i, P_j)` of `BsdExp.SupersingularRoute`. At a supersingular prime there is no unit-root
bit (A-40), so this is the whole of the `p`-adic regulator condition. For rank `1` it holds as soon
as one `p ∈ S` exists with `log_W P_1 ≠ 0` (`BsdExp.EGras.ellipticGrasSS_of_unique`; infinitely many
supersingular primes exist by Elkies, Invent. Math. 89 (1987), recalled from memory). Our
formulation. Strength: open for rank `≥ 2`. -/
def EllipticGrasSS (S : Set ℕ) {ι : Type*} (ℓ : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → ι → ℚ_[p])
    (X : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → Matrix ι ι ℚ_[p]) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (hp : p ∈ S), LeopoldtG (ℓ p hp) (X p hp)

end BsdExp.Conj
