import BSDTrackA.Statement
import BSDTrackA.TwistOrbit
import BsdExp.RealizationAxioms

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

open WeierstrassCurve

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

end BsdExp.Conj
