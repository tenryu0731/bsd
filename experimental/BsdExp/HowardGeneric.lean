import BsdB.AltRadicalParity
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Span.Basic

/-!
# `[AS-64]` Howard's Conjecture 4.4 (generic position of the second derived height) (X-41)

Campaign X-41 (ticket `bsd-research/review/S-78-tickets.md` §2; report
`bsd-research/review/X-41-howard-generic.md`, project files).

Setting (Howard, *Derived p-adic heights and p-adic L-functions*, Amer. J. Math. 126 (2004),
arXiv:1202.6343; numbering checked against the TeX by F-48): `p > 2` good ordinary, `K` imaginary
quadratic satisfying the Heegner hypothesis, `D_∞/K` the anticyclotomic `ℤ_p`-extension,
`S_p = S_p(E/K) = S⁺ ⊕ S⁻` (eigenspaces of complex conjugation, `s^± = dim S^±`), the derived
filtration `S_p = S^(1) ⊇ S^(2) ⊇ …` with derived heights `h^(r)` on `S^(r)` and kernel
`S^(r+1)` (Theorem 4.2, known; `h^(r)` is alternating for `r` even), and the universal-norm line
`S^(∞)` (dimension `1` under the Heegner hypothesis: Bertolini, Cornut; known).
Conjecture 4.4 (Bertolini–Darmon, Mazur): `dim S^(2) = |s⁺ − s⁻|` and `dim S^(3) = 1`.

When `s⁻ = 0` (choose `K` with `L(E^K,1) ≠ 0`, so `Sel(E^K)` is finite by Kato/Kolyvagin;
`ε(E) = −1`), `h^(1) ≡ 0` on `S⁺ = V_p Sel(E/ℚ)` (S^± are isotropic for `h^(1)`, Howard §4), so
`h^(2)` is an alternating form on the whole of `V_p Sel(E/ℚ)` and Conjecture 4.4 says its radical
is exactly the universal-norm line (I-21 §3, F-48). This file encodes that `s⁻ = 0` form on
abstract data (Mathlib has no Selmer group):

* `AntiHeightData`: an alternating form `h2` and a non-zero vector `u` in its radical (the known
  inputs: Theorem 4.2 and `e_∞ = 1` with `S^(∞) ⊆ S^(3)`).
* `Conj.HowardGeneric` `[AS-64]`: `ker h2 = K ∙ u`.
* `odd_finrank_of_howardGeneric`: `[AS-64] ⇒ s⁺` odd (Selmer parity, already a theorem:
  Nekovář, Dokchitser–Dokchitser).
* `howardGeneric_world`, `howardGeneric_not_sha_world`: for every `n` there is a world of
  dimension `2n+1` satisfying `[AS-64]` in which the line `u` is not in a given `n`-dimensional
  Lagrangian `P` (so `P ≠ ⊤`: the role of `E(ℚ) ⊗ ℚ_p` with `V_p Ш ≠ 0`). `[AS-64]` does not
  mention the Kummer image at all, so in `BsdExp.RemainingForm` (`O1_p` is the surjectivity of
  `SelmerSide.kummer`) it cannot supply `[AS-14]`.
* `sha_not_howardGeneric_world`: `h2 = 0` on a 3-dimensional space (Kummer image everything,
  i.e. `O1_p`), `[AS-64]` fails. So `[AS-64]` and `O1_p` are independent at the level of
  abstract data.

Strength of `[AS-64]`: open (`p`-adic only; not BSD-hard). By Castella–Hsu–Kundu–Lee–Liu
(arXiv:2308.10474, Theorem 1.5 (ii)) the maximal non-degeneracy of the anticyclotomic height is
equivalent to `ord_J F^BDP = 2(max(r⁺,r⁻) − 1)` for the algebraic BDP characteristic series;
with the BDP main conjecture (Burungale–Castella–Kim in the ordinary case) this is the order part
of their `p`-adic BSD conjecture for `L_p^BDP`.
-/

open Module

namespace BsdExp

/-- **Known inputs for the second anticyclotomic derived height when `s⁻ = 0`.** `V` stands for
`S⁺ = V_p Sel_{p^∞}(E/ℚ)` (which equals `S^(2)` because `h^(1) ≡ 0` there), `h2` for `h^(2)`
(alternating: Howard Theorem 4.2 with `r = 2`), `u` for a generator of the universal-norm line
`S^(∞)` (non-zero under the Heegner hypothesis: Bertolini, Cornut; contained in every
`S^(r)`, hence in the radical of `h2`). -/
structure AntiHeightData (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V] where
  /-- The second derived height `h^(2)` on `S⁺ = S^(2)`. -/
  h2 : LinearMap.BilinForm K V
  /-- Howard Theorem 4.2: `h^(2)` is alternating. -/
  h2_alt : ∀ x, h2 x x = 0
  /-- A generator of the universal-norm line `S^(∞)`. -/
  u : V
  /-- `e_∞ = 1` (Bertolini, Cornut). -/
  u_ne : u ≠ 0
  /-- `S^(∞) ⊆ S^(3) = ker h^(2)`. -/
  u_rad : h2 u = 0

namespace Conj

/-- **[AS-64] Howard's Conjecture 4.4 (Bertolini–Darmon, Mazur), the `s⁻ = 0` form**: the
radical of the second anticyclotomic derived height on `V_p Sel(E/ℚ)` is exactly the
universal-norm line (`dim S^(3) = 1`; `dim S^(2) = s⁺` is automatic when `s⁻ = 0`).
Strength: open, `p`-adic only, not BSD-hard; independent of `O1_p` on abstract data
(`BsdExp.HowardGeneric`). -/
def HowardGeneric {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (D : AntiHeightData K V) : Prop :=
  LinearMap.ker D.h2 = K ∙ D.u

end Conj

namespace HowardGeneric

/-- `[AS-64] ⇒ s⁺` is odd (characteristic `≠ 2`). -/
theorem odd_finrank_of_howardGeneric {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (h2 : (2 : K) ≠ 0) (D : AntiHeightData K V)
    (h : Conj.HowardGeneric D) : Odd (finrank K V) :=
  BsdB.AltRadicalParity.odd_finrank_of_ker_eq_span h2 D.h2 D.h2_alt D.u_ne h

/-- The space of the world: `P ⊕ P* ⊕ (line)`, coordinates `(a, α, c)`. -/
abbrev WV (K : Type*) (n : ℕ) : Type _ := (Fin n → K) × (Fin n → K) × K

/-- The standard symplectic form on `P ⊕ P*`, with the last coordinate in the radical. -/
def sympForm (K : Type*) [Field K] (n : ℕ) : LinearMap.BilinForm K (WV K n) :=
  LinearMap.mk₂ K (fun x y => x.2.1 ⬝ᵥ y.1 - y.2.1 ⬝ᵥ x.1)
    (fun x x' y => by
      simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add]; ring)
    (fun c x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring)
    (fun x y y' => by
      simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add]; ring)
    (fun c x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring)

theorem sympForm_apply {K : Type*} [Field K] (n : ℕ) (x y : WV K n) :
    sympForm K n x y = x.2.1 ⬝ᵥ y.1 - y.2.1 ⬝ᵥ x.1 := rfl

/-- The radical line `u = (0, 0, 1)`. -/
def uW (K : Type*) [Field K] (n : ℕ) : WV K n := (0, 0, 1)

/-- The world of dimension `2n+1`. -/
def worldData (K : Type*) [Field K] (n : ℕ) : AntiHeightData K (WV K n) where
  h2 := sympForm K n
  h2_alt x := by rw [sympForm_apply, dotProduct_comm]; ring
  u := uW K n
  u_ne h := by
    have := congrArg (fun z : WV K n => z.2.2) h
    simp [uW] at this
  u_rad := LinearMap.ext fun y => by simp [sympForm_apply, uW]

/-- **`[AS-64]` is satisfiable in every odd dimension `2n+1`.** -/
theorem howardGeneric_world {K : Type*} [Field K] (n : ℕ) : Conj.HowardGeneric (worldData K n) := by
  classical
  apply le_antisymm
  · intro x hx
    have hx' : ∀ y, sympForm K n x y = 0 := fun y => LinearMap.congr_fun hx y
    have h1 : x.1 = 0 := by
      funext i
      have := hx' (0, Pi.single i 1, 0)
      simp [sympForm_apply] at this
      simpa using this
    have h2 : x.2.1 = 0 := by
      funext i
      have := hx' (Pi.single i 1, 0, 0)
      simp [sympForm_apply] at this
      simpa using this
    refine Submodule.mem_span_singleton.mpr ⟨x.2.2, ?_⟩
    show x.2.2 • uW K n = x
    ext <;> simp [uW, h1, h2]
  · rw [Submodule.span_le]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact (worldData K n).u_rad

/-- The Lagrangian `P = P ⊕ 0 ⊕ 0` (standing for `E(ℚ) ⊗ ℚ_p`, rank `n`). -/
def lagrangianP (K : Type*) [Field K] (n : ℕ) : Submodule K (WV K n) where
  carrier := {x | x.2.1 = 0 ∧ x.2.2 = 0}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c x hx := ⟨by simp [hx.1], by simp [hx.2]⟩

/-- **`[AS-64] ∧ ¬O1_p` world.** In the world of dimension `2n+1`, `[AS-64]` holds and the
universal-norm line is not in the Kummer image `P`; in particular `P ≠ ⊤` (`V_p Ш ≠ 0`, of
dimension `n+1`). With `P ⊔ K ∙ u` instead one gets rank `n+1`, `dim V_p Ш = n` (I-21 T4 for
`n = 1`). `[AS-64]` does not involve `P`. -/
theorem howardGeneric_not_sha_world {K : Type*} [Field K] (n : ℕ) :
    Conj.HowardGeneric (worldData K n) ∧ (worldData K n).u ∉ lagrangianP K n ∧
      lagrangianP K n ≠ ⊤ := by
  have hu : (worldData K n).u ∉ lagrangianP K n := by
    rintro ⟨-, h⟩
    simp [worldData, uW] at h
  refine ⟨howardGeneric_world n, hu, fun h => hu ?_⟩
  rw [h]; trivial

/-- The trivial alternating form on `K³` with `u = e₀`. -/
def zeroData (K : Type*) [Field K] : AntiHeightData K (Fin 3 → K) where
  h2 := 0
  h2_alt _ := rfl
  u := Pi.single 0 1
  u_ne h := by
    have := congrFun h 0
    simp at this
  u_rad := by simp

/-- **`O1_p ∧ ¬[AS-64]` world.** With `h^(2) = 0` on a 3-dimensional `S⁺` (Kummer image
everything), `[AS-64]` fails. (Compatible with the known structure: `e_2 = 0` is even, Howard
Cor. 4.3 (d); the filtration then continues with a symmetric `h^(3)` of rank `2`.) -/
theorem sha_not_howardGeneric_world {K : Type*} [Field K] : ¬ Conj.HowardGeneric (zeroData K) := by
  classical
  intro h
  have hmem : (Pi.single 1 1 : Fin 3 → K) ∈ LinearMap.ker (zeroData K).h2 :=
    LinearMap.mem_ker.mpr (by simp [zeroData])
  rw [h] at hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have h1 := congrFun hc 1
  simp [zeroData] at h1

end HowardGeneric

end BsdExp
