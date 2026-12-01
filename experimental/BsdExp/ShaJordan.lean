import Mathlib
import BsdExp.KnownClosure

/-!
# H-26: a Jordan block in the `Ш` direction is not excluded by the known structure theorems

`[AS-28]` (`SelmerNoJordan`, Howard's Selmer form of Schneider's conjecture: `γ - 1` has no Jordan
block at `T = 0` on `X_∞ ⊗ ℚ_p`) and `[AS-13]` (Schneider: the `p`-adic height is non-degenerate on
`E(ℚ) ⊗ ℚ_p`) differ only when `Ш(E/ℚ)[p^∞]` is infinite (L-11, `PadicRoute`). H-26 asked whether
the known structure theorems for `X_∞` (no finite `Λ`-submodule, control, functional equation,
the perfect `ι`-skew-Hermitian pairing with Howard's Cor. 4.3, Cassels–Tate at every layer, the
`p`-converse, parity, Kato, Skinner–Urban) exclude the remaining case, a Jordan block "in the `Ш`
direction". They do not. This file records the `ℚ`-linear germ of the smallest model and the
integer worlds of the known closure; the integral `Λ`-module checks are in the project files
(`bsd-research/trackH/h26/sha_jordan_model.py`, `.out`; review `H-26-sha-jordan.md`).

**The germ** (Howard arXiv:1202.6343 §1–2, I-10): `V = X_∞ ⊗ ℚ_p` near `T = 0` with `N = γ - 1`,
the symmetric form `Q` of Howard's Thm 1.11, `N` skew for `Q`, the Selmer group `ker N`, the
height on the Selmer group `Q|ker N` (Howard §2), and the line `U = E(ℚ) ⊗ ℚ_p ⊂ ker N`.
Here `V = ℚ⁴`, Jordan type `(3, 1)` (`X_∞ ≈ Λ/T³ ⊕ Λ/T`), `E(ℚ)` of rank `1`, `Ш` of corank `1`:
* `Q` is symmetric and non-degenerate and `N` is `Q`-skew (`shaGerm_symm`, `shaGerm_nondeg`,
  `shaGerm_skew`); `N³ = 0`;
* `[AS-13]` holds: `u ∈ ker N` with `Q(u,u) ≠ 0` (`shaGerm_schneider`);
* `[AS-28]` fails: `N (N v) = 0` but `N v ≠ 0` for `v = e₁` (`shaGerm_jordan`), equivalently the
  vector `w = N² e₀ ∈ ker N ∩ im N` is in the radical of `Q|ker N` (`shaGerm_radical`);
* `[AS-14]` fails: `ker N` is spanned by `u, w` and `w ∉ ℚ u` (`shaGerm_selmer_span`,
  `shaGerm_w_not_mem`): the radical points in the `Ш` direction.

**The integer worlds** (`KnownClosure`): for every `r ≥ 0`, `t ≥ 1` with `r + t ≥ 2` the world
`(R, m, g, a, o, s) = (r, r+t, r+t, r+t+2, r+t+2, r+t)` at `p` (Jordan type `(3, 1^{r+t-1})`) is
`Known` and has `a ≠ g` (`shaJordan_world_known`). The bound `r + t ≥ 2` is forced: a world with
`Ш[p^∞]` infinite has `g ≥ 2` (`two_le_gp_of_sha`, from GZK `C03` and the `p`-converse `C04`).

These are models of linear algebra and of integers, not statements about a curve: the theorem says
that `[AS-13] ⇒ [AS-28]` cannot be derived from the listed known theorems read on these data.
-/

namespace BsdExp.ShaJordan

/-- `N = γ - 1` on the germ: `e₀ ↦ e₁ ↦ e₂ ↦ 0`, `e₃ ↦ 0` (Jordan type `(3, 1)`). -/
def N (x : Fin 4 → ℚ) : Fin 4 → ℚ := ![0, x 0, x 1, 0]

/-- Howard's symmetric form: `Q(e₀,e₂) = Q(e₂,e₀) = 1`, `Q(e₁,e₁) = -1`, `Q(e₃,e₃) = 1`. -/
def Q (x y : Fin 4 → ℚ) : ℚ := x 0 * y 2 - x 1 * y 1 + x 2 * y 0 + x 3 * y 3

/-- The point line `U = ℚ u` (`E(ℚ) ⊗ ℚ_p`), `u = e₂ + e₃`. -/
def u : Fin 4 → ℚ := ![0, 0, 1, 1]

/-- The radical vector `w = N² e₀ = e₂`. -/
def w : Fin 4 → ℚ := ![0, 0, 1, 0]

theorem shaGerm_symm (x y : Fin 4 → ℚ) : Q x y = Q y x := by
  unfold Q; ring

theorem shaGerm_skew (x y : Fin 4 → ℚ) : Q (N x) y + Q x (N y) = 0 := by
  simp [Q, N] <;> ring

/-- `Q` is non-degenerate. -/
theorem shaGerm_nondeg (x : Fin 4 → ℚ) (h : ∀ y, Q x y = 0) : x = 0 := by
  have h0 := h ![0, 0, 1, 0]
  have h1 := h ![0, 1, 0, 0]
  have h2 := h ![1, 0, 0, 0]
  have h3 := h ![0, 0, 0, 1]
  simp [Q] at h0 h1 h2 h3
  funext i
  fin_cases i <;> simp [h0, h1, h2, h3]

theorem shaGerm_nilpotent (x : Fin 4 → ℚ) : N (N (N x)) = 0 := by
  funext i
  fin_cases i <;> simp [N]

theorem N_eq_zero_iff (x : Fin 4 → ℚ) : N x = 0 ↔ x 0 = 0 ∧ x 1 = 0 := by
  constructor
  · intro h
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [N] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i <;> simp [N, h0, h1]

/-- **`[AS-13]` holds on the germ**: the point `u` lies in the Selmer group `ker N` and the height
`Q|ker N` is non-degenerate on `U = ℚ u`. -/
theorem shaGerm_schneider : N u = 0 ∧ Q u u ≠ 0 := by
  refine ⟨(N_eq_zero_iff u).2 (by simp [u]), ?_⟩
  simp [Q, u]

/-- **`[AS-28]` fails on the germ**: a Jordan block of length `≥ 2` at `T = 0` (the negation of
the predicate of `PadicRoute.finrank_quot_eq_iff_noJordan`). -/
theorem shaGerm_jordan : ¬ ∀ v : Fin 4 → ℚ, N (N v) = 0 → N v = 0 := by
  intro h
  have := congrFun (h ![0, 1, 0, 0] (by funext i; fin_cases i <;> simp [N])) 2
  simp [N] at this

/-- The radical of the Selmer height: `w ∈ ker N ∩ im N`, `w ≠ 0`, `Q(w, x) = 0` on `ker N`. -/
theorem shaGerm_radical :
    N w = 0 ∧ N (N ![1, 0, 0, 0]) = w ∧ w ≠ 0 ∧ ∀ x, N x = 0 → Q w x = 0 := by
  refine ⟨(N_eq_zero_iff w).2 (by simp [w]), ?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [N, w]
  · intro h
    have := congrFun h 2
    simp [w] at this
  · intro x hx
    obtain ⟨h0, -⟩ := (N_eq_zero_iff x).1 hx
    simp [Q, w, h0]

/-- The Selmer group `ker N` is spanned by `u` and `w` (dimension `g = 2`). -/
theorem shaGerm_selmer_span (x : Fin 4 → ℚ) (hx : N x = 0) :
    x = x 3 • u + (x 2 - x 3) • w := by
  obtain ⟨h0, h1⟩ := (N_eq_zero_iff x).1 hx
  funext i
  fin_cases i <;> simp [u, w, h0, h1] <;> ring

/-- **`[AS-14]` fails on the germ**: the radical vector is not a multiple of the point, so the
Jordan block lies in the `Ш` direction (`ker N / U ≅ V_p Ш`, `t = 1`). -/
theorem shaGerm_w_not_mem (c : ℚ) : w ≠ c • u := by
  intro h
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp [u, w] at h2 h3
  linarith

open BsdExp.KnownClosure in
/-- **The integer worlds**: for `r ≥ 0`, `t ≥ 1`, `r + t ≥ 2`, the world with Mordell–Weil rank
`r`, `Ш` of corank `t` at `p` and Jordan type `(3, 1^{r+t-1})` (so `a = g + 2`), and no Jordan
block at `q`, satisfies every known constraint `C01`–`C12`, and `[AS-28]` (`a = g`) fails at `p`. -/
theorem shaJordan_world_known (r t : Nat) (ht : 1 ≤ t) (hg : 2 ≤ r + t) :
    Known ⟨r, r + t, r + t, r + t + 2, r + t + 2, r + t, r + t, r + t, r + t, r + t⟩ ∧
      (r + t + 2 ≠ r + t) ∧ r < r + t := by
  dsimp only [Known, KnownAt]
  omega

open BsdExp.KnownClosure in
/-- **`Ш` infinite needs Selmer corank `≥ 2`** in every known world (GZK `C03` and the
`p`-converse `C04`): the smallest `Ш`-direction Jordan model has `g = 2`, `a = 4`. -/
theorem two_le_gp_of_sha (w : World) (hw : Known w) (h : w.R < w.gp) : 2 ≤ w.gp := by
  dsimp only [Known, KnownAt] at hw
  omega

open BsdExp.KnownClosure in
/-- **No-go (H-26).** The known closure does not derive `[AS-13] ⇒ [AS-28]` in the `Ш` direction:
there is a known world with `Ш[p^∞]` infinite and `a ≠ g`, and its germ (`shaGerm_*`) satisfies
`[AS-13]`, Howard's symmetric/skew structure, and fails `[AS-28]`. -/
theorem not_derivable_as28_of_schneider :
    (∃ w : World, Known w ∧ w.R < w.gp ∧ w.ap ≠ w.gp) ∧
      (N u = 0 ∧ Q u u ≠ 0) ∧ ¬ (∀ v : Fin 4 → ℚ, N (N v) = 0 → N v = 0) := by
  refine ⟨⟨⟨1, 2, 2, 4, 4, 2, 2, 2, 2, 2⟩, ?_, by decide, by decide⟩, shaGerm_schneider,
    shaGerm_jordan⟩
  dsimp only [Known, KnownAt]
  omega

end BsdExp.ShaJordan
