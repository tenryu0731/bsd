import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Maps

/-!
# 混合フィルトレーション（B170〜B171）

`R` を可換環（群環 `A[G_M]` を想定）、`I` をそのイデアル（拡大イデアルを想定）とし、
`X = s - 1` の形式冪級数環 `R⟦X⟧` を考える。

`F k = { Θ | ∀ b < k, coeff b Θ ∈ I ^ (k - b) }` を混合フィルトレーションと呼ぶ。
2 変数 Mazur–Tate 元 `Θ_M(s)` の「群の方向と s の方向を合わせた消滅位数」を表す。

示すこと：
* `mem_F_mul`：乗法性 `F k * F m ⊆ F (k + m)`。
* `constantCoeff_mem_pow`：`Θ ∈ F k` なら `Θ(1) ∈ I ^ k`（Mazur–Tate の弱い消滅）。
* `X_pow_dvd_map`：`I` を消す環準同型 `ε`（自明成分への射影）について、`Θ ∈ F k` なら
  `X ^ k ∣ ε(Θ)`（複素側の消滅位数 ≥ k）。
これらにより、混合位数は「MT の位数」と「自明成分の s 方向の位数」の両方の下界になる
（B171：逆向きの伝播は内部からは起きない）。
-/

namespace BsdB.MixedFiltration

open PowerSeries

variable {R : Type*} [CommRing R] (I : Ideal R)

/-- 混合フィルトレーションの第 `k` 段。 -/
def F (k : ℕ) : Set R⟦X⟧ := {Θ | ∀ b < k, coeff b Θ ∈ I ^ (k - b)}

variable {I}

lemma pow_le_pow_of_le {a b : ℕ} (h : a ≤ b) : I ^ b ≤ I ^ a := Ideal.pow_le_pow_right h

/-- 乗法性：`F k * F m ⊆ F (k + m)`。 -/
theorem mem_F_mul {k m : ℕ} {Θ Ψ : R⟦X⟧} (hΘ : Θ ∈ F I k) (hΨ : Ψ ∈ F I m) :
    Θ * Ψ ∈ F I (k + m) := by
  intro n hn
  rw [coeff_mul]
  refine Submodule.sum_mem _ (fun p hp => ?_)
  rw [Finset.mem_antidiagonal] at hp
  by_cases hi : p.1 < k
  · by_cases hj : p.2 < m
    · have h1 := hΘ p.1 hi
      have h2 := hΨ p.2 hj
      have := Ideal.mul_mem_mul h1 h2
      rw [← pow_add] at this
      exact pow_le_pow_of_le (by omega) this
    · have h1 := hΘ p.1 hi
      exact pow_le_pow_of_le (by omega) (Ideal.mul_mem_right _ _ h1)
  · have hj : p.2 < m := by omega
    have h2 := hΨ p.2 hj
    exact pow_le_pow_of_le (by omega) (Ideal.mul_mem_left _ _ h2)

/-- 加法で閉じる。 -/
theorem mem_F_add {k : ℕ} {Θ Ψ : R⟦X⟧} (hΘ : Θ ∈ F I k) (hΨ : Ψ ∈ F I k) : Θ + Ψ ∈ F I k := by
  intro b hb
  rw [map_add]
  exact Ideal.add_mem _ (hΘ b hb) (hΨ b hb)

/-- `F` は単調減少。 -/
theorem F_anti {k m : ℕ} (h : k ≤ m) {Θ : R⟦X⟧} (hΘ : Θ ∈ F I m) : Θ ∈ F I k :=
  fun b hb => pow_le_pow_of_le (by omega) (hΘ b (by omega))

/-- `X ^ b` は `F b` に入る（s 方向だけの消滅）。 -/
theorem X_pow_mem_F (b : ℕ) : (X : R⟦X⟧) ^ b ∈ F I b := by
  intro c hc
  rw [coeff_X_pow, ite_eq_right (by omega)]
  exact Ideal.zero_mem _

/-- 定数項（`s = 1` での値）は `I ^ k` に入る：Mazur–Tate の弱い消滅の形。 -/
theorem constantCoeff_mem_pow {k : ℕ} {Θ : R⟦X⟧} (hΘ : Θ ∈ F I k) (hk : 0 < k) :
    coeff 0 Θ ∈ I ^ k := by
  simpa using hΘ 0 hk

/-- 自明成分への射影 `ε`（`I` を消す）で、`s` 方向の位数は `k` 以上。 -/
theorem X_pow_dvd_map {S : Type*} [CommRing S] (ε : R →+* S) (hε : ∀ x ∈ I, ε x = 0)
    {k : ℕ} {Θ : R⟦X⟧} (hΘ : Θ ∈ F I k) : (X : S⟦X⟧) ^ k ∣ map ε Θ := by
  rw [X_pow_dvd_iff]
  intro b hb
  rw [coeff_map]
  apply hε
  have := hΘ b hb
  exact Ideal.pow_le_self (by omega) this

/-- 潰れ：`I ^ 2 = I`（実係数の群環、B170）なら、`F k` は「`b < k` で係数が `I` に入る」と同じ。 -/
theorem F_eq_of_sq_eq (hI : I ^ 2 = I) (k : ℕ) :
    F I k = {Θ | ∀ b < k, coeff b Θ ∈ I} := by
  have hpow : ∀ n, 0 < n → I ^ n = I := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp
      · rw [pow_succ, ih h, ← pow_two, hI]
  ext Θ
  simp only [F, Set.mem_ofPred_eq]
  refine forall_congr' (fun b => forall_congr' (fun hb => ?_))
  rw [hpow (k - b) (by omega)]

end BsdB.MixedFiltration
