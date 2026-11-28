import BSDTrackA.FamilyNumK

/-!
# Fixed-point certificates for `∫_{1}^{∞} (log x)^k g(x) dx` (large conductors)

`FamilyNumK` bounds `J_k(βN)` through exact rational powers `q^N`, whose size grows linearly in
`N`. For large conductors (`N` up to `10⁵`) we instead use a table `El N i ≤ e^{-βN 2^i} ≤ Eh N i`
computed in fixed point (numerators over `2^P`, rounded down resp. up at every multiplication):

* `mulDn`, `mulUp`, `powDn`, `powUp`, `sqIter`: rounded arithmetic, with `val_powDn_le`, … ;
* `fixLo`, `fixHi`: the table, `fix_bounds`: its correctness from bounds for `e^{-β}`;
* `termT_le`: a rational lower bound for `a · J_k(βN)` from any such table.
-/

open Real Set MeasureTheory

namespace BSDTrackA.Family

/-! ### Fixed-point arithmetic -/

/-- `⌊a b / 2^P⌋`. -/
def mulDn (P a b : ℕ) : ℕ := a * b / 2 ^ P

/-- `⌈a b / 2^P⌉`. -/
def mulUp (P a b : ℕ) : ℕ := (a * b + 2 ^ P - 1) / 2 ^ P

/-- Rounded-down power `a^n` in fixed point (binary powering). -/
def powDn (P a : ℕ) : ℕ → ℕ
  | 0 => 2 ^ P
  | n + 1 =>
    let h := powDn P a ((n + 1) / 2)
    if (n + 1) % 2 = 1 then mulDn P (mulDn P h h) a else mulDn P h h
decreasing_by omega

/-- Rounded-up power `a^n` in fixed point (binary powering). -/
def powUp (P a : ℕ) : ℕ → ℕ
  | 0 => 2 ^ P
  | n + 1 =>
    let h := powUp P a ((n + 1) / 2)
    if (n + 1) % 2 = 1 then mulUp P (mulUp P h h) a else mulUp P h h
decreasing_by omega

/-- `i`-fold rounded squaring. -/
def sqIter (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | i + 1, x => sqIter f i (f x)

/-- The real value `m / 2^P`. -/
noncomputable def val (P m : ℕ) : ℝ := (m : ℝ) / 2 ^ P

lemma val_nonneg (P m : ℕ) : 0 ≤ val P m := by unfold val; positivity

lemma val_mulDn_le (P a b : ℕ) : val P (mulDn P a b) ≤ val P a * val P b := by
  unfold val mulDn
  have h := Nat.cast_div_le (α := ℝ) (m := a * b) (n := 2 ^ P)
  push_cast at h
  have hS : (0 : ℝ) < 2 ^ P := by positivity
  calc ((a * b / 2 ^ P : ℕ) : ℝ) / 2 ^ P ≤ (a * b : ℝ) / 2 ^ P / 2 ^ P := by gcongr
    _ = (a : ℝ) / 2 ^ P * ((b : ℝ) / 2 ^ P) := by field_simp

lemma le_val_mulUp (P a b : ℕ) : val P a * val P b ≤ val P (mulUp P a b) := by
  unfold val mulUp
  have hd : 0 < 2 ^ P := by positivity
  have key : a * b ≤ (a * b + 2 ^ P - 1) / 2 ^ P * 2 ^ P := by
    have h1 := Nat.div_add_mod (a * b + 2 ^ P - 1) (2 ^ P)
    have h2 := Nat.mod_lt (a * b + 2 ^ P - 1) hd
    rw [mul_comm] at h1
    omega
  have key' : ((a * b : ℕ) : ℝ) ≤ (((a * b + 2 ^ P - 1) / 2 ^ P : ℕ) : ℝ) * 2 ^ P := by
    exact_mod_cast key
  have hS : (0 : ℝ) < 2 ^ P := by positivity
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hS]
  push_cast at key'
  calc (a : ℝ) * b * 2 ^ P ≤ (((a * b + 2 ^ P - 1) / 2 ^ P : ℕ) : ℝ) * 2 ^ P * 2 ^ P := by
        gcongr
    _ = _ := by ring

lemma val_powDn_le (P a : ℕ) (n : ℕ) : val P (powDn P a n) ≤ val P a ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [powDn, val]
    · rw [powDn]
      have hm : (n + 1) / 2 < n + 1 := by omega
      have ih' := ih _ hm
      set h := powDn P a ((n + 1) / 2)
      have hsq : val P (mulDn P h h) ≤ val P a ^ (2 * ((n + 1) / 2)) := by
        refine (val_mulDn_le P h h).trans ?_
        calc val P h * val P h = val P h ^ 2 := (sq _).symm
          _ ≤ (val P a ^ ((n + 1) / 2)) ^ 2 := pow_le_pow_left₀ (val_nonneg P h) ih' 2
          _ = val P a ^ (2 * ((n + 1) / 2)) := by rw [← pow_mul, mul_comm]
      split_ifs with hodd
      · refine (val_mulDn_le P _ a).trans ?_
        have he : n + 1 = 2 * ((n + 1) / 2) + 1 := by omega
        rw [he, pow_succ]
        exact mul_le_mul_of_nonneg_right hsq (val_nonneg P a)
      · have he : n + 1 = 2 * ((n + 1) / 2) := by omega
        rw [he]
        exact hsq

lemma le_val_powUp (P a : ℕ) (n : ℕ) : val P a ^ n ≤ val P (powUp P a n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [powUp, val]
    · rw [powUp]
      have hm : (n + 1) / 2 < n + 1 := by omega
      have ih' := ih _ hm
      set h := powUp P a ((n + 1) / 2)
      have hsq : val P a ^ (2 * ((n + 1) / 2)) ≤ val P (mulUp P h h) := by
        refine le_trans ?_ (le_val_mulUp P h h)
        rw [pow_mul, ← sq]
        have h0 : 0 ≤ val P a ^ ((n + 1) / 2) := pow_nonneg (val_nonneg P a) _
        calc (val P a ^ 2) ^ ((n + 1) / 2) = (val P a ^ ((n + 1) / 2)) ^ 2 := by
              rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ val P h ^ 2 := pow_le_pow_left₀ h0 ih' 2
      split_ifs with hodd
      · refine le_trans ?_ (le_val_mulUp P _ a)
        have he : n + 1 = 2 * ((n + 1) / 2) + 1 := by omega
        rw [he, pow_succ]
        exact mul_le_mul_of_nonneg_right hsq (val_nonneg P a)
      · have he : n + 1 = 2 * ((n + 1) / 2) := by omega
        rw [he]
        exact hsq

/-! ### The table `e^{-βN 2^i}` -/

/-- Fixed-point lower bound for `e^{-βN 2^i}` from `lo ≈ 2^P e^{-β}`. -/
def fixLo (P lo N i : ℕ) : ℚ := (sqIter (fun x ↦ mulDn P x x) i (powDn P lo N) : ℚ) / 2 ^ P

/-- Fixed-point upper bound for `e^{-βN 2^i}` from `hi ≈ 2^P e^{-β}`. -/
def fixHi (P hi N i : ℕ) : ℚ := (sqIter (fun x ↦ mulUp P x x) i (powUp P hi N) : ℚ) / 2 ^ P

lemma fix_bounds {β : ℝ} {P lo hi : ℕ} (hlo : val P lo ≤ rexp (-β)) (hhi : rexp (-β) ≤ val P hi)
    (N i : ℕ) :
    0 ≤ fixLo P lo N i ∧ (fixLo P lo N i : ℝ) ≤ rexp (-(β * N) * 2 ^ i) ∧
      rexp (-(β * N) * 2 ^ i) ≤ fixHi P hi N i := by
  have hval : ∀ m : ℕ, ((m : ℚ) / 2 ^ P : ℚ) = (val P m : ℝ) := by
    intro m; simp [val]
  refine ⟨by unfold fixLo; positivity, ?_, ?_⟩
  · unfold fixLo
    rw [hval]
    -- induction on `i`, generalizing the starting value
    have base : val P (powDn P lo N) ≤ rexp (-(β * N)) := by
      refine (val_powDn_le P lo N).trans ?_
      rw [show -(β * N) = N * (-β) by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (val_nonneg P lo) hlo N
    suffices H : ∀ (j : ℕ) (x : ℕ) (c : ℝ), val P x ≤ rexp c →
        val P (sqIter (fun x ↦ mulDn P x x) j x) ≤ rexp (c * 2 ^ j) by
      exact H i _ _ base
    intro j
    induction j with
    | zero => intro x c hx; simpa [sqIter] using hx
    | succ j ih =>
      intro x c hx
      simp only [sqIter]
      have h2 : val P (mulDn P x x) ≤ rexp (c * 2) := by
        refine (val_mulDn_le P x x).trans ?_
        rw [show c * 2 = c + c by ring, Real.exp_add]
        exact mul_le_mul hx hx (val_nonneg P x) (Real.exp_pos _).le
      refine (ih _ _ h2).trans (le_of_eq ?_)
      congr 1; ring
  · unfold fixHi
    rw [hval]
    have base : rexp (-(β * N)) ≤ val P (powUp P hi N) := by
      refine le_trans ?_ (le_val_powUp P hi N)
      rw [show -(β * N) = N * (-β) by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hhi N
    suffices H : ∀ (j : ℕ) (x : ℕ) (c : ℝ), rexp c ≤ val P x →
        rexp (c * 2 ^ j) ≤ val P (sqIter (fun x ↦ mulUp P x x) j x) by
      exact H i _ _ base
    intro j
    induction j with
    | zero => intro x c hx; simpa [sqIter] using hx
    | succ j ih =>
      intro x c hx
      simp only [sqIter]
      have h2 : rexp (c * 2) ≤ val P (mulUp P x x) := by
        refine le_trans ?_ (le_val_mulUp P x x)
        rw [show c * 2 = c + c by ring, Real.exp_add]
        exact mul_le_mul hx hx (Real.exp_pos _).le (val_nonneg P x)
      refine le_trans (le_of_eq ?_) (ih _ _ h2)
      congr 1; ring

/-! ### Bounds for `J_k(βN)` from a table -/

/-- Rational lower bound for `J_k(βN)` from a table `El ≤ e^{-βN 2^i} ≤ Eh`. -/
def JLqT (k : ℕ) (bh l2 : ℚ) (I : ℕ) (El Eh : ℕ → ℕ → ℚ) (N : ℕ) : ℚ :=
  ∑ i ∈ Finset.range I, ((i : ℚ) * l2) ^ k * (max 0 (El N i - Eh N (i + 1)) / (bh * N))

/-- Rational upper bound for `J_k(βN)` from a table. -/
def JUqT (k : ℕ) (bl h2 : ℚ) (I : ℕ) (El Eh : ℕ → ℕ → ℚ) (N : ℕ) : ℚ :=
  (∑ i ∈ Finset.range I, (((i : ℚ) + 1) * h2) ^ k * ((Eh N i - El N (i + 1)) / (bl * N))) +
    4 * k.factorial * Eh N (I - 1) / (bl * N) ^ 2

/-- Crude rational upper bound for `J_k(βN)` when `βN > 1`. -/
def JCqT (k : ℕ) (bl : ℚ) (Eh : ℕ → ℕ → ℚ) (N : ℕ) : ℚ :=
  3 * k.factorial * Eh N 0 / (bl * N - 1)

/-- Rational lower bound for `a · J_k(βN)` from a table. -/
def termT (k : ℕ) (bl bh l2 h2 : ℚ) (I Ncut : ℕ) (El Eh : ℕ → ℕ → ℚ) (a N : ℤ) : ℚ :=
  if a = 0 then 0 else
    if N.toNat ≤ Ncut then
      (if 0 < a then a * JLqT k bh l2 I El Eh N.toNat else a * JUqT k bl h2 I El Eh N.toNat)
    else (if 0 < a then 0 else a * JCqT k bl Eh N.toNat)

section BoundsT

variable {k : ℕ} {β : ℝ} {bl bh l2 h2 : ℚ} {I : ℕ} {El Eh : ℕ → ℕ → ℚ}

lemma JLqT_le (hβ : 0 < β) (hbh : β ≤ bh) (hl2 : 0 ≤ l2) (hl2' : (l2 : ℝ) ≤ Real.log 2)
    {N : ℕ} (hE : ∀ i ≤ I, 0 ≤ El N i ∧ (El N i : ℝ) ≤ rexp (-(β * N) * 2 ^ i) ∧
      rexp (-(β * N) * 2 ^ i) ≤ Eh N i) (hN : 1 ≤ N) :
    (JLqT k bh l2 I El Eh N : ℝ) ≤ JK k (β * N) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hc : 0 < β * N := by positivity
  refine le_trans ?_ (JK_lower hc I)
  unfold JLqT
  push_cast
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi' : i < I := Finset.mem_range.1 hi
  obtain ⟨-, hl, -⟩ := hE i hi'.le
  obtain ⟨-, -, hh⟩ := hE (i + 1) hi'
  set D := rexp (-(β * N) * 2 ^ i) - rexp (-(β * N) * 2 ^ (i + 1))
  have hD0 : 0 ≤ D := by
    have : rexp (-(β * N) * 2 ^ (i + 1)) ≤ rexp (-(β * N) * 2 ^ i) := by
      apply Real.exp_le_exp.2
      have : (2 : ℝ) ^ i ≤ 2 ^ (i + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ i)
      nlinarith
    simp only [D]; linarith
  have hD : (El N i : ℝ) - (Eh N (i + 1) : ℝ) ≤ D := by simp only [D]; linarith
  have hA : ((i : ℝ) * l2) ^ k ≤ ((i : ℝ) * Real.log 2) ^ k := by
    have : (0 : ℝ) ≤ (i : ℝ) * l2 := by positivity
    exact pow_le_pow_left₀ this (mul_le_mul_of_nonneg_left hl2' (Nat.cast_nonneg i)) k
  have hB : max 0 ((El N i : ℝ) - (Eh N (i + 1) : ℝ)) / ((bh : ℝ) * N) ≤ D / (β * N) :=
    div_le_div₀ hD0 (max_le hD0 hD) hc (mul_le_mul_of_nonneg_right hbh (by positivity))
  have hbh0 : (0 : ℝ) < bh := lt_of_lt_of_le hβ hbh
  exact mul_le_mul hA hB (div_nonneg (le_max_left _ _) (by positivity)) (by positivity)

lemma JK_le_JUqT (hbl0 : 0 < bl) (hbl : (bl : ℝ) ≤ β) (hh2 : Real.log 2 ≤ h2) (hI : 1 ≤ I)
    {N : ℕ} (hE : ∀ i ≤ I, 0 ≤ El N i ∧ (El N i : ℝ) ≤ rexp (-(β * N) * 2 ^ i) ∧
      rexp (-(β * N) * 2 ^ i) ≤ Eh N i) (hN : 1 ≤ N) :
    JK k (β * N) ≤ (JUqT k bl h2 I El Eh N : ℝ) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hbl0' : (0 : ℝ) < bl := by exact_mod_cast hbl0
  have hβ : 0 < β := lt_of_lt_of_le hbl0' hbl
  have hc : 0 < β * N := by positivity
  have hcl : (bl : ℝ) * N ≤ β * N := mul_le_mul_of_nonneg_right hbl (by positivity)
  have hblN : (0 : ℝ) < bl * N := by positivity
  refine le_trans (JK_upper hc I) ?_
  unfold JUqT
  push_cast
  refine add_le_add (Finset.sum_le_sum fun i hi ↦ ?_) ?_
  · have hi' : i < I := Finset.mem_range.1 hi
    obtain ⟨-, -, hh⟩ := hE i hi'.le
    obtain ⟨-, hl, -⟩ := hE (i + 1) hi'
    set D := rexp (-(β * N) * 2 ^ i) - rexp (-(β * N) * 2 ^ (i + 1))
    have hD0 : 0 ≤ D := by
      have : rexp (-(β * N) * 2 ^ (i + 1)) ≤ rexp (-(β * N) * 2 ^ i) := by
        apply Real.exp_le_exp.2
        have : (2 : ℝ) ^ i ≤ 2 ^ (i + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ i)
        nlinarith
      simp only [D]; linarith
    have hD : D ≤ (Eh N i : ℝ) - (El N (i + 1) : ℝ) := by simp only [D]; linarith
    have hA : (((i : ℝ) + 1) * Real.log 2) ^ k ≤ (((i : ℝ) + 1) * h2) ^ k := by
      have : (0 : ℝ) ≤ ((i : ℝ) + 1) * Real.log 2 := by positivity
      exact pow_le_pow_left₀ this (mul_le_mul_of_nonneg_left hh2 (by positivity)) k
    have hB : D / (β * N) ≤ ((Eh N i : ℝ) - (El N (i + 1) : ℝ)) / ((bl : ℝ) * N) :=
      div_le_div₀ (hD0.trans hD) hD hblN hcl
    have hh20 : (0 : ℝ) ≤ h2 := le_trans (Real.log_pos one_lt_two).le hh2
    exact mul_le_mul hA hB (by positivity) (pow_nonneg (by positivity) k)
  · obtain ⟨J, rfl⟩ : ∃ J, I = J + 1 := ⟨I - 1, by omega⟩
    obtain ⟨-, -, hh⟩ := hE J (by omega)
    have he : rexp (-(β * N / 2) * 2 ^ (J + 1)) = rexp (-(β * N) * 2 ^ J) := by
      congr 1; ring
    rw [he, show J + 1 - 1 = J by omega]
    have h2 : ((bl : ℝ) * N) ^ 2 ≤ (β * N) ^ 2 := pow_le_pow_left₀ hblN.le hcl 2
    have h3 : 0 ≤ rexp (-(β * N) * 2 ^ J) := (Real.exp_pos _).le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hq0 : (0 : ℝ) ≤ Eh N J := le_trans (Real.exp_pos _).le hh
    calc 4 * k.factorial * rexp (-(β * N) * 2 ^ J) * ((bl : ℝ) * N) ^ 2
        ≤ 4 * k.factorial * (Eh N J : ℝ) * (β * N) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hh (by positivity)) h2 (by positivity)
            (mul_nonneg (by positivity) hq0)
      _ = _ := by ring

lemma JK_le_JCqT (_hbl0 : 0 < bl) (hbl : (bl : ℝ) ≤ β) {N : ℕ}
    (hq0 : rexp (-(β * N) * 2 ^ 0) ≤ Eh N 0) (hN : 1 < (bl : ℝ) * N) :
    JK k (β * N) ≤ (JCqT k bl Eh N : ℝ) := by
  have hcl : (bl : ℝ) * N ≤ β * N := mul_le_mul_of_nonneg_right hbl (by positivity)
  refine le_trans (JK_crude (by linarith)) ?_
  unfold JCqT
  push_cast
  rw [pow_zero, mul_one] at hq0
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have hq00 : (0 : ℝ) ≤ Eh N 0 := le_trans (Real.exp_pos _).le hq0
  calc 3 * k.factorial * rexp (-(β * N)) * ((bl : ℝ) * N - 1)
      ≤ 3 * k.factorial * (Eh N 0 : ℝ) * (β * N - 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hq0 (by positivity)) (by linarith)
          (by linarith) (by positivity)
    _ = _ := by ring

theorem termT_le {Ncut : ℕ} (hbl0 : 0 < bl) (hbl : (bl : ℝ) ≤ β) (hbh : β ≤ bh) (hl2 : 0 ≤ l2)
    (hl2' : (l2 : ℝ) ≤ Real.log 2) (hh2 : Real.log 2 ≤ h2) (hI : 1 ≤ I)
    (hcut : 1 < (bl : ℝ) * (Ncut + 1))
    (hE : ∀ N i : ℕ, 0 ≤ El N i ∧ (El N i : ℝ) ≤ rexp (-(β * N) * 2 ^ i) ∧
      rexp (-(β * N) * 2 ^ i) ≤ Eh N i) {a N : ℤ} (h0 : a = 0 ∨ 0 < N) :
    (termT k bl bh l2 h2 I Ncut El Eh a N : ℝ) ≤ a * JK k (β * N) := by
  have hbl0' : (0 : ℝ) < bl := by exact_mod_cast hbl0
  have hβ : 0 < β := lt_of_lt_of_le hbl0' hbl
  unfold termT
  rcases h0 with ha | hN
  · simp [ha]
  by_cases ha : a = 0
  · simp [ha]
  rw [if_neg ha]
  have hNn : (N.toNat : ℝ) = (N : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hN.le
  have hN1 : 1 ≤ N.toNat := by omega
  rw [← hNn]
  have hE' := fun i (_ : i ≤ I) ↦ hE N.toNat i
  split_ifs with hc hpos hpos
  · push_cast
    exact mul_le_mul_of_nonneg_left (JLqT_le hβ hbh hl2 hl2' hE' hN1)
      (by exact_mod_cast hpos.le)
  · push_cast
    have : (a : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 hpos
    exact mul_le_mul_of_nonpos_left (JK_le_JUqT hbl0 hbl hh2 hI hE' hN1) this
  · push_cast
    exact mul_nonneg (by exact_mod_cast hpos.le) (JK_nonneg _)
  · push_cast
    have : (a : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 hpos
    have hNc : (Ncut : ℝ) + 1 ≤ N.toNat := by exact_mod_cast (by omega : Ncut + 1 ≤ N.toNat)
    have h1 : 1 < (bl : ℝ) * N.toNat :=
      lt_of_lt_of_le hcut (mul_le_mul_of_nonneg_left hNc hbl0'.le)
    exact mul_le_mul_of_nonpos_left (JK_le_JCqT hbl0 hbl (hE N.toNat 0).2.2 h1) this

end BoundsT

end BSDTrackA.Family
