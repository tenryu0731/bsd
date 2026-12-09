import BsdB.ShaAssembly
import BsdExp.ConjecturesSha
import Mathlib.Data.Finsupp.Fintype
import Mathlib.Data.ZMod.Basic

/-!
# K-01: a premise-carrying skeleton for "`Ш(E/ℚ)` is finite" (ladder L1, L1′)

Ticket K-01 (`bsd-research/review/R1-round-tickets.md`, track K; pool candidate P04): write
"`Ш(389a1)` is finite" (L1) and "`Ш(y² = x³ − Dx)` is finite" for Banwait's CM rank-2 curves
(L1′) as a Lean skeleton whose unproved steps are named premises with ledger numbers (no `sorry`,
no `axiom`), and decide on the skeleton whether the minimal premise set is weaker than
`[AS-32]` at every prime.

## Design (after Banwait's `FinShaRank2.ClassicalInputs`, rank2sha, arXiv:2609.08431)

Mathlib has no Shafarevich–Tate group. As in rank2sha, `Ш` is abstract data: a torsion abelian
group `A` (`ShaModel.A`), whose `p`-primary component stands for `Ш[p^∞]`. Unlike rank2sha (one
prime at a time, `Ш` on the dual side per prime), **one group carries all primes**, because
finiteness of `Ш` is a statement about all primes at once (`BsdB.ShaAssembly`).

At each prime `p` outside a finite excluded set `S0` (bad primes, `2`, `3`, primes where the
large-image or main-conjecture hypotheses fail) a `PrimeLayer` records the numbers attached to
`p` and the **known theorems** relating them, as structure fields (assumed on citation, not
formalised, like rank2sha's interface):

| field | meaning | source (strength: known) |
|---|---|---|
| `s_eq` | `corank Sel_{p^∞} = r + corank Ш[p^∞]` | Kummer sequence |
| `kato_ord`, `kato_val` | `char_Λ X_∞ ∣ L_p` (orders, integral leading terms) | Kato, Astérisque 295, Thm 17.4 (`[AS-11]`) |
| `control` | `corank Sel(ℚ) ≤ ord_T char` | Mazur control + structure theorem |
| `schneider_selmer` | equality iff the Selmer height is non-degenerate | Schneider 1985, Perrin-Riou 1992; Howard Cor. 4.3(a) (`[AS-28]` is the right side) |
| `sel_iff_reg` | `Ш[p^∞]` finite ⇒ (`Sch^Sel_p ⇔ Sch_p`) | L-09 `selmerNoJordan_iff_schneider_of_sha` |
| `leading` | `Ш[p^∞]` finite, `Reg_p ≠ 0` ⇒ `v(char^*) = t + v(Reg_p/p^r)` | Perrin-Riou, Schneider (leading term) |
| `parity` | `corank Sel ≡ r mod 2` | `p`-parity (Dokchitser–Dokchitser, `[AS-30]`) and `ord_an = r` |

For supersingular `p` (infinitely many for 389a1, Elkies; the inert primes for the CM curves) the
fields stand for the signed or `D_p`-valued objects (Kobayashi, Sprung, Wan, Pollack–Rubin);
these identifications are recalled from memory and not checked here.

`Sch_p` (`regNondeg`) is `[AS-13]`, equivalent to `[AS-32] ∧ [AS-33]` at `p` (X-17,
`det_ne_zero_iff`); for supersingular `p` it is `[AS-32]` alone (A-40).

## Results

* `PrimeLayer.c_eq_zero_of_slack`: `[AS-65]` (`ord L_p ≤ r + 1`) ⇒ `Ш[p^∞]` finite (Kato,
  control, parity only).
* `PrimeLayer.trivial_of_unit`: `[AS-66]` (Banwait's unit) ⇒ `Ш[p^∞] = 0 ∧ Sch_p ∧ Reg_p/p^r` a
  unit (Kato, control, Perrin-Riou; no main conjecture) — the forward half of Banwait's Thm A.
* `PrimeLayer.exact_iff`: with `[AS-12]`, `[AS-67]` ⇔ `Ш[p^∞] = 0 ∧ Sch_p`.
* `shaFinite_of_slack_unit`, `shaFinite_of_slack_exact`: **the skeleton** —
  `Ш` finite from `[AS-14]` at the excluded primes, `[AS-65]` at every other prime, and
  `[AS-66]` (resp. `[AS-12] ∧ [AS-67]`) at all but finitely many primes.
* `exact_cofinite_of_finite`: conversely, with `[AS-12]`, `Ш` finite and `Sch_p` for almost all
  `p` give `[AS-67]` for almost all `p` — the cofinite premise is exactly "`Ш[p^∞] = 0` and
  `Sch_p` for almost all `p`", nothing weaker.
* Worlds (`ShaModel`s satisfying every field): `perfect_world` (premises satisfiable, not
  vacuous), `reg_all_infinite_world` (`Sch_p` at **every** `p` and `[AS-12]` everywhere, yet `Ш`
  infinite: `[AS-32]`(∀p) does not give `Ш` finite), `slack_not_reg_world` (all premises of the
  skeleton and `Ш` finite, yet `Sch_p` fails at a prime: the premises do not give `[AS-32]`(∀p)),
  `degenerate_undecided` (at a prime with `Sch_p` false, the analytic data `ord L_p`, `v(L_p^*)`
  and the known layer do not decide `Ш[p^∞] = 0`).

Strength (ticket question): the skeleton's premises and `[AS-32]`(∀p) are incomparable; the
premises imply `Sch_p` at all but finitely many `p` and need, beyond it, `Ш[p^∞] = 0` at all but
finitely many `p` — the uniform half of `O1` itself, not a regulator statement. See
`bsd-research/log/K.md` (K1–K3).
-/

open AddCommGroup

universe u

namespace BsdExp.ShaSkeleton

/-- **The data and known theorems at one prime `p`** for a curve of Mordell–Weil rank `r`
(see the table in the module docstring). Numbers are abstract data standing for:
`s = corank Sel_{p^∞}(E/ℚ)`, `c = corank Ш[p^∞]`, `ordC = ord_{T=0} char_Λ X_∞`,
`ordL = ord_{T=0} L_p`, `vC`, `vL` = valuations of the normalised leading coefficients,
`selNondeg = Sch^Sel_p` (`[AS-28]`), `regNondeg = Sch_p` (`[AS-13]`), `vReg = v_p(Reg_p/p^r)`
(meaningful when `regNondeg`), `t = log_p #Ш[p^∞]` (meaningful when `c = 0`). -/
structure PrimeLayer (r : ℕ) where
  s : ℕ
  c : ℕ
  ordC : ℕ∞
  ordL : ℕ∞
  vC : ℕ
  vL : ℕ
  selNondeg : Prop
  regNondeg : Prop
  vReg : ℕ
  t : ℕ
  /-- Kummer sequence: `corank Sel = rank + corank Ш[p^∞]`. -/
  s_eq : s = r + c
  /-- Kato's divisibility, orders (`[AS-11]`). -/
  kato_ord : ordC ≤ ordL
  /-- Kato's divisibility, integral leading terms (`[AS-11]`, large-image form). -/
  kato_val : ordC = ordL → vC ≤ vL
  /-- Mazur control and the structure theorem: `corank Sel(ℚ) ≤ ord_T char`. -/
  control : (s : ℕ∞) ≤ ordC
  /-- Schneider / Perrin-Riou: equality iff the Selmer height pairing is non-degenerate. -/
  schneider_selmer : (s : ℕ∞) = ordC ↔ selNondeg
  /-- L-09: with `Ш[p^∞]` finite the Selmer and Mordell–Weil heights agree. -/
  sel_iff_reg : c = 0 → (selNondeg ↔ regNondeg)
  /-- Perrin-Riou / Schneider leading term (normalisation absorbed in `vC`, `vReg`). -/
  leading : c = 0 → regNondeg → vC = t + vReg
  /-- `p`-parity (`[AS-30]`) with `ord_an = r`. -/
  parity : s % 2 = r % 2

namespace PrimeLayer

variable {r : ℕ} (L : PrimeLayer r)

/-- `ord L_p ≤ r + 1` gives `Ш[p^∞]` finite: `r + c = s ≤ ord char ≤ ord L_p ≤ r + 1` and `c` is
even by parity. Uses Kato, control and parity only. -/
theorem c_eq_zero_of_slack (h : Conj.PadicRankSlack r L.ordL) : L.c = 0 := by
  have h1 : ((L.s : ℕ) : ℕ∞) ≤ ((r + 1 : ℕ) : ℕ∞) := L.control.trans (L.kato_ord.trans h)
  have h2 : L.s ≤ r + 1 := by exact_mod_cast h1
  have h3 := L.parity
  have h4 := L.s_eq
  omega

/-- The rank-`r` collapse: `ord L_p = r` forces `corank Sel = ord char = r`, hence `Ш[p^∞]`
finite and `Sch^Sel_p`. -/
theorem collapse (h : L.ordL = (r : ℕ∞)) : L.c = 0 ∧ L.ordC = L.ordL ∧ L.selNondeg := by
  have hs : r ≤ L.s := by rw [L.s_eq]; exact Nat.le_add_right r L.c
  have h1 : ((L.s : ℕ) : ℕ∞) ≤ (r : ℕ∞) := L.control.trans (L.kato_ord.trans h.le)
  have h2 : L.s ≤ r := by exact_mod_cast h1
  have hsr : L.s = r := le_antisymm h2 hs
  have hc : L.c = 0 := by have := L.s_eq; omega
  have hC : L.ordC = (r : ℕ∞) :=
    le_antisymm (L.kato_ord.trans h.le) (by
      calc (r : ℕ∞) = (L.s : ℕ∞) := by rw [hsr]
        _ ≤ L.ordC := L.control)
  refine ⟨hc, hC.trans h.symm, L.schneider_selmer.1 ?_⟩
  rw [hC, hsr]

/-- **Forward half of Banwait's Theorem A, at one prime** (`[AS-66]` ⇒ `Ш[p^∞] = 0`): Kato,
control and Perrin-Riou's leading term suffice (no main conjecture). -/
theorem trivial_of_unit (h : Conj.UnitLeadingTerm r L.ordL L.vL) :
    L.c = 0 ∧ L.regNondeg ∧ L.t = 0 ∧ L.vReg = 0 := by
  obtain ⟨hc, hCL, hsel⟩ := L.collapse h.1
  have hreg : L.regNondeg := (L.sel_iff_reg hc).1 hsel
  have hv : L.vC ≤ L.vL := L.kato_val hCL
  have hl := L.leading hc hreg
  have h0 := h.2
  refine ⟨hc, hreg, ?_, ?_⟩ <;> omega

/-- With the integral main conjecture at `p`, `[AS-67]` is exactly `Ш[p^∞] = 0 ∧ Sch_p`
(`c = 0`, `t = 0`, `regNondeg`). -/
theorem exact_iff (hI : Conj.IMCLayer L.ordC L.ordL L.vC L.vL) :
    Conj.ExactLeadingTerm r L.ordL L.vL L.vReg ↔ L.c = 0 ∧ L.t = 0 ∧ L.regNondeg := by
  constructor
  · rintro ⟨hord, hv⟩
    obtain ⟨hc, -, hsel⟩ := L.collapse hord
    have hreg : L.regNondeg := (L.sel_iff_reg hc).1 hsel
    have hl := L.leading hc hreg
    have := hI.2
    exact ⟨hc, by omega, hreg⟩
  · rintro ⟨hc, ht, hreg⟩
    have hsel : L.selNondeg := (L.sel_iff_reg hc).2 hreg
    have hsC : (L.s : ℕ∞) = L.ordC := L.schneider_selmer.2 hsel
    have hsr : L.s = r := by have := L.s_eq; omega
    refine ⟨?_, ?_⟩
    · rw [← hI.1, ← hsC, hsr]
    · have hl := L.leading hc hreg
      have := hI.2
      omega

end PrimeLayer

/-- **The global model.** `A` stands for `Ш(E/ℚ)` (torsion: Galois cohomology in degree one is
torsion, known). `S0` is the finite excluded set; `layer p` is the `PrimeLayer` at a prime
`p ∉ S0` (junk elsewhere). The two link fields identify `Ш[p^∞]` (the `p`-primary component of
`A`) with the layer: it is finite iff `c = 0`, and then it has order `p^t`. -/
structure ShaModel (r : ℕ) where
  A : Type u
  [grp : AddCommGroup A]
  torsion : IsAddTorsion A
  S0 : Finset ℕ
  layer : ℕ → PrimeLayer r
  link_finite : ∀ p, p.Prime → p ∉ S0 →
    (Finite (primaryComponent A p) ↔ (layer p).c = 0)
  link_card : ∀ p, p.Prime → p ∉ S0 → (layer p).c = 0 →
    Nat.card (primaryComponent A p) = p ^ (layer p).t

attribute [instance] ShaModel.grp

namespace ShaModel

variable {r : ℕ} (M : ShaModel r)

/-- At a prime outside `S0` with `c = 0` and `t = 0`, `Ш[p^∞] = 0`. -/
theorem eq_zero_of_trivial {p : ℕ} (hp : p.Prime) (hpS : p ∉ M.S0) (hc : (M.layer p).c = 0)
    (ht : (M.layer p).t = 0) : ∀ a ∈ primaryComponent M.A p, a = 0 := by
  have hfin : Finite (primaryComponent M.A p) := (M.link_finite p hp hpS).2 hc
  have hcard : Nat.card (primaryComponent M.A p) = 1 := by
    rw [M.link_card p hp hpS hc, ht, pow_zero]
  intro a ha
  have hsub : Subsingleton (primaryComponent M.A p) := (Nat.card_eq_one_iff_unique.1 hcard).1
  have := hsub.elim ⟨a, ha⟩ 0
  exact congrArg Subtype.val this

/-- Assembly from the layers: `Ш[p^∞]` finite at every prime and trivial (`c = t = 0`) outside a
finite set of primes `E` ⇒ `A` finite. -/
theorem finite_of_layers (hS0 : ∀ p ∈ M.S0, p.Prime → Conj.ShaPrimaryFin M.A p)
    (hc : ∀ p, p.Prime → p ∉ M.S0 → (M.layer p).c = 0)
    (E : Set ℕ) (hE : E.Finite)
    (htriv : ∀ p, p.Prime → p ∉ M.S0 → p ∉ E → (M.layer p).t = 0) : Finite M.A := by
  classical
  let S : Finset ℕ := (M.S0 ∪ hE.toFinset).filter Nat.Prime
  refine BsdB.ShaAssembly.finite_of_primaryComponent S M.A M.torsion ?_ ?_
  · intro q hq hqS
    have hq0 : q ∉ M.S0 := fun h => hqS (Finset.mem_filter.2 ⟨Finset.mem_union_left _ h, hq⟩)
    have hqE : q ∉ E := fun h =>
      hqS (Finset.mem_filter.2 ⟨Finset.mem_union_right _ (hE.mem_toFinset.2 h), hq⟩)
    exact M.eq_zero_of_trivial hq hq0 (hc q hq hq0) (htriv q hq hq0 hqE)
  · intro q hqS
    obtain ⟨-, hq⟩ := Finset.mem_filter.1 hqS
    by_cases hq0 : q ∈ M.S0
    · exact hS0 q hq0 hq
    · exact (M.link_finite q hq hq0).2 (hc q hq hq0)

/-- **The skeleton, Banwait form.** `[AS-14]` at the excluded primes, `[AS-65]` at every other
prime and `[AS-66]` (Banwait's unit) at all primes outside a finite set `E` ⇒ `Ш` finite.
Known inputs only through the layer fields (no main conjecture). The cofinite `[AS-66]` is
expected to be false (see its docstring), so this form is a map, not a route. -/
theorem shaFinite_of_slack_unit (hS0 : ∀ p ∈ M.S0, p.Prime → Conj.ShaPrimaryFin M.A p)
    (hslack : ∀ p, p.Prime → p ∉ M.S0 → Conj.PadicRankSlack r (M.layer p).ordL)
    (E : Set ℕ) (hE : E.Finite)
    (hunit : ∀ p, p.Prime → p ∉ M.S0 → p ∉ E →
      Conj.UnitLeadingTerm r (M.layer p).ordL (M.layer p).vL) : Finite M.A :=
  M.finite_of_layers hS0 (fun p hp hpS => (M.layer p).c_eq_zero_of_slack (hslack p hp hpS)) E hE
    (fun p hp hpS hpE => ((M.layer p).trivial_of_unit (hunit p hp hpS hpE)).2.2.1)

/-- **The skeleton, main-conjecture form.** `[AS-14]` at the excluded primes, `[AS-65]` at every
other prime, `[AS-12]` at every prime outside `S0` and `[AS-67]` outside a finite set ⇒ `Ш`
finite. -/
theorem shaFinite_of_slack_exact (hS0 : ∀ p ∈ M.S0, p.Prime → Conj.ShaPrimaryFin M.A p)
    (hslack : ∀ p, p.Prime → p ∉ M.S0 → Conj.PadicRankSlack r (M.layer p).ordL)
    (hI : ∀ p, p.Prime → p ∉ M.S0 →
      Conj.IMCLayer (M.layer p).ordC (M.layer p).ordL (M.layer p).vC (M.layer p).vL)
    (E : Set ℕ) (hE : E.Finite)
    (hexact : ∀ p, p.Prime → p ∉ M.S0 → p ∉ E →
      Conj.ExactLeadingTerm r (M.layer p).ordL (M.layer p).vL (M.layer p).vReg) :
    Finite M.A :=
  M.finite_of_layers hS0 (fun p hp hpS => (M.layer p).c_eq_zero_of_slack (hslack p hp hpS)) E hE
    (fun p hp hpS hpE => (((M.layer p).exact_iff (hI p hp hpS)).1 (hexact p hp hpS hpE)).2.1)

/-- **Necessity of the cofinite premise.** With `[AS-12]` outside `S0`, if `Ш` is finite and
`Sch_p` holds outside a finite set `E`, then `[AS-67]` holds outside a finite set. So the cofinite
premise of `shaFinite_of_slack_exact` is equivalent to "`Ш[p^∞] = 0` and `Sch_p` for almost all
`p`". -/
theorem exact_cofinite_of_finite
    (hI : ∀ p, p.Prime → p ∉ M.S0 →
      Conj.IMCLayer (M.layer p).ordC (M.layer p).ordL (M.layer p).vC (M.layer p).vL)
    [Finite M.A] (E : Set ℕ) (hE : E.Finite)
    (hreg : ∀ p, p.Prime → p ∉ M.S0 → p ∉ E → (M.layer p).regNondeg) :
    ∃ E' : Set ℕ, E'.Finite ∧ ∀ p, p.Prime → p ∉ M.S0 → p ∉ E' →
      Conj.ExactLeadingTerm r (M.layer p).ordL (M.layer p).vL (M.layer p).vReg := by
  classical
  refine ⟨E ∪ {p | p ∣ Nat.card M.A}, hE.union ?_, ?_⟩
  · exact (Set.finite_le_nat (Nat.card M.A)).subset
      (fun p hp => Nat.le_of_dvd Nat.card_pos hp)
  · intro p hp hpS hpE'
    have hpE : p ∉ E := fun h => hpE' (Or.inl h)
    have hpd : ¬ p ∣ Nat.card M.A := fun h => hpE' (Or.inr h)
    have hzero := BsdB.ShaAssembly.primaryComponent_eq_zero_of_not_dvd_card hp hpd
    have hc : (M.layer p).c = 0 := (M.link_finite p hp hpS).1 inferInstance
    have hcard := M.link_card p hp hpS hc
    have hone : Nat.card (primaryComponent M.A p) = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun a b => Subtype.ext ((hzero a a.2).trans (hzero b b.2).symm)⟩, ⟨0⟩⟩
    have ht : (M.layer p).t = 0 := by
      rw [hone] at hcard
      exact (Nat.pow_eq_one.1 hcard.symm).resolve_left hp.one_lt.ne'
    exact ((M.layer p).exact_iff (hI p hp hpS)).2 ⟨hc, ht, hreg p hp hpS hpE⟩

end ShaModel

/-! ### Worlds

All layers below satisfy every known-theorem field and the main conjecture `[AS-12]`, so the
non-implications are relative to exactly the inputs the skeleton uses. They are not models of an
actual curve. -/

/-- The "perfect" layer of rank `r`: `Ш[p^∞] = 0`, `ord L_p = r`, all heights non-degenerate,
all leading terms units. -/
def perfectLayer (r : ℕ) : PrimeLayer r where
  s := r
  c := 0
  ordC := r
  ordL := r
  vC := 0
  vL := 0
  selNondeg := True
  regNondeg := True
  vReg := 0
  t := 0
  s_eq := rfl
  kato_ord := le_rfl
  kato_val := fun _ => le_rfl
  control := le_rfl
  schneider_selmer := ⟨fun _ => trivial, fun _ => rfl⟩
  sel_iff_reg := fun _ => Iff.rfl
  leading := fun _ _ => rfl
  parity := rfl

theorem perfectLayer_imc (r : ℕ) :
    Conj.IMCLayer (perfectLayer r).ordC (perfectLayer r).ordL (perfectLayer r).vC
      (perfectLayer r).vL := ⟨rfl, rfl⟩

/-- In the trivial group every primary component is zero. -/
theorem punit_primary_eq (p : ℕ) : ∀ a ∈ primaryComponent PUnit p, a = 0 :=
  fun _ _ => Subsingleton.elim _ _

/-- **Non-vacuity**: a model with `Ш = 0` and the perfect layer at every prime satisfies every
premise of `shaFinite_of_slack_unit` and `shaFinite_of_slack_exact`. -/
def perfectModel (r : ℕ) : ShaModel.{0} r where
  A := PUnit
  torsion := isAddTorsion_of_finite
  S0 := ∅
  layer := fun _ => perfectLayer r
  link_finite := fun _ _ _ => ⟨fun _ => rfl, fun _ => inferInstance⟩
  link_card := fun p _ _ _ => by
    show Nat.card (primaryComponent PUnit p) = p ^ 0
    rw [pow_zero, Nat.card_eq_one_iff_unique]
    exact ⟨inferInstance, ⟨0⟩⟩

theorem perfect_world (r : ℕ) :
    (∀ p, p.Prime → p ∉ (perfectModel r).S0 →
      Conj.PadicRankSlack r ((perfectModel r).layer p).ordL ∧
      Conj.UnitLeadingTerm r ((perfectModel r).layer p).ordL ((perfectModel r).layer p).vL ∧
      Conj.ExactLeadingTerm r ((perfectModel r).layer p).ordL ((perfectModel r).layer p).vL
        ((perfectModel r).layer p).vReg ∧
      Conj.IMCLayer ((perfectModel r).layer p).ordC ((perfectModel r).layer p).ordL
        ((perfectModel r).layer p).vC ((perfectModel r).layer p).vL) ∧
    Finite (perfectModel r).A := by
  refine ⟨fun p _ _ => ⟨?_, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ?_⟩
  swap
  · show Finite PUnit
    infer_instance
  show ((r : ℕ) : ℕ∞) ≤ ((r + 1 : ℕ) : ℕ∞)
  exact_mod_cast Nat.le_succ r

/-! #### `Sch_p` at every prime does not give `Ш` finite -/

/-- The layer of rank `2` with `corank Ш[p^∞] = 2`: `corank Sel = ord char = ord L_p = 4`,
Selmer and Mordell–Weil heights non-degenerate. -/
def coranktwoLayer : PrimeLayer 2 where
  s := 4
  c := 2
  ordC := 4
  ordL := 4
  vC := 0
  vL := 0
  selNondeg := True
  regNondeg := True
  vReg := 0
  t := 0
  s_eq := rfl
  kato_ord := le_rfl
  kato_val := fun _ => le_rfl
  control := le_rfl
  schneider_selmer := ⟨fun _ => trivial, fun _ => rfl⟩
  sel_iff_reg := fun h => absurd h (by decide)
  leading := fun h => absurd h (by decide)
  parity := rfl

/-- In a group killed by `n`, the `q`-primary component is zero for every `q` coprime to `n`. -/
theorem primary_eq_zero_of_nsmul {A : Type*} [AddCommGroup A] {n q : ℕ}
    (hn : ∀ x : A, n • x = 0) (hq : Nat.Coprime q n) :
    ∀ a ∈ primaryComponent A q, a = 0 := by
  intro a ha
  obtain ⟨k, hk⟩ := (mem_primaryComponent).1 ha
  have h1 : addOrderOf a ∣ q ^ k := addOrderOf_dvd_of_nsmul_eq_zero hk
  have h2 : addOrderOf a ∣ n := addOrderOf_dvd_of_nsmul_eq_zero (hn a)
  have h3 : addOrderOf a ∣ Nat.gcd (q ^ k) n := Nat.dvd_gcd h1 h2
  rw [Nat.Coprime.gcd_eq_one (Nat.Coprime.pow_left k hq)] at h3
  exact AddMonoid.addOrderOf_eq_one_iff.1 (Nat.dvd_one.1 h3)

/-- A primary component all of whose elements are zero has one element. -/
theorem card_primary_eq_one {A : Type*} [AddCommGroup A] {q : ℕ}
    (h : ∀ a ∈ primaryComponent A q, a = 0) : Nat.card (primaryComponent A q) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun a b => Subtype.ext ((h a a.2).trans (h b b.2).symm)⟩, ⟨0⟩⟩

/-- A primary component all of whose elements are zero is finite. -/
theorem finite_primary_of_eq_zero {A : Type*} [AddCommGroup A] {q : ℕ}
    (h : ∀ a ∈ primaryComponent A q, a = 0) : Finite (primaryComponent A q) :=
  Nat.finite_of_card_ne_zero (by rw [card_primary_eq_one h]; exact one_ne_zero)

/-- `3 • x = 0` in `ℕ →₀ ZMod 3`. -/
theorem three_nsmul_eq_zero (x : ℕ →₀ ZMod 3) : (3 : ℕ) • x = 0 := by
  ext n
  rw [Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply, nsmul_eq_mul, ZMod.natCast_self,
    zero_mul]

/-- In `ℕ →₀ ZMod 3` the `3`-primary component is everything, hence infinite. -/
theorem f3_primary_three_not_finite : ¬ Finite (primaryComponent (ℕ →₀ ZMod 3) 3) := by
  intro h
  let g : (ℕ →₀ ZMod 3) → primaryComponent (ℕ →₀ ZMod 3) 3 := fun a =>
    ⟨a, (mem_primaryComponent).2 ⟨1, by rw [pow_one]; exact three_nsmul_eq_zero a⟩⟩
  have : Finite (ℕ →₀ ZMod 3) := Finite.of_injective g (fun a b hab => congrArg Subtype.val hab)
  exact not_finite (ℕ →₀ ZMod 3)

/-- The rank-`2` model `A = ℕ →₀ ZMod 3` (`Ш[3^∞]` infinite, `Ш[q^∞] = 0` for `q ≠ 3`) with the
corank-two layer at `3` and the perfect layer elsewhere. -/
noncomputable def infiniteModel : ShaModel.{0} 2 where
  A := ℕ →₀ ZMod 3
  torsion := fun x => (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨3, by norm_num, three_nsmul_eq_zero x⟩
  S0 := ∅
  layer := fun p => if p = 3 then coranktwoLayer else perfectLayer 2
  link_finite := fun p hp _ => by
    by_cases h3 : p = 3
    · subst h3
      simp only [↓reduceIte]
      exact ⟨fun h => absurd h f3_primary_three_not_finite, fun h => absurd h (by decide)⟩
    · simp only [h3, ↓reduceIte]
      refine ⟨fun _ => rfl, fun _ => finite_primary_of_eq_zero ?_⟩
      exact primary_eq_zero_of_nsmul three_nsmul_eq_zero
        ((Nat.coprime_primes hp Nat.prime_three).2 h3)
  link_card := fun p hp _ hc => by
    by_cases h3 : p = 3
    · subst h3
      simp only [↓reduceIte] at hc
      exact absurd hc (by decide)
    · simp only [h3, ↓reduceIte]
      rw [card_primary_eq_one (primary_eq_zero_of_nsmul three_nsmul_eq_zero
        ((Nat.coprime_primes hp Nat.prime_three).2 h3))]
      rfl

/-- **`Sch_p` at every prime does not give `Ш` finite.** In `infiniteModel` every layer has
`Sch_p` (hence `[AS-32]` at every `p`) and satisfies the main conjecture `[AS-12]`, yet `Ш` is
infinite. (`[AS-65]` fails at `p = 3`: `ord L_3 = 4`.) -/
theorem reg_all_infinite_world :
    (∀ p, p.Prime → p ∉ infiniteModel.S0 → (infiniteModel.layer p).regNondeg ∧
      Conj.IMCLayer (infiniteModel.layer p).ordC (infiniteModel.layer p).ordL
        (infiniteModel.layer p).vC (infiniteModel.layer p).vL) ∧
    ¬ Finite infiniteModel.A := by
  refine ⟨fun p _ _ => ?_, fun h => f3_primary_three_not_finite ?_⟩
  swap
  · change Finite (ℕ →₀ ZMod 3) at h
    infer_instance
  by_cases h3 : p = 3
  · subst h3
    exact ⟨trivial, rfl, rfl⟩
  · simp only [infiniteModel, h3, ↓reduceIte]
    exact ⟨trivial, rfl, rfl⟩

/-! #### The skeleton's premises do not give `Sch_p` at every prime -/

/-- A rank-`2` layer with degenerate heights: `corank Sel = 2`, `ord char = ord L_p = 3`,
`Ш[p^∞]` finite of order `p^t`. Every field holds for every `t` (the leading-term field is vacuous
because `Sch_p` fails). -/
def degenerateLayer (t : ℕ) : PrimeLayer 2 where
  s := 2
  c := 0
  ordC := ((3 : ℕ) : ℕ∞)
  ordL := ((3 : ℕ) : ℕ∞)
  vC := 0
  vL := 0
  selNondeg := False
  regNondeg := False
  vReg := 0
  t := t
  s_eq := rfl
  kato_ord := le_rfl
  kato_val := fun _ => le_rfl
  control := by exact_mod_cast (by norm_num : (2 : ℕ) ≤ 3)
  schneider_selmer := ⟨fun h => absurd (by exact_mod_cast h : (2 : ℕ) = 3) (by norm_num),
    False.elim⟩
  sel_iff_reg := fun _ => Iff.rfl
  leading := fun _ h => h.elim
  parity := rfl

/-- `Ш = 0`, the degenerate layer at `5`, the perfect layer elsewhere. -/
def slackModel : ShaModel.{0} 2 where
  A := PUnit
  torsion := isAddTorsion_of_finite
  S0 := ∅
  layer := fun p => if p = 5 then degenerateLayer 0 else perfectLayer 2
  link_finite := fun p _ _ => by
    by_cases h5 : p = 5
    · subst h5
      simp only [↓reduceIte]
      exact ⟨fun _ => rfl, fun _ => inferInstance⟩
    · simp only [h5, ↓reduceIte]
      exact ⟨fun _ => rfl, fun _ => inferInstance⟩
  link_card := fun p _ _ _ => by
    have h1 : Nat.card (primaryComponent PUnit p) = 1 := card_primary_eq_one (punit_primary_eq p)
    by_cases h5 : p = 5
    · subst h5
      simp only [↓reduceIte]
      rw [h1]
      rfl
    · simp only [h5, ↓reduceIte]
      rw [h1]
      rfl

/-- **The premises do not give `[AS-32]` at every prime.** `slackModel` satisfies every premise of
`shaFinite_of_slack_unit` and `shaFinite_of_slack_exact` (with exceptional set `{5}`), and `Ш` is
finite, yet `Sch_5` fails (`ord L_5 = 3 = r + 1`). So `[AS-65]` is strictly weaker than
`Sch_p` at a prime, and the skeleton's premises do not imply `[AS-32]`(∀p). -/
theorem slack_not_reg_world :
    (∀ p, p.Prime → p ∉ slackModel.S0 →
      Conj.PadicRankSlack 2 (slackModel.layer p).ordL ∧
      Conj.IMCLayer (slackModel.layer p).ordC (slackModel.layer p).ordL
        (slackModel.layer p).vC (slackModel.layer p).vL) ∧
    (∀ p, p.Prime → p ∉ slackModel.S0 → p ∉ ({5} : Set ℕ) →
      Conj.UnitLeadingTerm 2 (slackModel.layer p).ordL (slackModel.layer p).vL ∧
      Conj.ExactLeadingTerm 2 (slackModel.layer p).ordL (slackModel.layer p).vL
        (slackModel.layer p).vReg) ∧
    Finite slackModel.A ∧ ¬ (slackModel.layer 5).regNondeg := by
  refine ⟨fun p _ _ => ?_, fun p _ _ hp5 => ?_, ?_, fun h => h⟩
  rotate_left 2
  · show Finite PUnit
    infer_instance
  · by_cases h5 : p = 5
    · subst h5
      refine ⟨le_rfl, rfl, rfl⟩
    · simp only [slackModel, h5, ↓reduceIte]
      refine ⟨?_, rfl, rfl⟩
      show ((2 : ℕ) : ℕ∞) ≤ ((2 + 1 : ℕ) : ℕ∞)
      exact_mod_cast (by norm_num : (2 : ℕ) ≤ 2 + 1)
  · have h5 : p ≠ 5 := hp5
    simp only [slackModel, h5, ↓reduceIte]
    exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-! #### At a degenerate prime the analytic data do not decide `Ш[p^∞] = 0` -/

/-- `5 • x = 0` in `ZMod 5`. -/
theorem five_nsmul_eq_zero (x : ZMod 5) : (5 : ℕ) • x = 0 := by
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- In `ZMod 5` the `5`-primary component has `5` elements. -/
theorem zmod5_card_primary : Nat.card (primaryComponent (ZMod 5) 5) = 5 := by
  have htop : primaryComponent (ZMod 5) 5 = ⊤ := by
    rw [AddSubgroup.eq_top_iff']
    intro x
    exact (mem_primaryComponent).2 ⟨1, by rw [pow_one]; exact five_nsmul_eq_zero x⟩
  rw [htop, AddSubgroup.card_top, Nat.card_zmod]

/-- `Ш = ℤ/5`, the degenerate layer with `t = 1` at `5`, the perfect layer elsewhere. -/
def sha5Model : ShaModel.{0} 2 where
  A := ZMod 5
  torsion := isAddTorsion_of_finite
  S0 := ∅
  layer := fun p => if p = 5 then degenerateLayer 1 else perfectLayer 2
  link_finite := fun p hp _ => by
    by_cases h5 : p = 5
    · subst h5
      simp only [↓reduceIte]
      exact ⟨fun _ => rfl, fun _ => inferInstance⟩
    · simp only [h5, ↓reduceIte]
      exact ⟨fun _ => rfl, fun _ => inferInstance⟩
  link_card := fun p hp _ _ => by
    by_cases h5 : p = 5
    · subst h5
      simp only [↓reduceIte]
      rw [zmod5_card_primary]
      rfl
    · simp only [h5, ↓reduceIte]
      rw [card_primary_eq_one (primary_eq_zero_of_nsmul five_nsmul_eq_zero
        ((Nat.coprime_primes hp Nat.prime_five).2 h5))]
      rfl

/-- **The analytic data at a degenerate prime do not decide `Ш[p^∞] = 0`.** `slackModel`
(`Ш = 0`) and `sha5Model` (`Ш = ℤ/5`) satisfy every field and `[AS-12]`, and have the same
`ord L_p` and `v(L_p^*)` at every prime; they differ in `Ш[5^∞]`, where `Sch_5` fails. Relative to
the known inputs of the skeleton (no derived-height leading-term formula), a premise in the
analytic data that forces `Ш[p^∞] = 0` must force `Sch_p` there. -/
theorem degenerate_undecided :
    (∀ p, (slackModel.layer p).ordL = (sha5Model.layer p).ordL ∧
      (slackModel.layer p).vL = (sha5Model.layer p).vL) ∧
    (∀ p, p.Prime → p ∉ sha5Model.S0 →
      Conj.IMCLayer (sha5Model.layer p).ordC (sha5Model.layer p).ordL
        (sha5Model.layer p).vC (sha5Model.layer p).vL) ∧
    (∀ a ∈ primaryComponent slackModel.A 5, a = 0) ∧
    ¬ (∀ a ∈ primaryComponent sha5Model.A 5, a = 0) := by
  refine ⟨fun p => ?_, fun p _ _ => ?_, punit_primary_eq 5, fun h => ?_⟩
  · by_cases h5 : p = 5
    · subst h5
      exact ⟨rfl, rfl⟩
    · simp only [slackModel, sha5Model, h5, ↓reduceIte, and_self]
  · by_cases h5 : p = 5
    · subst h5
      exact ⟨rfl, rfl⟩
    · simp only [sha5Model, h5, ↓reduceIte]
      exact ⟨rfl, rfl⟩
  · have := card_primary_eq_one h
    change Nat.card (primaryComponent (ZMod 5) 5) = 1 at this
    rw [zmod5_card_primary] at this
    exact absurd this (by norm_num)

end BsdExp.ShaSkeleton
