# Generator: Lean rank file for y^2 = x^3 - n^2 x (rank 1 case, 8-element image).
import itertools, math, sys
sys.path.insert(0, __import__('os').path.dirname(__file__))
from scan import run, sqf, primes_of

def gen(n, A, D, N, gen_pt, w, sqchecks, name):
    E="E"+name.translate(str.maketrans("0123456789","₀₁₂₃₄₅₆₇₈₉")); ps=sorted(set([2]+primes_of(n)))
    res=run(n,set(A))
    cases=[]
    for d1,d2 in itertools.product(D,D):
        r=res[(d1,d2)]
        if r=='A': cases.append(f"  · exact memA{name} _ _ (by decide)"); continue
        if r=='sign':
            cases.append(f"  · exact (sign_contra_n (n := {n}) (by norm_num) hy (by first | (left; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]) | (right; constructor <;> nlinarith [hxn', sq_pos_of_ne_zero ht, sq_pos_of_ne_zero hs]))).elim"); continue
        nm,a,b,c,m,p=r
        d3=sqf(d1*d2,ps); k=math.isqrt((d1*d2)//d3); assert d3*k*k==d1*d2
        pre=f"no_conic_mod_rat {m} {p} (by norm_num) (by norm_num) ({a}) ({b}) {c} (by decide)"
        if nm=='12': cases.append(f"  · exact ({pre} t s (by push_cast; linear_combination hxn')).elim")
        elif nm=='31': cases.append(f"  · exact ({pre} ({k} * Q) t (by push_cast; linear_combination -hR)).elim")
        else: cases.append(f"  · exact ({pre} ({k} * Q) s (by push_cast; linear_combination -hR + hxn')).elim")
    Dset=", ".join(str(d) for d in D)
    rc=" | ".join(["rfl"]*len(D))
    L=", ".join(f"({a}, {b})" for a,b in A)
    gx,gy=gen_pt
    wl=", ".join(str(x) for x in w)
    nsq="\n".join(f"""  have h{q} : ∀ m : ℤ, m ^ 2 ≠ {q} := by
    intro m h
    have : m ≤ {math.isqrt(q)+1} := by nlinarith
    have : -{math.isqrt(q)+1} ≤ m := by nlinarith
    interval_cases m <;> omega""" for q in sqchecks)
    keydisj=" ∨ ".join(["a * b < 0"]+[f"a * b = {q}" for q in sqchecks])
    rcpat=" | ".join(["h"]*(len(sqchecks)+1))
    keycases="\n".join(f"    · exact not_sq_int {q} h{q} r (by rw [hr, h]; norm_num)" for q in sqchecks)
    src=f"""import BSDTrackA.RankDescent
import BSDTrackA.Statement
import BsdB.Rank36
import BsdB.CNDescent

/-!
# Track B: the Mordell–Weil rank of `y² = x³ - {n*n}x` is `1`

Complete 2-descent (Track A's `two_pow_rank_add_two`): the image of `P ↦ (x, x - {n})` in
`(ℚˣ/ℚˣ²)²` is exactly the 8 classes coming from the 2-torsion and the point `({gx}, {gy})`.
The other 56 candidate classes are excluded by the sign of `x(x-{n})(x+{n})` or by a conic
`aX² + bY² = cZ²` with no non-trivial solution modulo `8` or `16` (checked by `decide`).
This file is produced by the Track B descent generator.
-/

namespace BsdB

open WeierstrassCurve BSDTrackA

/-- `{E} : y² = x³ - {n*n}x` (the congruent-number curve for `n = {n}`). -/
def {E} : WeierstrassCurve ℚ := {{ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -{n*n}, a₆ := 0 }}

lemma {E}_isRoots : IsRoots {E} 0 {n} (-{n}) := by
  constructor <;> simp [{E}, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;>
    norm_num

lemma {E}_equation_iff (x y : ℚ) :
    {E}.toAffine.Equation x y ↔ y ^ 2 = x * (x - {n}) * (x + {n}) := by
  rw [Affine.equation_iff]; simp [{E}]; constructor <;> intro h <;> linear_combination h

/-- The square-free set `{{{Dset}}}`. -/
def D{name} : Finset ℤ := {{{Dset}}}

lemma mem_D{name} {{d : ℤ}} (h : d.natAbs ∣ 2 * {n}) : d ∈ D{name} := by
  have hmem : d.natAbs ∈ Nat.divisors (2 * {n}) := Nat.mem_divisors.2 ⟨h, by norm_num⟩
  have h' : Nat.divisors (2 * {n}) = {{{", ".join(str(x) for x in sorted(set(abs(d) for d in D)))}}} := by decide
  rw [h'] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  simp only [D{name}, Finset.mem_insert, Finset.mem_singleton]
  omega

def L{name} : List (ℤ × ℤ) := [{L}]

open Classical in
noncomputable def A{name} : Finset (Additive (SqClass ℚ) × Additive (SqClass ℚ)) :=
  (L{name}.map fun p ↦ (Additive.ofMul (sqClass (p.1 : ℚ)), Additive.ofMul (sqClass (p.2 : ℚ)))).toFinset

lemma memA{name} (d1 d2 : ℤ) (h : (d1, d2) ∈ L{name}) :
    (Additive.ofMul (sqClass (d1 : ℚ)), Additive.ofMul (sqClass (d2 : ℚ))) ∈ A{name} := by
  classical
  unfold A{name}
  rw [List.mem_toFinset]
  exact List.mem_map.mpr ⟨_, h, rfl⟩

lemma card_A{name} : A{name}.card ≤ 8 := by
  classical
  unfold A{name}
  exact (List.toFinset_card_le _).trans (by simp [L{name}])

lemma h12_{name} : (0 : ℚ) ≠ {n} := by norm_num
lemma h13_{name} : (0 : ℚ) ≠ -{n} := by norm_num
lemma h23_{name} : ({n} : ℚ) ≠ -{n} := by norm_num

noncomputable abbrev desc{name} :=
  descentHom {E} 0 {n} (-{n}) {E}_isRoots two_ne_zero h12_{name} h13_{name} h23_{name}

lemma desc{name}_apply (P : {E}.toAffine.Point) :
    desc{name} P = (Additive.ofMul (deltaPt {E} 0 {n} (-{n}) P), Additive.ofMul (deltaPt {E} {n} 0 (-{n}) P)) :=
  rfl

lemma desc{name}_some {{x y : ℚ}} (h : {E}.toAffine.Nonsingular x y) (hx0 : x ≠ 0) (hxn : x ≠ {n}) :
    desc{name} (.some x y h) = (Additive.ofMul (sqClass x), Additive.ofMul (sqClass (x - {n}))) := by
  rw [desc{name}_apply, deltaPt_some, deltaPt_some, delta_of_ne hx0, delta_of_ne hxn, sub_zero]

lemma sqClass_int_mul_sq_{name} {{d : ℤ}} {{t : ℚ}} (hd : d ∈ D{name}) (ht : t ≠ 0) :
    sqClass ((d : ℚ) * t ^ 2) = sqClass (d : ℚ) := by
  apply sqClass_mul_sq _ ht
  simp only [D{name}, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with {rc} <;> norm_num

theorem desc{name}_mem (P : {E}.toAffine.Point) : desc{name} P ∈ A{name} := by
  rcases P with _ | ⟨x, y, h⟩
  · have h1 : sqClass ((1 : ℤ) : ℚ) = 1 := by simpa using sqClass_sq (1 : ℚ)
    have := memA{name} 1 1 (by decide)
    rw [h1] at this
    exact this
  have hy := ({E}_equation_iff x y).mp h.1
  have hy' : y ^ 2 = x * (x - (({n} : ℕ) : ℚ)) * (x + (({n} : ℕ) : ℚ)) := by exact_mod_cast hy
  by_cases hx0 : x = 0
  · subst hx0
    have := memA{name} (-1) (-{n})
      (by decide)
    have e1 : sqClass ((0 - {n}) * (0 - -{n}) : ℚ) = sqClass ((-1 : ℤ) : ℚ) := by
      rw [show ((0 - {n}) * (0 - -{n}) : ℚ) = (-1 : ℚ) * {n} ^ 2 by norm_num]
      push_cast; exact sqClass_mul_sq (by norm_num) (by norm_num)
    rw [desc{name}_apply, deltaPt_some, deltaPt_some, delta_self,
      delta_of_ne (show (0 : ℚ) ≠ {n} by norm_num), e1]
    convert this using 4; push_cast; ring
  by_cases hxn : x = {n}
  · subst hxn
    have := memA{name} {n} 2 (by decide)
    have e2 : sqClass (({n} - 0) * ({n} - -{n}) : ℚ) = sqClass ((2 : ℤ) : ℚ) := by
      rw [show (({n} - 0) * ({n} - -{n}) : ℚ) = (2 : ℚ) * {n} ^ 2 by norm_num]
      push_cast; exact sqClass_mul_sq (by norm_num) (by norm_num)
    rw [desc{name}_apply, deltaPt_some, deltaPt_some, delta_self,
      delta_of_ne (show ({n} : ℚ) ≠ 0 by norm_num), e2]
    convert this using 4; push_cast; ring
  rw [desc{name}_some h hx0 hxn]
  obtain ⟨d2, hD2, s, hs, hxn'⟩ := sqfree_part_N (2 * {n}) (by norm_num) (sub_ne_zero.mpr hxn)
    (by have := even_val_xn_n {n} hy' (by exact_mod_cast hxn) (by norm_num); exact_mod_cast this)
  obtain ⟨d1, hD1, t, ht, hx⟩ := sqfree_part_N (2 * {n}) (by norm_num) hx0
    (even_val_x_n {n} hy' hx0 (by norm_num))
  replace hD1 := mem_D{name} hD1
  replace hD2 := mem_D{name} hD2
  rw [hxn', hx, sqClass_int_mul_sq_{name} hD1 ht, sqClass_int_mul_sq_{name} hD2 hs]
  subst hx
  have hd1 : (d1 : ℚ) ≠ 0 := by
    simp only [D{name}, Finset.mem_insert, Finset.mem_singleton] at hD1
    rcases hD1 with {rc} <;> norm_num
  have hd2 : (d2 : ℚ) ≠ 0 := by
    simp only [D{name}, Finset.mem_insert, Finset.mem_singleton] at hD2
    rcases hD2 with {rc} <;> norm_num
  obtain ⟨Q, hR⟩ : ∃ Q : ℚ, (d1 : ℚ) * t ^ 2 + {n} = d1 * d2 * Q ^ 2 := by
    refine ⟨y / (d1 * d2 * t * s), ?_⟩
    have hden : ((d1 : ℚ) * d2 * t * s) ^ 2 ≠ 0 := pow_ne_zero 2 (by simp [hd1, hd2, ht, hs])
    rw [div_pow, mul_div_assoc', eq_div_iff hden, hy]
    linear_combination (-(d1 : ℚ) ^ 2 * d2 * t ^ 2 * (d1 * t ^ 2 + {n})) * hxn'
  clear hy'
  simp only [D{name}, Finset.mem_insert, Finset.mem_singleton] at hD1 hD2
  rcases hD1 with {rc} <;>
    rcases hD2 with {rc} <;>
    push_cast at hxn' hy hR
{chr(10).join(cases)}

/-! ### Lower bound: five distinct classes -/

lemma {E}_Δ : {E}.Δ = {64*n**6} := by
  norm_num [{E}, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]

instance : {E}.IsElliptic := ⟨by rw [{E}_Δ]; exact Ne.isUnit (by norm_num)⟩

lemma {E}_ns {{x y : ℚ}} (h : y ^ 2 = x * (x - {n}) * (x + {n})) : {E}.toAffine.Nonsingular x y :=
  Affine.equation_iff_nonsingular.mp (({E}_equation_iff x y).mpr h)

/-- `O, (0,0), ({n},0), (-{n},0), ({gx},{gy})`. -/
noncomputable def pts{name} : Fin 5 → {E}.toAffine.Point :=
  ![0, .some 0 0 ({E}_ns (by norm_num)), .some {n} 0 ({E}_ns (by norm_num)),
    .some (-{n}) 0 ({E}_ns (by norm_num)), .some ({gx}) {gy} ({E}_ns (by norm_num))]

def w{name} : Fin 5 → ℚ := ![{wl}]

lemma desc{name}_pts_snd (i : Fin 5) :
    (desc{name} (pts{name} i)).2 = Additive.ofMul (sqClass (w{name} i)) := by
  fin_cases i
  · show Additive.ofMul (1 : SqClass ℚ) = _
    simp [w{name}, show sqClass (1 : ℚ) = 1 by simpa using sqClass_sq (1 : ℚ)]
  · show Additive.ofMul (delta {n} 0 (-{n}) 0) = _
    rw [delta_of_ne (by norm_num)]; norm_num [w{name}]
  · show Additive.ofMul (delta {n} 0 (-{n}) {n}) = _
    rw [delta_self]; norm_num [w{name}]
  · show Additive.ofMul (delta {n} 0 (-{n}) (-{n})) = _
    rw [delta_of_ne (by norm_num)]; norm_num [w{name}]
  · show Additive.ofMul (delta {n} 0 (-{n}) ({gx})) = _
    rw [delta_of_ne (by norm_num)]; norm_num [w{name}]

lemma w{name}_injective : Function.Injective fun i ↦ sqClass (w{name} i) := by
{nsq}
  have key : ∀ a b : ℚ, a ≠ 0 → b ≠ 0 → ({keydisj}) →
      sqClass a ≠ sqClass b := by
    intro a b ha hb hab
    apply sqClass_ne ha hb
    intro r hr
    rcases hab with {rcpat}
    · nlinarith [sq_nonneg r]
{keycases}
  intro i j hij
  simp only at hij
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso; revert hij; simp only [w{name}, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val]; apply key <;> norm_num)

/-- **The Mordell–Weil rank of `y² = x³ - {n*n}x` is `1`.** -/
theorem {E}_rank : Module.finrank ℤ {E}.toAffine.Point = 1 := by
  have hup := rank_le_of_range_subset {E}_isRoots h12_{name} h13_{name} h23_{name} A{name} desc{name}_mem
  have heq := two_pow_rank_add_two {E}_isRoots h12_{name} h13_{name} h23_{name}
  have hfin : Finite (Set.range desc{name}) :=
    (A{name}.finite_toSet.subset (by rintro _ ⟨P, rfl⟩; exact desc{name}_mem P)).to_subtype
  let f : Fin 5 → Set.range desc{name} := fun i ↦ ⟨desc{name} (pts{name} i), ⟨_, rfl⟩⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply w{name}_injective
    have := congrArg (fun z : Set.range desc{name} ↦ Additive.toMul (z.1.2)) hij
    simpa [f, desc{name}_pts_snd] using this
  have hlow : 5 ≤ Nat.card (Set.range desc{name}) := by
    simpa using Nat.card_le_card_of_injective f hf
  have h8 := card_A{name}
  set r := Module.finrank ℤ {E}.toAffine.Point
  have hlow' : 5 ≤ 2 ^ (r + 2) := by rw [heq]; exact hlow
  have hup' : 2 ^ (r + 2) ≤ 8 := hup.trans h8
  rcases r with _ | _ | r
  · norm_num at hlow'
  · rfl
  · have := Nat.pow_le_pow_right (show 1 ≤ 2 by norm_num) (show 4 ≤ r + 1 + 1 + 2 by omega)
    norm_num at this
    omega

/-- In Track A's notation: `mwRank {E} = 1`. -/
theorem mwRank_{E} : mwRank {E} = 1 := {E}_rank

end BsdB
"""
    return src

if __name__=='__main__':
    src=gen(5,[(1,1),(-1,-5),(5,2),(-5,-10),(-1,-1),(1,5),(-5,-2),(5,10)],
            [1,-1,2,-2,5,-5,10,-10],10,(-4,6),[1,-5,50,-10,-9],[50,45,90],'25')
    open(sys.argv[1] if len(sys.argv)>1 else 'Rank25.lean','w').write(src)
