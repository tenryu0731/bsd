# B-68: litmus test of the finalized retry condition of principle 16 ((M) multiplicity half, (P) position half)
# in the function field F_q(C) and in C(C).  Clause evaluation mirrors review/S-76/s76_check.py
# (attributes assigned here independently from the mechanism descriptions in review/B-68-*.md).
#
# Part A: clause table.  Part B: linear-algebra model of "L sees only the char. poly" (Brauer-Nesbitt).
# Part C: C(C) topological check: dim H^1(P^1, j_*V) = deg N - 4 = b2 - 2 - sum(m_v - 1) over Kodaira
#         configurations with sum e(F_v) = 12*chi (chi = 1, 2), and third-layer dim - rank = b2 - rho.
import itertools, random
from fractions import Fraction

# ---------------- Part A ----------------
# attributes:
#  world: Fq / CC
#  usesE: uses E(K) as input;  usesOrd: uses ord as input (possibly through an operator theorem)
#  source: 'inf' (complex L / infinity periods of E), 'L-coh' (L as char poly of an l-adic operator),
#          'geom' (cycles / NS / correspondences), 'betti' (topology / Euler char of the base),
#          'hodge' (Hodge Q-structure on cohomology of the base), 'none'
#  fromL: the rule reads L (the L-function of E/K)
#  mult_full: determines the full dimension of the rho_E part of the 3rd layer
#  lines/canon/limit: as in s76_check (P-half)
#  kind: 'mult' or 'pos'
rows = []
def R(world, name, usesE, usesOrd, source, fromL, mult_full, lines, canon, limit, kind):
    rows.append(dict(world=world, name=name, usesE=usesE, usesOrd=usesOrd, source=source, fromL=fromL,
                     mult_full=mult_full, lines=lines, canon=canon, limit=limit, kind=kind))
# F_q(C)
R("Fq","Grothendieck-Lefschetz + S_q (T^1 + Hodge index): dim ker(Fr-q) = ord", False, True, "L-coh", True, True, 0, False, True, "mult")
R("Fq","Grothendieck-Lefschetz alone: dim of generalized eigenspace = ord", False, True, "L-coh", True, False, 0, False, True, "mult")
R("Fq","arithmetic Euler characteristic over F_q (Hochschild-Serre): 0", False, False, "L-coh", False, False, 0, False, True, "mult")
R("Fq","Kato-Trihan leading term (|Sha| Reg / tors^2)", False, True, "L-coh", True, False, 0, False, True, "mult")
R("Fq","Taelman/Anderson/Drinfeld periods at the place infinity (H-17)", False, False, "inf", True, False, 0, False, True, "mult")
R("Fq","Yun-Zhang: L^(r) = self-intersection of Heegner-Drinfeld cycles", False, False, "L-coh", True, False, 0, False, True, "pos")
R("Fq","cycle class map NS -> H^2 + T^1 (rational, K3 via Kuga-Satake, DPC via Tate 1966)", False, False, "geom", False, True, 9, False, True, "pos")
R("Fq","explicit points: graphs of Fr^i o [zeta] in Hom(J_C,J_D)^mu_d (Ulmer, B-59)", False, False, "geom", False, True, 9, False, True, "pos")
R("Fq","Drinfeld-Heegner points / Kolyvagin system over F_q(C) (rank <= 1)", False, False, "L-coh", True, False, 1, False, False, "pos")
# C(C)
R("CC","Euler characteristic (Grothendieck-Ogg-Shafarevich): h^1 = deg N + 4g - 4 (virtual = actual)", False, False, "betti", False, True, 0, False, True, "mult")
R("CC","Lefschetz (1,1) + Shioda-Tate: E(K)(x)Q = H^1(C,j_*V_Q) cap H^{1,1}", False, False, "hodge", False, True, 9, False, True, "pos")
R("CC","Hodge numbers: rank <= h^{1,1} - 2 - sum(m_v-1), Sha >= (Q/Z)^{b2-rho}", False, False, "hodge", False, False, 0, False, True, "mult")
R("CC","Poincare duality on the base (B-35): E(K) perp T", False, False, "betti", False, False, 0, True, True, "pos")
R("CC","period map / IVHS (infinitesimal Noether-Lefschetz)", False, False, "hodge", False, False, 0, False, True, "pos")

def m_fail(r, allow_ord_via_operator=False, sources=("inf",)):
    f=[]
    if r["usesE"]: f.append("E")
    if r["usesOrd"] and not (allow_ord_via_operator and r["source"]=="L-coh"): f.append("ord")
    if not r["mult_full"]: f.append("not-full-dim")
    if r["source"] not in sources: f.append("source="+r["source"])
    return f
def p_fail(r, need_fromL=True):
    f=[]
    if r["usesE"] or r["usesOrd"]: f.append("E/ord")
    if need_fromL and not r["fromL"]: f.append("not-from-L")
    if r["lines"]<2: f.append("(a)")
    if r["canon"]: f.append("(b)")
    if not r["limit"]: f.append("(c)")
    return f

print("Part A: rows", len(rows))
for w in ("Fq","CC"):
    print("== world", w)
    for r in rows:
        if r["world"]!=w: continue
        if r["kind"]=="mult": print("  [M] %-95s fails: %s" % (r["name"], m_fail(r)))
        else:                 print("  [P] %-95s fails: %s" % (r["name"], p_fail(r)))
lit_M=[r["name"] for r in rows if r["kind"]=="mult" and not m_fail(r)]
lit_P=[r["name"] for r in rows if r["kind"]=="pos" and not p_fail(r)]
print("literal (M) satisfied:", lit_M)
print("literal (P) satisfied:", lit_P)
# variant 1: (M) allows ord when read through an operator whose char poly is L (function-field form)
v1=[r["name"] for r in rows if r["kind"]=="mult" and not m_fail(r, allow_ord_via_operator=True, sources=("inf","L-coh"))]
print("variant (M_O2) [ord via operator + semisimplicity allowed]:", v1)
# variant 2: (P) without 'from L' (any infinity-side / base Q-structure allowed)
v2=[r["name"] for r in rows if r["kind"]=="pos" and not p_fail(r, need_fromL=False)]
print("variant (P without 'from L'):", v2)
# variant 3: (M) source widened to 'infinity periods Q-structure' read as any Betti/Hodge Q-structure on the base
v3=[r["name"] for r in rows if r["kind"]=="mult" and not m_fail(r, sources=("inf","betti","hodge"))]
print("variant (M with base Betti/Hodge allowed):", v3)
print("one clause away (P, literal):", [(r["world"],r["name"][:40],p_fail(r)) for r in rows if r["kind"]=="pos" and len(p_fail(r))==1])

# ---------------- Part B ----------------
# Same characteristic polynomial (same L), different Jordan structure -> different dim ker(F - q).
import sympy as sp
q=sp.Integer(5)
def jordan_blocks(sizes, ev):
    n=sum(sizes); M=sp.zeros(n,n); i=0
    for s in sizes:
        for k in range(s):
            M[i+k,i+k]=ev
            if k<s-1: M[i+k,i+k+1]=1
        i+=s
    return M
random.seed(68)
bad=0; tested=0
for ordv in range(1,5):
    parts=[p for p in sp.utilities.iterables.partitions(ordv)]
    for p in parts:
        sizes=[k for k,m in p.items() for _ in range(m)]
        J=jordan_blocks(sizes,q)
        other=sp.diag(*[sp.Integer(random.choice([1,2,3,7,11])) for _ in range(3)])
        F=sp.diag(J,other)
        P=sp.randMatrix(F.shape[0],F.shape[0],-3,3,seed=random.randint(0,10**6))
        while P.det()==0: P=sp.randMatrix(F.shape[0],F.shape[0],-3,3,seed=random.randint(0,10**6))
        Fc=P*F*P.inv()
        x=sp.symbols('x')
        cp=sp.factor(Fc.charpoly(x).as_expr())
        ordq=sp.roots(sp.Poly(cp,x))[q]
        dker=Fc.shape[0]-(Fc-q*sp.eye(Fc.shape[0])).rank()
        tested+=1
        if not (ordq==ordv and dker==len(sizes)): bad+=1
print("Part B: char poly fixed (ord), dim ker = number of Jordan blocks; tested", tested, "mismatches", bad)

# ---------------- Part C ----------------
# Kodaira fibres: (name, e(F), m_v components, conductor exponent f_v) in char 0
fib=[("I%d"%n, n, n, 1) for n in range(1,10)] + [("II",2,1,2),("III",3,2,2),("IV",4,3,2),("I0*",6,5,2),
     ("I1*",7,6,2),("I2*",8,7,2),("IV*",8,7,2),("III*",9,8,2),("II*",10,9,2)]
cnt=0; bad=0; neg=0
for chi in (1,2):
    target=12*chi; b2=12*chi-2
    # enumerate multisets of fibres with sum e = target, at most 6 fibres, sampled
    for k in range(2,7):
        for combo in itertools.combinations_with_replacement(range(len(fib)),k):
            if sum(fib[i][1] for i in combo)!=target: continue
            cnt+=1
            degN=sum(fib[i][3] for i in combo)
            s=sum(fib[i][2]-1 for i in combo)
            h1_top=degN-4                    # Grothendieck-Ogg-Shafarevich, g = 0
            h1_nf=b2-2-s                     # NS-free part of H^2 (orthogonal complement of the trivial lattice)
            if h1_top!=h1_nf: bad+=1
            if h1_top<0: neg+=1
print("Part C: Kodaira configurations (chi=1,2, <=6 fibres) checked", cnt, "identity mismatches", bad,
      "| with h1<0 (deg N < 4: not realizable, trivial lattice rank > b2-2):", neg)
# third layer minus rank = b2 - rho (transcendental part = V_l Sha): e.g. K3 with rho=2+s+rank
for (chi,rho_max) in ((1,10),(2,20)):
    b2=12*chi-2
    print("  chi=%d: b2=%d, rho<=%d, dim(3rd layer)-rank = b2-rho >= %d (=2p_g)" % (chi,b2,rho_max,b2-rho_max))
