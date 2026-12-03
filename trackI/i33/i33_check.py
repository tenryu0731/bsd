"""I-33: p-adic / tree version of Lemma R (X-37) -- falsification tests.

Predictions (written before running, also in log/I.md I290):
 T1  Tree product formula in SL2(Q_l): g, g' in SL2(Z) with char poly x^2 - t x + 1
     irreducible mod l fix exactly one vertex v0; h = x g' x^-1, x = diag(l^d, 1),
     fixes exactly x.v0 at distance d.  Prediction: v_l(tr(g h)) = -d EXACTLY
     (translation length 2d, Serre Trees I.6.5 Prop. 26), 0 failures (98%).
     Control: if g' is upper-triangular mod l (larger fixed set) only v >= -d.
 T1b R' fails l-adically: the group <[[1,1],[0,1]],[[1,0],[1,1]]> = SL2(Z):
     every word has integer trace (elliptic at every l), reduction mod l is
     irreducible (SL2(F_l)), while at infinity hyperbolic words (|tr|>2) occur.
 T2  For E of rank 0,1,2,3 (non-CM) and CM controls, good q < QMAX:
     infinity: a_q^2 < 4q always (Hasse); l != q: elliptic always (integrality);
     at q: crystalline phi hyperbolic <=> q does not divide a_q.
     Fraction hyperbolic ~ 1 (non-CM), ~ 1/2 (CM), independent of rank (95%).
 T3  Curves with surjective mod-3 image, ranks 0..3: freq(3 | N_q) equals
     Chebotarev value for GL2(F_3) (elements with eigenvalue 1) within 3 sigma (95%).
 T4  Kummer direction (37a1, P=(0,0), l=3): conditioned on 3 | N_q, the event
     "P mod q in 3 E(F_q)" has frequency E[3^{rk(g-1)}/9 | g has eigenvalue 1]
     (Haar on F_3^2 x| GL2(F_3)), within 3 sigma (85%), i.e. the L-data mod 3
     does not determine the Kummer coordinate.
"""
import itertools, random, math, sys
from fractions import Fraction
import cypari2
pari = cypari2.Pari()
pari.allocatemem(2*10**9)
random.seed(20261203)

def vl(x, l):
    x = Fraction(x)
    if x == 0: return 10**9
    v = 0; n, d = x.numerator, x.denominator
    while n % l == 0: n//=l; v+=1
    while d % l == 0: d//=l; v-=1
    return v

def mul(A, B):
    return [[A[0][0]*B[0][0]+A[0][1]*B[1][0], A[0][0]*B[0][1]+A[0][1]*B[1][1]],
            [A[1][0]*B[0][0]+A[1][1]*B[1][0], A[1][0]*B[0][1]+A[1][1]*B[1][1]]]

def rand_sl2z(l, irreducible=True, bound=50):
    while True:
        a, b, c = (random.randint(-bound, bound) for _ in range(3))
        if a == 0: continue
        # d = (1 + b c)/a must be integer
        if (1 + b*c) % a: continue
        d = (1 + b*c)//a
        t = (a + d) % l
        irr = all((x*x - t*x + 1) % l for x in range(l))
        if l == 2: irr = (t % 2 == 1)
        if irreducible == irr:
            if irreducible or (c % l == 0 and not irr):
                return [[Fraction(a), Fraction(b)], [Fraction(c), Fraction(d)]]

out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); out.append(s)

# ---- T1
say("== T1 tree product formula ==")
for l in (2, 3, 5, 7):
    fails = 0; n = 0; ctrl_strict = 0; ctrl_viol = 0
    for d in range(1, 7):
        for _ in range(60):
            g = rand_sl2z(l); gp = rand_sl2z(l)
            x = [[Fraction(l)**d, 0], [0, Fraction(1)]]
            xi = [[Fraction(1, l**d), 0], [0, Fraction(1)]]
            h = mul(mul(x, gp), xi)
            gh = mul(g, h)
            v = vl(gh[0][0] + gh[1][1], l)
            n += 1
            if v != -d: fails += 1
            # control: g' upper triangular mod l (bigger fixed set, contains v0 nbhd)
            gc = rand_sl2z(l, irreducible=False)
            hc = mul(mul(x, gc), xi)
            vc = vl(mul(g, hc)[0][0] + mul(g, hc)[1][1], l)
            if vc < -d: ctrl_viol += 1
            if vc > -d: ctrl_strict += 1
    say(f"l={l}: regular-elliptic pairs {n}, v(tr gh) != -d : {fails}; control v<-d: {ctrl_viol}, v>-d (shorter): {ctrl_strict}")

# ---- T1b
say("== T1b SL2(Z) words: elliptic at every l, hyperbolic at infinity ==")
A = [[1, 1], [0, 1]]; B = [[1, 0], [1, 1]]
Ai = [[1, -1], [0, 1]]; Bi = [[1, 0], [-1, 1]]
gens = [A, B, Ai, Bi]
words = 0; hyp_inf = 0
for L in range(1, 9):
    for w in itertools.product(range(4), repeat=L):
        M = [[1, 0], [0, 1]]
        for i in w: M = mul(M, gens[i])
        words += 1
        if abs(M[0][0] + M[1][1]) > 2: hyp_inf += 1
say(f"words {words}: integer trace (elliptic at all l) {words}/{words}; |tr|>2 at infinity {hyp_inf}")
for l in (2, 3, 5):
    # closure of reductions mod l
    seen = {((1, 0), (0, 1))}; frontier = list(seen)
    while frontier:
        new = []
        for M in frontier:
            for G in (A, B):
                P = mul([list(r) for r in M], G)
                key = tuple(tuple(e % l for e in r) for r in P)
                if key not in seen: seen.add(key); new.append(key)
        frontier = new
    say(f"  mod {l}: generated group size {len(seen)} (|SL2(F_l)| = {l*(l*l-1)})")

# ---- T2
QMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 100000
curves = {"11a1 r0": [0,-1,1,-10,-20], "37a1 r1": [0,0,1,-1,0], "389a1 r2": [0,1,1,-2,0],
          "5077a1 r3": [0,0,1,-7,6], "32a2 CM r0": [0,0,0,-1,0], "CM n=34 r2": [0,0,0,-1156,0]}
say(f"== T2 type table, good q < {QMAX} ==")
aps = {}
for name, ai in curves.items():
    E = pari.ellinit(ai); N = int(pari.ellglobalred(E)[0])
    rk = pari.ellrank(E)
    tot = 0; inf_v = 0; ell_v = 0; hyp = 0; lst = []
    for q in pari.primes([2, QMAX]):
        q = int(q)
        if N % q == 0: continue
        a = int(pari.ellap(E, q)); tot += 1
        lst.append((q, a))
        if a*a >= 4*q: inf_v += 1
        for l in (2, 3, 5, 7):
            if l != q and 2*vl(a, l) < 0: ell_v += 1
        if a % q != 0: hyp += 1
    aps[name] = (E, N, lst)
    say(f"{name}: N={N} rank(ellrank lower,upper)={[int(rk[0]), int(rk[1])] if rk is not None else '?'} good q {tot}; "
        f"inf non-elliptic {inf_v}; l!=q non-elliptic {ell_v}; phi hyperbolic (ordinary) {hyp} = {hyp/tot:.4f}")

# ---- T3
say("== T3 freq(3 | N_q) vs Chebotarev for GL2(F_3) ==")
GL = [((a, b), (c, d)) for a in range(3) for b in range(3) for c in range(3) for d in range(3) if (a*d-b*c) % 3]
ev1 = [g for g in GL if ((1-g[0][0])*(1-g[1][1]) - g[0][1]*g[1][0]) % 3 == 0]
p0 = Fraction(len(ev1), len(GL))
say(f"|GL2(F3)|={len(GL)}, with eigenvalue 1: {len(ev1)} -> {p0} = {float(p0):.4f}")
for name in ("11a1 r0", "37a1 r1", "389a1 r2", "5077a1 r3"):
    E, N, lst = aps[name]
    lst3 = [(q, a) for q, a in lst if q != 3]
    k = sum(1 for q, a in lst3 if (q + 1 - a) % 3 == 0); n = len(lst3)
    sd = math.sqrt(n*float(p0)*(1-float(p0)))
    say(f"{name}: {k}/{n} = {k/n:.4f}, z = {(k - n*float(p0))/sd:+.2f}")

# ---- T4
say("== T4 Kummer coordinate (37a1, P=(0,0), l=3) ==")
# Haar prediction
def rk_gm1(g):
    m = ((g[0][0]-1) % 3, g[0][1] % 3, g[1][0] % 3, (g[1][1]-1) % 3)
    if all(x == 0 for x in m): return 0
    return 1 if (m[0]*m[3]-m[1]*m[2]) % 3 == 0 else 2
pred = sum(Fraction(3**rk_gm1(g), 9) for g in ev1)/len(ev1)
say(f"predicted P(P mod q in 3E(F_q) | 3|N_q) = {pred} = {float(pred):.4f}")
E, N, lst = aps["37a1 r1"]
hit = 0; n = 0; by_a = {}
for q, a in lst:
    if q > 30000 or q == 3: continue
    Nq = q + 1 - a
    if Nq % 3: continue
    Eq = pari.ellinit([0, 0, 1, -1, 0], q)
    cyc_gens = pari.ellgroup(Eq, 0, 1)
    v3 = 0; t = Nq
    while t % 3 == 0: t //= 3; v3 += 1
    M = Nq // 3**v3
    P = pari.ellmul(Eq, [0, 0], M)
    gens_ = [pari.ellmul(Eq, gg, M) for gg in cyc_gens[2]]
    # enumerate 3-Sylow S and 3S
    S = [[0]]
    for gg in gens_:
        S2 = []; cur = [0]
        o = int(pari.ellorder(Eq, gg))
        mults = [[0]] + [pari.ellmul(Eq, gg, j) for j in range(1, o)]
        for s in S:
            for m_ in mults:
                S2.append(pari.elladd(Eq, s, m_))
        S = S2
    threeS = {str(pari.ellmul(Eq, s, 3)) for s in S}
    ok = str(P) in threeS
    n += 1; hit += ok
    key = a % 3
    by_a.setdefault(key, [0, 0]); by_a[key][0] += ok; by_a[key][1] += 1
sd = math.sqrt(n*float(pred)*(1-float(pred)))
say(f"q<30000 with 3|N_q: {n}; P in 3E(F_q): {hit} = {hit/n:.4f}, z = {(hit-n*float(pred))/sd:+.2f}")
say(f"  split by a_q mod 3 (L-data mod 3): {by_a}")
open(__file__.replace('.py', '.out'), 'w').write("\n".join(out) + "\n")
