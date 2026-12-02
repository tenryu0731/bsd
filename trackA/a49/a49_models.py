"""A-49: models for the cyclotomic 'algebraic operator' candidates theta, Gauss-Manin, Frobenius.

Predictions (recorded in log/A.md A520 before running):
 M1  theta intertwines T_l with l*T_l: b_n = n a_n satisfies the weight-4 Hecke relation and
     differs from the f-eigensystem whenever a_l != 0  -> Hom_Hecke(f, theta f) = 0.      (expect 0 outliers)
 M2  d/ds theta^s f^[p] at s=0 spans with f^[p] a Katz Z_p^x Jordan block of length exactly 2
     for every E (forced, independent of rank).                                            (expect identity)
 M3  Shimura raising R_k / lowering L_k: L_{k+2} R_k on holomorphic weight-k f is the scalar -k;
     the Casimir on R^i g (g holomorphic of weight k-2i) has eigenvalue lambda(k,i), and
     lambda(k,i) = lambda(k,j), i != j, iff (k-2i)+(k-2j) = 2 (Coleman's theta^{w-1}).    (expect)
 M4  Legendre family: residue of Gauss-Manin at lambda=0 is nilpotent and nonzero.        (expect)
 M5  Frobenius on H^1_dR(E/Q_p) (PARI ellpadicfrobenius): char poly x^2 - a_p x + p, 2x2 for every E;
     the unit-root slope c has no rational reconstruction of small height.                 (expect)
"""
import sympy as sp
AINV = {"11a1":[0,-1,1,-10,-20],"37a1":[0,0,1,-1,0],"389a1":[0,1,1,-2,0],"5077a1":[0,0,1,-7,6]}

out = []
def rec(tag, ok, msg=""):
    out.append((tag, ok, msg)); print(("OK  " if ok else "BAD ") + tag + " " + msg)

# ---------- M1 ----------
try:
    import cypari2
    pari = cypari2.Pari(); pari.allocatemem(2*10**8)
    HAVE_PARI = True
except Exception as e:
    HAVE_PARI = False; print("no pari", e)

if HAVE_PARI:
    for lab in ["11a1", "37a1", "389a1", "5077a1"]:
        E = pari.ellinit(AINV[lab])
        N = 400
        a = [0] + [int(x) for x in pari.ellan(E, N)]
        b = [0] + [n * a[n] for n in range(1, N + 1)]
        cond = int(pari.ellglobalred(E)[0])
        bad = 0
        for l in sp.primerange(2, 20):
            if cond % l == 0: continue
            # weight-4 relation for twisted system: b_{l^2} = b_l^2 - l^3
            if b[l*l] != b[l]**2 - l**3: bad += 1
            # weight-2 relation fails for b (different eigensystem)
        # multiplicativity
        for m in range(2, 20):
            for n in range(2, 20):
                if m*n <= N and sp.gcd(m, n) == 1 and b[m*n] != b[m]*b[n]: bad += 1
        nonzero = [l for l in sp.primerange(2, 50) if cond % l and a[l] != 0]
        rec("M1 " + lab, bad == 0 and len(nonzero) > 0,
            f"twisted relations ok, a_l!=0 at l={nonzero[:3]} so eigensystems differ")

# ---------- M2 ----------
s, A, la = sp.symbols('s a loga', positive=True)
# Katz action <a> g_s = a^(2+2s) g_s ; on basis (g_0, g'_0): <a> g'_0 = d/ds(a^(2+2s) g_s)|0
#  = 2 log a * a^2 g_0 + a^2 g'_0
Mat = sp.Matrix([[A**2, 2*la*A**2], [0, A**2]])
nil = (Mat - A**2*sp.eye(2))
rec("M2", nil != sp.zeros(2) and nil**2 == sp.zeros(2),
    "Jordan block length 2, off-diagonal 2*log(a)*a^2 (independent of E and of r)")

# ---------- M3 ----------
x, y, k = sp.symbols('x y k', real=True)
F = sp.Function('F')
z = x + sp.I*y
f = F(z)  # holomorphic
def dz(g):  return (sp.diff(g, x) - sp.I*sp.diff(g, y))/2
def dzb(g): return (sp.diff(g, x) + sp.I*sp.diff(g, y))/2
def R(g, w): return 2*sp.I*dz(g) + w*g/y
def L(g):    return -2*sp.I*y**2*dzb(g)
expr = sp.simplify(L(R(f, k)) + k*f)
rec("M3a", expr == 0, "L_{k+2} R_k f = -k f on holomorphic f (scalar)")
# Casimir Delta_w := -L_{w+2} R_w - w? use Omega_w = -R_{w-2} L_w ; on R^i g, g holo weight w0=k-2i
# compute eigenvalue of L_{k+2}R_k on R^i g symbolically for i=0..3 with numeric w0 symbol
w0 = sp.symbols('w0')
lam = {}
for i in range(0, 4):
    g = F(z); w = w0
    for _ in range(i):
        g = R(g, w); w = w + 2
    val = sp.simplify(L(R(g, w)) / g)
    lam[i] = sp.factor(sp.simplify(val))
# express in terms of weight k = w0 + 2i
ok3 = True; msgs = []
for i in lam:
    e = sp.simplify(lam[i].subs(w0, k - 2*i))
    msgs.append(f"i={i}:{sp.factor(e)}")
    if e.free_symbols - {k}: ok3 = False
rec("M3b", ok3, "; ".join(msgs))
# collisions
coll = []
for i in lam:
    for j in lam:
        if i < j:
            eq = sp.simplify(lam[i].subs(w0, k-2*i) - lam[j].subs(w0, k-2*j))
            sol = sp.solve(sp.Eq(eq, 0), k)
            coll.append((i, j, sol))
okc = all(all(sp.simplify((sl - 2*i) + (sl - 2*j) - 2) == 0 for sl in sol) and len(sol) == 1 for i, j, sol in coll)
rec("M3c", okc, "collisions " + str(coll) + " all satisfy (k-2i)+(k-2j)=2")

# ---------- M4 ----------
lmb = sp.symbols('lambda')
# Picard-Fuchs: lmb(1-lmb) y'' + (1-2 lmb) y' - y/4 = 0 ; basis u=y, v=lmb*y'
# u' = v/lmb ; v' = y' + lmb y'' = y' + (y/4 - (1-2lmb) y')/(1-lmb)
yp = sp.symbols('yp'); u = sp.symbols('u')
vprime = yp + (u/4 - (1-2*lmb)*yp)/(1-lmb)
vprime = vprime.subs(yp, sp.Symbol('v')/lmb)
v = sp.Symbol('v')
Aconn = sp.Matrix([[0, 1/lmb], [sp.diff(vprime, u), sp.diff(vprime, v)]])
Res = (Aconn*lmb).applyfunc(lambda e: sp.limit(sp.simplify(e), lmb, 0))
rec("M4", Res != sp.zeros(2) and Res**2 == sp.zeros(2), f"residue at 0 = {Res.tolist()} (nilpotent, nonzero)")

# ---------- M5 ----------
if HAVE_PARI:
    for lab, p in [("37a1", 5), ("37a1", 7), ("389a1", 5), ("389a1", 7), ("5077a1", 5)]:
        E = pari.ellinit(AINV[lab])
        n = 30
        Fr = pari.ellpadicfrobenius(E, p, n)
        ap = int(pari.ellap(E, p))
        cp = pari.charpoly(Fr)
        target = pari('x^2') - ap*pari('x') + p
        okcp = pari.valuation(cp - target, p) >= n - 2 if cp != target else True
        # unit-root eigenvector (ordinary): kernel of Fr - alpha
        if ap % p == 0:
            rec(f"M5 {lab} p={p}", okcp, "supersingular, charpoly only"); continue
        alpha = pari.polrootspadic(target, p, n)
        alpha = [r for r in alpha if pari.valuation(r, p) == 0][0]
        K = pari.matker(Fr - alpha*pari.matid(2))
        c = K[0][0] / K[0][1] if K[0][1] != 0 else None  # vector (c,1) in basis (omega, eta)
        # rational reconstruction: bestappr of c mod p^(n-4)
        lift = pari.lift(pari.truncate(c + pari(f"O({p}^{n-4})")))
        ba = pari.bestappr(pari.Mod(lift, p**(n-4)))
        smallrat = False
        try:
            num, den = int(pari.numerator(ba)), int(pari.denominator(ba))
            smallrat = abs(num) < p**((n-4)//2 - 3) and den < p**((n-4)//2 - 3)
        except Exception:
            pass
        rec(f"M5 {lab} p={p}", okcp and not smallrat, f"charpoly ok, unit-root slope has no small rational reconstruction")

bad = [t for t in out if not t[1]]
print("FAILS", len(bad))
