# D-01: Q_K finite-level class via reduction at an admissible prime ell and the definite quaternion algebra B_{ell,inf}.
# No q-expansions.  loc_ell(D_n) = u * sum_sigma w(sigma) g(red(sigma x0))   (u unknown unit, g = mod p eigenfunction).
# Usage: python3 qkquat.py '<ainvs>' d p n ell [extra Hecke bound]
import cypari2, sys, math, itertools
from fractions import Fraction as Fr
pari = cypari2.Pari(); pari.allocatemem(2*10**9)

# ---------------- quaternion algebra (a,b) with maximal order (class number one: ell in 2,3,5,7,13) ----------------
def algebra(ell):
    if ell == 2:
        a, b = -1, -1; basis = [(1,0,0,0),(0,1,0,0),(0,0,1,0),(Fr(1,2),Fr(1,2),Fr(1,2),Fr(1,2))]
    elif ell % 4 == 3:
        a, b = -1, -ell; basis = [(1,0,0,0),(0,1,0,0),(Fr(1,2),0,Fr(1,2),0),(0,Fr(1,2),0,Fr(1,2))]
    elif ell % 8 == 5:
        a, b = -2, -ell; basis = [(0,0,1,0),(0,0,0,1),(Fr(1,2),0,Fr(1,2),Fr(1,2)),(0,Fr(1,4),Fr(1,2),Fr(1,4))]
    else:
        raise ValueError("ell not supported")
    return a, b, [tuple(Fr(x) for x in v) for v in basis]

class Quat:
    def __init__(self, ell):
        self.ell = ell
        self.a, self.b, self.B = algebra(ell)
        self.Bm = pari.matrix(4, 4, [str(self.B[j][i]) for i in range(4) for j in range(4)])  # columns = basis vectors
        self.Bi = self.Bm**-1
        self.Bif = [[Fr(str(self.Bi[i, j])) for j in range(4)] for i in range(4)]
        self.G = pari.matrix(4, 4, [str(self.trd(self.mul(self.B[i], self.conj(self.B[j])))) for i in range(4) for j in range(4)])
        assert pari.matdet(self.G) == self.ell**2, ("not maximal", pari.matdet(self.G))
        for x in self.B:
            for y in self.B: assert all(c.denominator == 1 for c in self.coords(self.mul(x, y)))
        self.units = [self.elt(v) for v in self.vecs_of_norm(1)]
    def mul(self, x, y):
        a, b = self.a, self.b
        x0, x1, x2, x3 = x; y0, y1, y2, y3 = y
        return (x0*y0 + a*x1*y1 + b*x2*y2 - a*b*x3*y3,
                x0*y1 + x1*y0 - b*x2*y3 + b*x3*y2,
                x0*y2 + x2*y0 + a*x1*y3 - a*x3*y1,
                x0*y3 + x3*y0 + x1*y2 - x2*y1)
    def conj(self, x): return (x[0], -x[1], -x[2], -x[3])
    def trd(self, x): return 2*x[0]
    def nrd(self, x): return x[0]**2 - self.a*x[1]**2 - self.b*x[2]**2 + self.a*self.b*x[3]**2
    def add(self, x, y): return tuple(s + t for s, t in zip(x, y))
    def scal(self, c, x): return tuple(c*s for s in x)
    def inv(self, x): n = self.nrd(x); return tuple(Fr(c)/n for c in self.conj(x))
    def coords(self, x):  # coordinates in O-basis
        return [sum(self.Bif[i][j]*x[j] for j in range(4)) for i in range(4)]
    def elt(self, c):
        return tuple(sum(Fr(c[j])*self.B[j][i] for j in range(4)) for i in range(4))
    def inO(self, x): return all(c.denominator == 1 for c in self.coords(x))
    def vecs_of_norm(self, r):
        res = pari.qfminim(self.G, 2*r)  # all vectors with 2nrd <= 2r (half of them, up to sign)
        out = []
        M = res[2]
        for k in range(int(pari.matsize(M)[1])):
            v = [int(M[i, k]) for i in range(4)]
            if self.nrd(self.elt(v)) == r: out += [v, [-t for t in v]]
        return out
    def lattice_min(self, gens, target):
        # gens: elements generating a lattice; return an element of nrd == target in it
        cols = [self.coords(g) for g in gens]
        den = 1
        for c in cols:
            for t in c: den = den*t.denominator//math.gcd(den, t.denominator)
        Mt = pari.matrix(4, len(cols), [int(cols[j][i]*den) for i in range(4) for j in range(len(cols))])
        H = pari.mathnf(Mt); k = int(pari.matsize(H)[1]); assert k == 4
        Gl = H.mattranspose()*self.G*H
        res = pari.qfminim(Gl, 2*target*den*den)
        Mv = res[2]
        for kk in range(int(pari.matsize(Mv)[1])):
            w = [int(Mv[i, kk]) for i in range(4)]
            cc = [sum(int(H[i, j])*w[j] for j in range(4)) for i in range(4)]
            x = self.elt([Fr(ci, den) for ci in cc])
            if self.nrd(x) == target: return x
        raise ValueError("no element of norm %s" % target)

# ---------------- splitting O/q = M_2(F_q) ----------------
def splitting(Q, q):
    # find zero divisor z (nrd = 0 mod q, z != 0 mod q); minimal left ideal L = (O/q) z, action on L
    for c in itertools.product(range(q), repeat=4):
        if not any(c): continue
        z = Q.elt(c)
        if Q.nrd(z) % q == 0: break
    vecs = []
    for e in Q.B:
        vecs.append([int(t) % q for t in Q.coords(Q.mul(e, z))])
    M = pari.matrix(4, 4, [vecs[j][i] for i in range(4) for j in range(4)]) * pari.Mod(1, q)
    assert pari.matrank(M) == 2
    img = pari.matimage(M)  # 4x2 basis of L
    U = img
    def rho0(x):
        cols = []
        for k in range(2):
            u = Q.elt([int(pari.lift(U[i, k])) for i in range(4)])
            xu = [pari.Mod(t.numerator, q)/t.denominator for t in Q.coords(Q.mul(x, u))]
            v = pari.matrix(4, 1, xu)
            s = pari.matinverseimage(U, v)
            cols.append([int(pari.lift(s[0, 0])), int(pari.lift(s[1, 0]))])
        return ((cols[0][0], cols[1][0]), (cols[0][1], cols[1][1]))  # rows
    RB = [rho0(e) for e in Q.B]
    def rho(x):
        cs = Q.coords(x)
        cs = [int(t.numerator)*pow(t.denominator, -1, q) for t in cs]
        return tuple(tuple(sum(cs[m]*RB[m][i][j] for m in range(4)) % q for j in range(2)) for i in range(2))
    return rho

def normline(v, q):
    a, b = v[0] % q, v[1] % q
    if a: ia = pow(a, -1, q); return (1, b*ia % q)
    assert b; return (0, 1)
def act(m, v, q): return ((m[0][0]*v[0] + m[0][1]*v[1]) % q, (m[1][0]*v[0] + m[1][1]*v[1]) % q)
def kerline(m, q):
    # kernel of rank-1 2x2 matrix mod q
    a, b = m[0]; c, d = m[1]
    if a % q or b % q: return normline((-b, a), q)
    assert c % q or d % q; return normline((-d, c), q)
def imline(m, q):
    for col in [(m[0][0], m[1][0]), (m[0][1], m[1][1])]:
        if col[0] % q or col[1] % q: return normline(col, q)
    raise ValueError

def P1(q): return [(1, t) for t in range(q)] + [(0, 1)]

# ---------------- main ----------------
if __name__ == "__main__":
    CURVE = sys.argv[1]; d = int(sys.argv[2]); p = int(sys.argv[3]); n = int(sys.argv[4]); ell = int(sys.argv[5])
    E = pari('ellinit(%s)' % CURVE); N = int(pari.ellglobalred(E)[0]); M = N//p
    aq = lambda q: int(pari.ellap(E, q))
    print("N", N, "a_ell", aq(ell), "ell+1-a_ell mod p", (ell + 1 - aq(ell)) % p, "(d/ell)", int(pari.kronecker(d, ell)))
    assert N % ell and pari.kronecker(d, ell) == -1
    Q = Quat(ell)
    print("units", len(Q.units))
    primes = [int(t) for t in pari.factor(N)[0]]
    rho = {q: splitting(Q, q) for q in primes}
    # check rho is a ring hom on basis
    for q in primes:
        for x in Q.B:
            for y in Q.B:
                mx, my, mxy = rho[q](x), rho[q](y), rho[q](Q.mul(x, y))
                prod = tuple(tuple(sum(mx[i][k]*my[k][j] for k in range(2)) % q for j in range(2)) for i in range(2))
                assert prod == tuple(tuple(t % q for t in r) for r in mxy)
    # cache rho of elements by coords
    def rhoall(x): return {q: rho[q](x) for q in primes}
    # SS points: tuples of lines indexed by primes
    pts = list(itertools.product(*[P1(q) for q in primes]))
    urho = [rhoall(u) for u in Q.units]
    def actpt(R, P): return tuple(normline(act(R[q], P[i], q), q) for i, q in enumerate(primes))
    idx = {}; orbits = []
    for P in pts:
        if P in idx: continue
        orb = set(actpt(R, P) for R in urho)
        for X in orb: idx[X] = len(orbits)
        orbits.append(P)
    S = len(orbits); print("SS points", S)
    # Hecke operators
    def heckeclasses(r):
        rr = splitting(Q, r)
        vs = Q.vecs_of_norm(r); seen = set(); reps = []
        for v in vs:
            x = Q.elt(v)
            key = kerline(rr(x), r)
            if key in seen: continue
            seen.add(key); reps.append(x)
        return reps
    HB = int(sys.argv[6]) if len(sys.argv) > 6 else 40
    rows = []
    for r in pari.primes(HB):
        r = int(r)
        if N*ell*p % r == 0: continue
        reps = heckeclasses(r); assert len(reps) == r + 1, (r, len(reps))
        Rr = [rhoall(x) for x in reps]
        T = [[0]*S for _ in range(S)]
        for s, P in enumerate(orbits):
            for R in Rr: T[s][idx[actpt(R, P)]] += 1
        ar = aq(r)
        for s in range(S):
            row = [T[s][t] for t in range(S)]; row[s] -= ar
            rows.append(row)
    A = pari.matrix(len(rows), S, [x for row in rows for x in row]) * pari.Mod(1, p)
    K = pari.matker(A)
    dimk = int(pari.matsize(K)[1]); print("eigenspace dim mod p", dimk)
    assert dimk >= 1
    g = [int(pari.lift(K[i, 0])) for i in range(S)]
    # ---------------- Gross points ----------------
    # theta = (d+sqrt d)/2 ; iota0(sqrt d) = s0 with s0^2 = d, (d+s0)/2 in O
    s0 = None
    for v in Q.vecs_of_norm(-d):
        x = Q.elt(v)
        if x[0] == 0 and Q.inO(Q.scal(Fr(1, 2), Q.add((d, 0, 0, 0), x))): s0 = x; break
    assert s0 is not None
    def iota0(u, v):  # u + v*sqrt(d), u,v rational
        return Q.add((Fr(u), 0, 0, 0), Q.scal(Fr(v), s0))
    c = p**n
    # base beta0: primitive element of norm p^n with iota_beta0(c theta) in O
    x0 = None
    for v in Q.vecs_of_norm(c):
        beta = Q.elt(v)
        if all(t % p == 0 for t in Q.coords(beta)): continue
        y = Q.mul(Q.mul(beta, iota0(Fr(c*d, 2), Fr(c, 2))), Q.inv(beta))
        assert Q.inO(y)
        if any(Q.inO(Q.scal(Fr(1, p), Q.add(y, (-m, 0, 0, 0)))) for m in range(p)): continue
        x0 = y; break
    assert x0 is not None
    # embedding represented by y = iota(c*theta) in O.  iota(u + v*sqrt d) = u + v*(2y/c - d)
    def iota(y, u, v): return Q.add((Fr(u) - Fr(v)*d, 0, 0, 0), Q.scal(Fr(2*v, c), y))
    def canon(y): return min(tuple(Q.coords(Q.mul(Q.mul(u, y), Q.inv(u)))) for u in Q.units)
    def conjby(gm, y): return Q.mul(Q.mul(gm, y), Q.inv(gm))
    # weights
    PR = n + 8
    def wlog(u, v):  # weight of alpha = u + v sqrt d (p-unit): coefficient of sqrt d in log((alpha/alphabar)^(p+1)) / p  mod p^(n-1)
        Nm = Fr(u)**2 - d*Fr(v)**2
        A = ((Fr(u)**2 + d*Fr(v)**2)/Nm, 2*Fr(u)*Fr(v)/Nm)
        P_ = lambda t: pari(str(t.numerator))/pari(str(t.denominator)) + pari('O(%d^%d)' % (p, PR))
        a_ = (P_(A[0]), P_(A[1]))
        mul = lambda x, y: (x[0]*y[0] + d*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
        r = (pari(1) + pari('O(%d^%d)' % (p, PR)), pari(0) + pari('O(%d^%d)' % (p, PR)))
        for _ in range(p + 1): r = mul(r, a_)
        xx = (r[0] - 1, r[1])
        L = (pari(0), pari(0)); pw = (pari(1), pari(0))
        for k in range(1, 4*(n + 3)):
            pw = mul(pw, xx); sg = 1 if k % 2 else -1
            L = (L[0] + sg*pw[0]/k, L[1] + sg*pw[1]/k)
        return int(pari.truncate(L[1]/p)) % (p**(n - 1)) if n > 1 else 0
    G1 = p**(n - 1)
    # local action at p by t (u + v sqrt d): J = O iota(t) + p^(2n) O, gamma of nrd 1
    def act_local(y, u, v):
        it = iota(y, u, v)
        gens = [Q.mul(b, Q.scal(c, it)) for b in Q.B] + [Q.scal(c*p**(2*n), b) for b in Q.B]
        gm = Q.scal(Fr(1, c), Q.lattice_min(gens, c*c))
        return conjby(gm, y)
    def Nm_(u, v): return Fr(u)**2 - d*Fr(v)**2
    # ideal action by prime ideal q = (q, (-b+sqrt d)/2): J = O iota(q) + O iota(c z')
    def act_prime(y, q, b):
        gens = [Q.mul(bb, iota(y, q, 0)) for bb in Q.B] + [Q.mul(bb, iota(y, Fr(c*(-b), 2), Fr(c, 2))) for bb in Q.B]
        gm = Q.lattice_min(gens, q)
        return conjby(gm, y)
    h = int(pari.qfbclassno(d))
    # generator of local torus: t = u + v sqrt d  with class of order (p+1)p^(n-1) in (O_K/p^n)^x/(Z/p^n)^x
    # search small t
    def order_local(u, v):
        # order of t in (O_K/c)^x / (Z/c)^x
        cur = (u % (2*c), v % (2*c)); k = 0
        tu, tv = Fr(u), Fr(v); pu, pv = Fr(1), Fr(0)
        for k in range(1, (p + 1)*c + 1):
            pu, pv = pu*tu + d*pv*tv, pu*tv + pv*tu
            # in Z + c O_K ?  element pu + pv sqrt d ; O_K = Z[theta], sqrt d = 2theta - d
            # pu + pv(2theta - d) : theta-coefficient 2pv must be = 0 mod c (and integrality)
            if (2*pv) % c == 0: return k
        return None
    tgen = None
    for (u, v) in itertools.product(range(1, 6), range(1, 6)):
        if (u*u - d*v*v) % p == 0: continue
        if order_local(u, v) == (p + 1)*G1: tgen = (u, v); break
    assert tgen
    # prime ideals for class group
    qgens = []
    for q in pari.primes(400):
        q = int(q)
        if q in (2,) or (N*ell*p*d) % q == 0 or pari.kronecker(d, q) != 1: continue
        bq = next(b for b in range(2*q) if (b*b - d) % (4*q) == 0)
        # weight W(q) = -w(alpha)/m with q^m = (alpha)
        F = pari.Qfb(q, bq, (bq*bq - d)//(4*q))
        m = 1; Fm = F
        while not (pari.qfbred(Fm) == pari.qfbred(pari.Qfb(1, d % 2, (d % 2 - d)//4))): Fm = pari.qfbcomp(Fm, F); m += 1
        # find alpha generating q^m: element of norm q^m in the ideal q^m: solve u^2 - d v^2 = 4 q^m with appropriate congruence
        alpha = None
        for vv in range(0, 10**6):
            rem = 4*q**m + d*vv*vv
            if rem < 0: break
            uu = math.isqrt(rem)
            if uu*uu == rem:
                # candidate (uu + vv sqrt d)/2 ; must lie in q^m (not in conj); test: divisible by prime above q with root bq
                for su in (uu, -uu):
                    au, av = Fr(su, 2), Fr(vv, 2)
                    # alpha in (q, (-bq+sqrt d)/2)^m  <=>  alpha bar in qbar^m... test via valuation: alpha ≡ 0 mod q-adic prime where sqrt d ≡ -bq? use embedding sqrt d -> root r with r ≡ bq...
                    # prime q = (q, (-bq + sqrt d)/2) contains (-bq+sqrt d)/2 so sqrt d ≡ bq mod q there
                    r = pari.sqrt(pari('%d + O(%d^%d)' % (d, q, m + 2)))
                    if pari.valuation(r - bq, q) < 1: r = -r
                    val = pari(str(au.numerator))/au.denominator + pari(str(av.numerator))/av.denominator*r
                    if pari.valuation(val, q) >= m: alpha = (au, av); break
                if alpha: break
        assert alpha, q
        mi = pow(m, -1, G1) if G1 > 1 else 0
        Wq = (-wlog(*alpha)*mi) % G1 if G1 > 1 else 0
        qgens.append((q, bq, Wq))
        if len(qgens) >= 4: break
    print("h", h, "tgen", tgen, "w(tgen)", wlog(*tgen), "qgens", qgens)
    wt = wlog(*tgen)
    # BFS over Pic(O_c)
    target = h*(p + 1)*G1
    nodes = {canon(x0): (x0, 0)}
    frontier = [canon(x0)]
    conflicts = 0
    while frontier:
        nf = []
        for key in frontier:
            y, w = nodes[key]
            moves = [(act_local(y, *tgen), (w + wt) % max(G1, 1))]
            for (q, bq, Wq) in qgens: moves.append((act_prime(y, q, bq), (w + Wq) % max(G1, 1)))
            for (y2, w2) in moves:
                k2 = canon(y2)
                if k2 in nodes:
                    if nodes[k2][1] != w2: conflicts += 1
                else:
                    nodes[k2] = (y2, w2); nf.append(k2)
        frontier = nf
        if len(nodes) > 3*target: break
    print("Gross points", len(nodes), "expected", target, "weight conflicts", conflicts)
    # reductions
    B0 = next(b for b in range(2*M) if (b*b - d) % (4*M) == 0)
    def red(y):
        xn = iota(y, Fr(c*(-B0), 2), Fr(c, 2))   # c(-B0+sqrt d)/2
        P = []
        for q in primes:
            if q == p: P.append(kerline(rho[q](y), q))
            else: P.append(kerline(rho[q](xn), q))
        return idx[tuple(P)]
    lam = 0; cnt = [0]*S
    for key, (y, w) in nodes.items():
        s = red(y); cnt[s] += 1
        lam += w*g[s]
    print("Lambda mod p:", lam % p, "(raw", lam, ")  | sum g over points:", sum(g[s]*k for s, k in enumerate(cnt)) % p)
