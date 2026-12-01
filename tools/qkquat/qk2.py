# D-01 scalable driver.  loc_ell of the plectic Kolyvagin class D_n, via Gross points on B_{ell,inf} and the mod p eigenfunction g.
# Usage: python3 qk2.py '<ainvs>' p n ell d1 [d2 ...]        (env: HB=hecke bound for verification, RSET=primes for Wiedemann)
# g is cached in trackD/cache/g_<N>_<curve md5>_<ell>_<p>.npy and re-verified against a_r(E) before use (L-05)
import sys, os, math, itertools, struct, subprocess, time
import numpy as np
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from qkquat import Quat, pari, normline, act, kerline, P1
HERE = os.path.dirname(os.path.abspath(__file__))
WIED = os.environ.get("WIED", "/tmp/claude-0/wied2")
if not os.path.exists(WIED):  # project mount is noexec: build the solver locally
    os.makedirs(os.path.dirname(WIED), exist_ok=True)
    subprocess.run(["gcc", "-O3", "-fopenmp", "-o", WIED, os.path.join(HERE, "wied2.c")], check=True, stderr=subprocess.DEVNULL)

def splitting(Q, q):
    # zero divisor z = x0 + x1 i + j  (in Z<i,j> subset O) with nrd = 0 mod q
    if q == 2:
        cand = [c for c in itertools.product(range(2), repeat=4) if any(c) and Q.nrd(Q.elt(c)) % 2 == 0]
        z = Q.elt(cand[0])
    else:
        z = None
        for x1 in range(q):
            rhs = (Q.a*x1*x1 + Q.b) % q
            if rhs == 0 or pari.kronecker(rhs, q) == 1:
                x0 = int(pari.lift(pari.sqrt(pari.Mod(rhs, q)))) if rhs else 0
                z = (Fr(x0), Fr(x1), Fr(1), Fr(0)); break
        assert Q.nrd(z) % q == 0
    vecs = [[int(t) % q for t in Q.coords(Q.mul(e, z))] for e in Q.B]
    Mm = pari.matrix(4, 4, [vecs[j][i] for i in range(4) for j in range(4)])*pari.Mod(1, q)
    if pari.matrank(Mm) != 2:
        # z might be 0 mod q in some coordinate system; fall back to brute search
        for c in itertools.product(range(q), repeat=4):
            if not any(c): continue
            z = Q.elt(c)
            if Q.nrd(z) % q: continue
            vecs = [[int(t) % q for t in Q.coords(Q.mul(e, z))] for e in Q.B]
            Mm = pari.matrix(4, 4, [vecs[j][i] for i in range(4) for j in range(4)])*pari.Mod(1, q)
            if pari.matrank(Mm) == 2: break
    U = pari.matimage(Mm)
    def rho0(x):
        cols = []
        for k in range(2):
            u = Q.elt([int(pari.lift(U[i, k])) for i in range(4)])
            v = pari.matrix(4, 1, [pari.Mod(t.numerator, q)/t.denominator for t in Q.coords(Q.mul(x, u))])
            s = pari.matinverseimage(U, v)
            cols.append([int(pari.lift(s[0, 0])), int(pari.lift(s[1, 0]))])
        return ((cols[0][0], cols[1][0]), (cols[0][1], cols[1][1]))
    RB = [rho0(e) for e in Q.B]
    def rho(x):
        cs = [int(t.numerator)*pow(t.denominator, -1, q) for t in Q.coords(x)]
        return tuple(tuple(sum(cs[m]*RB[m][i][j] for m in range(4)) % q for j in range(2)) for i in range(2))
    # check homomorphism
    for x in Q.B:
        for y in Q.B:
            mx, my, mxy = rho(x), rho(y), rho(Q.mul(x, y))
            pr = tuple(tuple(sum(mx[i][k]*my[k][j] for k in range(2)) % q for j in range(2)) for i in range(2))
            assert pr == mxy
    return rho

class SSdata:
    def __init__(self, Q, N, primes):
        self.Q, self.N, self.primes = Q, N, primes
        t0 = time.time()
        self.rho = {q: splitting(Q, q) for q in primes}
        self.P1s = [P1(q) for q in primes]
        self.P1i = [{v: i for i, v in enumerate(L)} for L in self.P1s]
        self.radix = [len(L) for L in self.P1s]
        tot = 1
        for r_ in self.radix: tot *= r_
        self.tot = tot
        urho = [self.rhoall(u) for u in Q.units]
        self.idx = np.full(tot, -1, dtype=np.int64); reps = []
        # orbits
        for code in range(tot):
            if self.idx[code] >= 0: continue
            P = self.decode(code)
            o = len(reps); reps.append(P)
            for R in urho: self.idx[self.encode(self.actpt(R, P))] = o
        self.reps = reps; self.S = len(reps)
        print("SS points", self.S, "time %.1fs" % (time.time() - t0), flush=True)
    def rhoall(self, x): return {q: self.rho[q](x) for q in self.primes}
    def decode(self, code):
        P = []
        for i, r_ in enumerate(self.radix): P.append(self.P1s[i][code % r_]); code //= r_
        return tuple(P)
    def encode(self, P):
        code = 0; mul = 1
        for i, r_ in enumerate(self.radix): code += self.P1i[i][P[i]]*mul; mul *= r_
        return code
    def actpt(self, R, P): return tuple(normline(act(R[q], P[i], q), q) for i, q in enumerate(self.primes))
    def index(self, P): return int(self.idx[self.encode(P)])
    def hecke_table(self, r):
        Q = self.Q
        rr = splitting(Q, r)
        reps = {}
        for v in Q.vecs_of_norm(r):
            x = Q.elt(v); key = kerline(rr(x), r)
            if key not in reps: reps[key] = x
        assert len(reps) == r + 1
        Rr = [self.rhoall(x) for x in reps.values()]
        T = np.zeros((self.S, r + 1), dtype=np.int32)
        for s, P in enumerate(self.reps):
            for j, R in enumerate(Rr): T[s, j] = self.index(self.actpt(R, P))
        return T

def curve_tag(E):
    """8 hex digits of md5 of the minimal model: cache keys must name the curve, not only N (L-05, B-15)."""
    import hashlib
    m = pari.ellminimalmodel(E)
    return hashlib.md5(",".join(str(int(m[i])) for i in range(5)).encode()).hexdigest()[:8]

def verify_g(ss, E, g, p, excl, HB, skip=()):
    bad = []
    for r in pari.primes(HB):
        r = int(r)
        if excl % r == 0 or r in skip: continue
        T = ss.hecke_table(r)
        if not np.all(g[T].sum(axis=1) % p == (int(pari.ellap(E, r))*g) % p): bad.append(r)
    return bad

def eigvec(ss, E, p, N, ell, cachefile, legacy=None):
    excl = N*ell*p
    HB0 = int(os.environ.get("HBLOAD", "12"))  # first HBLOAD primes (L-05)
    for fn in [cachefile] + ([legacy] if legacy and legacy != cachefile else []):
        if not os.path.exists(fn): continue
        g = np.load(fn)
        if len(g) != ss.S: print("cache size mismatch, ignored:", fn, flush=True); continue
        bad = verify_g(ss, E, g, p, excl, HB0)
        if bad: print("cache is not an eigenvector for this curve, ignored:", fn, "bad r", bad, flush=True); continue
        print("g from cache", fn, "(verified)", flush=True)
        if fn != cachefile: np.save(cachefile, g)
        return g
    Rset = [int(r) for r in os.environ.get("RSET", "").split(",") if r] or [int(r) for r in pari.primes(30) if excl % int(r)][:4]
    tabs = {}
    for r in Rset: tabs[r] = ss.hecke_table(r)
    S = ss.S
    if S <= int(os.environ.get("DENSE", "1500")):
        rows = []
        for r in Rset:
            T = tabs[r]; ar = int(pari.ellap(E, r))
            A = np.zeros((S, S), dtype=np.int64)
            for j in range(r + 1): np.add.at(A, (np.arange(S), T[:, j]), 1)
            A[np.arange(S), np.arange(S)] -= ar
            rows.append(A % p)
        A = np.vstack(rows)
        K = pari.matker(pari.matrix(A.shape[0], S, [int(x) for x in A.flatten()])*pari.Mod(1, p))
        assert int(pari.matsize(K)[1]) == 1, ("eigenspace dim", pari.matsize(K))
        g = np.array([int(pari.lift(K[i, 0])) for i in range(S)], dtype=np.int64)
    else:
        k = 9
        a = pari('ffgen(%d^%d,\'a)' % (p, k)); pol = pari.minpoly(pari.ffprimroot(a))
        co = [int(pari.lift(pari.polcoef(pol, i))) for i in range(k + 1)]
        q = p**k
        rng = np.random.default_rng(12345)
        fn = os.path.join(HERE, "cache", "wied_in_%d_%s_%d.bin" % (N, curve_tag(E), ell))
        with open(fn, "wb") as f:
            f.write(struct.pack("<ii", p, k)); f.write(struct.pack("<%di" % (k + 1), *co))
            f.write(struct.pack("<ii", S, len(Rset)))
            for r in Rset:
                f.write(struct.pack("<iii", r + 1, int(rng.integers(0, q - 1)), int(pari.ellap(E, r)) % p))
                f.write(tabs[r].astype("<i4").tobytes())
            f.write(struct.pack("<i", 7))
        out = fn.replace("wied_in", "wied_out")
        t0 = time.time()
        subprocess.run([WIED, fn, out], check=True)
        print("wiedemann %.1fs" % (time.time() - t0), flush=True)
        raw = np.fromfile(out, dtype="<i4"); Q1 = int(raw[0]); w = raw[1:].astype(np.int64)
        # normalise: divide by a nonzero entry -> entries should be in F_p (logs multiple of (q-1)/(p-1))
        nz = np.nonzero(w != Q1)[0]; base = w[nz[0]]
        lw = np.where(w == Q1, -1, (w - base) % Q1)
        step = Q1//(p - 1)
        assert np.all((lw[lw >= 0] % step) == 0), "kernel vector not F_p-rational (collision?)"
        # C used the root x of pol as generator; F_p^x generator = x^step
        ps = pari.lift(pari.Mod(pari.Mod(1, p)*pari('x'), pari.Mod(1, p)*pari.lift(pol))**step)
        gfp = int(pari.lift(pari.polcoef(ps, 0)))
        tbl = [pow(gfp, i, p) for i in range(p - 1)]
        g = np.array([0 if t < 0 else tbl[(t//step) % (p - 1)] for t in lw], dtype=np.int64)
        del tabs
    # verification with more Hecke operators
    HB = int(os.environ.get("HB", "60"))
    bad = verify_g(ss, E, g, p, excl, HB, skip=Rset)
    assert not bad, ("eigen check failed", bad)
    print("g verified for r <", HB, "nonzero entries", int(np.count_nonzero(g)), flush=True)
    np.save(cachefile, g)
    return g

def gross_lambda(Q, ss, g, E, N, p, n, ell, d):
    M = N//p; c = p**n; G1 = p**(n - 1)
    s0 = None
    for v in Q.vecs_of_norm(-d):
        x = Q.elt(v)
        if x[0] == 0 and Q.inO(Q.scal(Fr(1, 2), Q.add((d, 0, 0, 0), x))): s0 = x; break
    assert s0 is not None
    iota0 = lambda u, v: Q.add((Fr(u), 0, 0, 0), Q.scal(Fr(v), s0))
    x0 = None
    for v in Q.vecs_of_norm(c):
        beta = Q.elt(v)
        if all(t % p == 0 for t in Q.coords(beta)): continue
        y = Q.mul(Q.mul(beta, iota0(Fr(c*d, 2), Fr(c, 2))), Q.inv(beta))
        assert Q.inO(y)
        if any(Q.inO(Q.scal(Fr(1, p), Q.add(y, (-m, 0, 0, 0)))) for m in range(p)): continue
        x0 = y; break
    iota = lambda y, u, v: Q.add((Fr(u) - Fr(v)*d, 0, 0, 0), Q.scal(Fr(2*v, c), y))
    canon = lambda y: min(tuple(Q.coords(Q.mul(Q.mul(u, y), Q.inv(u)))) for u in Q.units)
    conjby = lambda gm, y: Q.mul(Q.mul(gm, y), Q.inv(gm))
    PR = n + 8
    def wlog(u, v):
        Nm = Fr(u)**2 - d*Fr(v)**2
        A = ((Fr(u)**2 + d*Fr(v)**2)/Nm, 2*Fr(u)*Fr(v)/Nm)
        P_ = lambda t: pari(str(t.numerator))/pari(str(t.denominator)) + pari('O(%d^%d)' % (p, PR))
        a_ = (P_(A[0]), P_(A[1]))
        mul = lambda x, y: (x[0]*y[0] + d*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
        r = (pari(1) + pari('O(%d^%d)' % (p, PR)), pari(0) + pari('O(%d^%d)' % (p, PR)))
        for _ in range(p + 1): r = mul(r, a_)
        xx = (r[0] - 1, r[1]); L = (pari(0), pari(0)); pw = (pari(1), pari(0))
        for k in range(1, 4*(n + 3)):
            pw = mul(pw, xx); sg = 1 if k % 2 else -1
            L = (L[0] + sg*pw[0]/k, L[1] + sg*pw[1]/k)
        return int(pari.truncate(L[1]/p)) % G1 if G1 > 1 else 0
    def act_local(y, u, v):
        it = iota(y, u, v)
        gens = [Q.mul(b, Q.scal(c, it)) for b in Q.B] + [Q.scal(c*p**(2*n), b) for b in Q.B]
        return conjby(Q.scal(Fr(1, c), Q.lattice_min(gens, c*c)), y)
    def act_prime(y, q, b):
        gens = [Q.mul(bb, iota(y, q, 0)) for bb in Q.B] + [Q.mul(bb, iota(y, Fr(c*(-b), 2), Fr(c, 2))) for bb in Q.B]
        return conjby(Q.lattice_min(gens, q), y)
    h = int(pari.qfbclassno(d))
    def order_local(u, v):
        tu, tv = Fr(u), Fr(v); pu, pv = Fr(1), Fr(0)
        for k in range(1, (p + 1)*c + 1):
            pu, pv = pu*tu + d*pv*tv, pu*tv + pv*tu
            if (2*pv) % c == 0: return k
    tgen = next((u, v) for (u, v) in itertools.product(range(1, 8), range(1, 8)) if (u*u - d*v*v) % p and order_local(u, v) == (p + 1)*G1)
    qgens = []
    one = pari.qfbred(pari.Qfb(1, d % 2, (d % 2 - d)//4))
    for q in pari.primes(2000):
        q = int(q)
        if q == 2 or (N*ell*p*d) % q == 0 or pari.kronecker(d, q) != 1: continue
        bq = next(b for b in range(2*q) if (b*b - d) % (4*q) == 0)
        F = pari.Qfb(q, bq, (bq*bq - d)//(4*q)); m = 1; Fm = F
        while pari.qfbred(Fm) != one: Fm = pari.qfbcomp(Fm, F); m += 1
        alpha = None; r_ = pari.sqrt(pari('%d + O(%d^%d)' % (d, q, m + 2)))
        if pari.valuation(r_ - bq, q) < 1: r_ = -r_
        vv = 0
        while alpha is None:
            rem = 4*q**m + d*vv*vv
            if rem < 0: break
            uu = math.isqrt(rem)
            if uu*uu == rem:
                for su in (uu, -uu):
                    au, av = Fr(su, 2), Fr(vv, 2)
                    val = pari(str(au.numerator))/au.denominator + pari(str(av.numerator))/av.denominator*r_
                    if pari.valuation(val, q) >= m: alpha = (au, av); break
            vv += 1
        assert alpha
        Wq = (-wlog(*alpha)*pow(m, -1, G1)) % G1 if G1 > 1 else 0
        qgens.append((q, bq, Wq))
        if len(qgens) >= 4: break
    wt = wlog(*tgen); target = h*(p + 1)*G1
    nodes = {canon(x0): (x0, 0)}; frontier = [canon(x0)]; conflicts = 0
    while frontier:
        nf = []
        for key in frontier:
            y, w = nodes[key]
            moves = [(act_local(y, *tgen), (w + wt) % G1)] + [(act_prime(y, q, bq), (w + Wq) % G1) for (q, bq, Wq) in qgens]
            for (y2, w2) in moves:
                k2 = canon(y2)
                if k2 in nodes:
                    if nodes[k2][1] != w2: conflicts += 1
                else: nodes[k2] = (y2, w2); nf.append(k2)
        frontier = nf
    B0 = next(b for b in range(2*M) if (b*b - d) % (4*M) == 0)
    def red(y):
        xn = iota(y, Fr(c*(-B0), 2), Fr(c, 2))
        P = [kerline(ss.rho[q](y), q) if q == p else kerline(ss.rho[q](xn), q) for q in ss.primes]
        return ss.index(tuple(P))
    lam = 0; tot = 0
    for key, (y, w) in nodes.items():
        s = red(y); lam += w*int(g[s]); tot += int(g[s])
    ok = (len(nodes) == target and conflicts == 0 and tot % p == 0)
    return lam % p, dict(h=h, points=len(nodes), target=target, conflicts=conflicts, sumg=tot % p, ok=ok)

if __name__ == "__main__":
    CURVE = sys.argv[1]; p = int(sys.argv[2]); n = int(sys.argv[3]); ell = int(sys.argv[4]); ds = [int(t) for t in sys.argv[5:]]
    E = pari('ellinit(%s)' % CURVE); N = int(pari.ellglobalred(E)[0])
    aell = int(pari.ellap(E, ell))
    print("N", N, "a_ell", aell, "(ell+1-a_ell) mod p", (ell + 1 - aell) % p, flush=True)
    assert N % ell and (ell*ell - 1) % p
    Q = Quat(ell)
    primes = [int(t) for t in pari.factor(N)[0]]
    ss = SSdata(Q, N, primes)
    os.makedirs(os.path.join(HERE, "cache"), exist_ok=True)
    g = eigvec(ss, E, p, N, ell, os.path.join(HERE, "cache", "g_%d_%s_%d_%d.npy" % (N, curve_tag(E), ell, p)),
               legacy=os.path.join(HERE, "cache", "g_%d_%d_%d.npy" % (N, ell, p)))
    for d in ds:
        if pari.kronecker(d, ell) != -1: print("d", d, "skip: ell not inert"); continue
        t0 = time.time()
        lam, info = gross_lambda(Q, ss, g, E, N, p, n, ell, d)
        print("RESULT N=%d ell=%d p=%d n=%d d=%d Lambda=%d" % (N, ell, p, n, d, lam), info, "%.0fs" % (time.time() - t0), flush=True)
