# D-02: qk2.py generalised to (i) definite quaternion algebras B_{ell,inf} of class number > 1 and
# (ii) level n >= 3 (g modulo p^(n-1), Hensel-lifted), so that kappa_n can be localised at an n-admissible prime ell
# (p^(n-1) | ell+1-a_ell).  No q-expansions.
# Cache: cache/g3_<N>_<curve md5>_<ell>_<p>_<k>.npy; a cached g is re-verified against a_r(E) before use (L-05).
# Usage: python3 qk3.py '<ainvs>' p n ell d1 [d2 ...]       (env HB = Hecke bound for verification)
# Output: RESULT ... Lambda=<mod p^(n-1)>.   Lambda = U * loc_ell(D_n), U a unit depending only on (E, ell, n).
import sys, os, re, math, itertools, time, struct, subprocess
import numpy as np
from fractions import Fraction as Fr
import flint
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from qkquat import pari, normline, act, kerline, P1
from qkquat import algebra
HERE = os.path.dirname(os.path.abspath(__file__))
WIED3 = os.environ.get("WIED3", "/tmp/claude-0/wied3")

def wied_run(rows, Rset, p, S, tag, mode, es=None, g=None, seed=7):
    """sparse Wiedemann over F_{p^9} (p=5) via wied3.c.  mode 0: kernel vector (F_p); mode 1: h with A h = -e, h[s0]=0."""
    if not os.path.exists(WIED3):
        os.makedirs(os.path.dirname(WIED3), exist_ok=True)
        subprocess.run(["gcc", "-O3", "-fopenmp", "-o", WIED3, os.path.join(HERE, "wied3.c")], check=True, stderr=subprocess.DEVNULL)
    k = 9
    a = pari('ffgen(%d^%d,\'a)' % (p, k)); pol = pari.minpoly(pari.ffprimroot(a))
    co = [int(pari.lift(pari.polcoef(pol, i))) for i in range(k + 1)]
    q = p**k
    rng = np.random.default_rng(12345 + seed)
    fn = "/tmp/claude-0/wied3_in_%s.bin" % tag
    with open(fn, "wb") as f:
        f.write(struct.pack("<ii", p, k)); f.write(struct.pack("<%di" % (k + 1), *co))
        f.write(struct.pack("<ii", S, len(Rset)))
        for R in rows:
            f.write(struct.pack("<iii", R.T.shape[1], int(rng.integers(0, q - 1)), R.a % p))
            f.write(R.T.astype("<i4").tobytes())
        f.write(struct.pack("<i", seed)); f.write(struct.pack("<i", mode))
        if mode == 1:
            for e in es: f.write((e % p).astype("<i4").tobytes())
            f.write((g % p).astype("<i4").tobytes())
    out = fn.replace("_in_", "_out_")
    t0 = time.time()
    subprocess.run([WIED3, fn, out, fn.replace("_in_", "_ck_") + "_m%d_s%d" % (mode, seed)], check=True)
    print("wied3 mode %d %.1fs" % (mode, time.time() - t0), flush=True)
    raw = np.fromfile(out, dtype="<i4")
    if mode == 1:
        assert raw[0] == -1; h = raw[1:].astype(np.int64); assert np.all(h < p); return h
    Q1 = int(raw[0]); w = raw[1:].astype(np.int64)
    nz = np.nonzero(w != Q1)[0]; base = w[nz[0]]
    lw = np.where(w == Q1, -1, (w - base) % Q1)
    step = Q1//(p - 1)
    assert np.all((lw[lw >= 0] % step) == 0), "kernel vector not F_p-rational"
    ps = pari.lift(pari.Mod(pari.Mod(1, p)*pari('x'), pari.Mod(1, p)*pari.lift(pol))**step)
    gfp = int(pari.lift(pari.polcoef(ps, 0)))
    tbl = [pow(gfp, i, p) for i in range(p - 1)]
    return np.array([0 if t < 0 else tbl[(t//step) % (p - 1)] for t in lw], dtype=np.int64)

def lcm(a, b): return a*b//math.gcd(a, b)

def pmat(X):
    """PARI matrix -> list of rows of strings, via str() (avoids cypari2 child Gens; see D9 double-free)"""
    t = str(X).replace(' ', '')
    assert t[0] == '[' and t[-1] == ']', t[:40]
    t = t[1:-1]
    if t == ';' or t == '': return []
    return [r.split(',') for r in t.split(';')]
def qfmin_cols(G, B):
    """columns of qfminim(G, B)[3] as lists of ints, parsed from the string"""
    t = str(pari('qfminim(%s,%d)' % (G, B))).replace(' ', '')
    t = t[t.index('[', 1):-1]
    rows = pmat(t)
    if not rows: return []
    return [list(c) for c in zip(*[[int(v) for v in r] for r in rows])]

class Alg:
    """B = (a,b) with standard coordinates (1,i,j,k); a fixed maximal order O = alg basis."""
    def __init__(self, ell):
        self.ell = ell
        self.a, self.b, OB = algebra(ell)
        self.O = Lat(self, OB)
        assert self.O.disc2() == ell**2, "not maximal"
    def mul(self, x, y):
        a, b = self.a, self.b
        x0, x1, x2, x3 = x; y0, y1, y2, y3 = y
        return (x0*y0 + a*x1*y1 + b*x2*y2 - a*b*x3*y3,
                x0*y1 + x1*y0 - b*x2*y3 + b*x3*y2,
                x0*y2 + x2*y0 + a*x1*y3 - a*x3*y1,
                x0*y3 + x3*y0 + x1*y2 - x2*y1)
    def conj(self, x): return (x[0], -x[1], -x[2], -x[3])
    def nrd(self, x): return x[0]**2 - self.a*x[1]**2 - self.b*x[2]**2 + self.a*self.b*x[3]**2
    def add(self, x, y): return tuple(s + t for s, t in zip(x, y))
    def scal(self, c, x): return tuple(Fr(c)*s for s in x)
    def inv(self, x): n = self.nrd(x); return tuple(Fr(t)/n for t in self.conj(x))
    def conjby(self, g, y): return self.mul(self.mul(g, y), self.inv(g))
    def lat(self, gens): return Lat(self, gens, hnf=True)

class Lat:
    """Z-lattice of rank 4 in B, basis given in standard coordinates (Fractions)."""
    def __init__(self, A, gens, hnf=False):
        self.A = A
        gens = [tuple(Fr(t) for t in g) for g in gens]
        if hnf:
            den = 1
            for g in gens:
                for t in g: den = lcm(den, t.denominator)
            M = pari.matrix(4, len(gens), [int(gens[j][i]*den) for i in range(4) for j in range(len(gens))])
            H = [[int(v) for v in r] for r in pmat(pari.mathnf(M))]; assert len(H[0]) == 4
            gens = [tuple(Fr(H[i][k], den) for i in range(4)) for k in range(4)]
            self.key = tuple(H[i][k] for i in range(4) for k in range(4)) + (den,)
        self.B = gens
        Mb = pari.matrix(4, 4, [str(self.B[j][i]) for i in range(4) for j in range(4)])
        Bi = pmat(Mb**-1)
        self.Bif = [[Fr(Bi[i][j]) for j in range(4)] for i in range(4)]
        G = [[2*(self.A.mul(x, self.A.conj(y))[0]) for y in self.B] for x in self.B]  # trd(x ybar)
        den = 1
        for r in G:
            for t in r: den = lcm(den, Fr(t).denominator)
        self.gden = den
        self.G = '[' + ';'.join(','.join(str(int(G[i][j]*den)) for j in range(4)) for i in range(4)) + ']'  # string, not a long-lived Gen (D9)
    def disc2(self):  # |det trd-Gram|, = ell^2 for a maximal order
        return abs(Fr(int(pari.matdet(pari(self.G))), self.gden**4))
    def coords(self, x): return [sum(self.Bif[i][j]*x[j] for j in range(4)) for i in range(4)]
    def elt(self, c): return tuple(sum(Fr(c[j])*self.B[j][i] for j in range(4)) for i in range(4))
    def contains(self, x): return all(c.denominator == 1 for c in self.coords(x))
    def vecs_of_norm(self, r, first=False):
        r = Fr(r)
        bound = r*2*self.gden; assert bound.denominator == 1
        out = []
        for v in qfmin_cols(self.G, int(bound)):
            x = self.elt(v)
            if self.A.nrd(x) == r:
                if first: return [x]
                out += [x, tuple(-t for t in x)]
        return out
    def nrd_lat(self):  # reduced norm of a (fractional) left O-ideal: [O:L] = nrd^2
        A = self.A
        Mb = pari.matrix(4, 4, [str(A.O.coords(self.B[j])[i]) for i in range(4) for j in range(4)])
        n2 = abs(Fr(str(pari.matdet(Mb))))
        r = Fr(math.isqrt(n2.numerator), math.isqrt(n2.denominator))
        assert r*r == n2, n2
        return r

def ideal_from(A, I, gens_right):
    """left O-ideal I * (sum Z gens) -> lattice generated by I.B[i]*g"""
    return A.lat([A.mul(e, g) for e in I.B for g in gens_right])

class Classes:
    """Left O-ideal classes I_1=O, ..., I_H with norms prime to `avoid`; right orders, units."""
    def __init__(self, A, avoid):
        self.A = A
        r0 = next(int(q) for q in pari.primes(50) if avoid % int(q) and int(q) != A.ell)
        self.r0 = r0
        O = A.O
        self.I = [O]; self.nI = [Fr(1)]
        self.SB = int(2*math.isqrt(A.ell)) + 4
        self.sigs = [self.sig(O, Fr(1))]
        self.OR = [O]
        self.units = [O.vecs_of_norm(1)]
        mass = Fr(len(self.units[0]), 1)
        target = Fr(A.ell - 1, 24)  # Eichler mass formula: sum 1/|O_i^x| = (ell-1)/24
        frontier = [0]
        while sum(Fr(1, len(u)) for u in self.units) < target:
            nf = []
            for i in frontier:
                for J in self.neighbours(i, r0):
                    if self.find(J) is None:
                        self.add(J); nf.append(len(self.I) - 1)
                        if sum(Fr(1, len(u)) for u in self.units) >= target: break
            frontier = nf
            assert frontier or sum(Fr(1, len(u)) for u in self.units) >= target
        assert sum(Fr(1, len(u)) for u in self.units) == target, "mass formula"
        self.H = len(self.I)
        print("classes H =", self.H, "unit orders", [len(u) for u in self.units], flush=True)
    def add(self, J):
        A = self.A
        n = J.nrd_lat()
        Or = A.lat([A.scal(Fr(1)/n, A.mul(A.conj(x), y)) for x in J.B for y in J.B])
        assert Or.disc2() == A.ell**2
        self.I.append(J); self.nI.append(n); self.OR.append(Or); self.units.append(Or.vecs_of_norm(1)); self.sigs.append(self.sig(J, n))
    def neighbours(self, i, r):
        """the r+1 left O-ideals J subset I_i, [I_i:J]=r^2:  J = I_i x + r I_i, x in O_R(I_i), r | nrd x"""
        A = self.A; I = self.I[i]; Or = self.OR[i]
        out = {}; bound = r
        while len(out) < r + 1:
            bound *= 2
            for v in qfmin_cols(Or.G, 2*bound*Or.gden):
                x = Or.elt(v)
                nx = A.nrd(x)
                if nx % r: continue
                if Or.contains(A.scal(Fr(1, r), x)): continue
                J = A.lat([A.mul(e, x) for e in I.B] + [A.scal(r, e) for e in I.B])
                if J.nrd_lat() != self.nI[i]*r: continue
                out.setdefault(J.key, J)
            if bound > 10**6: raise RuntimeError("neighbours")
        assert len(out) == r + 1
        return list(out.values())
    def sig(self, L, nL):
        """isometry invariant of the normalised norm form nrd(x)/nrd(L): counts of values 1..SB"""
        bound = Fr(2*self.SB)*nL*L.gden
        cnt = [0]*(self.SB + 1)
        for v in qfmin_cols(L.G, int(bound)):
            x = L.elt(v)
            v = self.A.nrd(x)/nL
            if v.denominator == 1 and v <= self.SB: cnt[int(v)] += 1
        return tuple(cnt)
    def find(self, L):
        """return (j, alpha) with L = I_j alpha, or None"""
        A = self.A; nL = L.nrd_lat(); sg = self.sig(L, nL)
        for j, I in enumerate(self.I):
            if self.sigs[j] != sg: continue
            P = A.lat([A.mul(A.conj(e), l) for e in I.B for l in L.B])
            t = self.nI[j]*nL
            v = P.vecs_of_norm(t, first=True)
            if v: return j, A.scal(Fr(1)/self.nI[j], v[0])
        return None

def splitting(A, q):
    """ring hom O -> M_2(F_q) (q != ell); also applied to elements of B integral at q"""
    O = A.O
    z = None
    for c in itertools.product(range(q), repeat=4):
        if not any(c): continue
        x = O.elt(c)
        if A.nrd(x) % q: continue
        vecs = [[int(t) % q for t in O.coords(A.mul(e, x))] for e in O.B]
        Mm = pari.matrix(4, 4, [vecs[j][i] for i in range(4) for j in range(4)])*pari.Mod(1, q)
        if pari.matrank(Mm) == 2: z = x; break
    U = pari.matimage(Mm)
    def rho0(x):
        cols = []
        for k in range(2):
            u = O.elt([int(pari.lift(U[i, k])) for i in range(4)])
            v = pari.matrix(4, 1, [pari.Mod(t.numerator, q)/t.denominator for t in O.coords(A.mul(x, u))])
            s = pari.matinverseimage(U, v)
            cols.append([int(pari.lift(s[0, 0])), int(pari.lift(s[1, 0]))])
        return ((cols[0][0], cols[1][0]), (cols[0][1], cols[1][1]))
    RB = [rho0(e) for e in O.B]
    def rho(x):
        cs = [int(t.numerator)*pow(t.denominator, -1, q) for t in O.coords(x)]
        return tuple(tuple(sum(cs[m]*RB[m][i][j] for m in range(4)) % q for j in range(2)) for i in range(2))
    for x in O.B:
        for y in O.B:
            mx, my, mxy = rho(x), rho(y), rho(A.mul(x, y))
            assert tuple(tuple(sum(mx[i][k]*my[k][j] for k in range(2)) % q for j in range(2)) for i in range(2)) == mxy
    return rho

def splitting_fast(A, q):
    if q < 40: return splitting(A, q)
    # zero divisor x0 + x1 i + j  in Z<i,j> (subset O up to index 2,4; fine for odd q)
    O = A.O
    for x1 in range(q):
        rhs = (A.a*x1*x1 + A.b) % q
        if rhs == 0 or pari.kronecker(rhs, q) == 1:
            x0 = int(pari.lift(pari.sqrt(pari.Mod(rhs, q)))) if rhs else 0
            z = (Fr(x0), Fr(x1), Fr(1), Fr(0)); break
    assert A.nrd(z) % q == 0
    vecs = [[int(t) % q for t in O.coords(A.mul(e, z))] for e in O.B]
    Mm = pari.matrix(4, 4, [vecs[j][i] for i in range(4) for j in range(4)])*pari.Mod(1, q)
    assert pari.matrank(Mm) == 2
    U = pari.matimage(Mm)
    def rho0(x):
        cols = []
        for k in range(2):
            u = O.elt([int(pari.lift(U[i, k])) for i in range(4)])
            v = pari.matrix(4, 1, [pari.Mod(t.numerator, q)/t.denominator for t in O.coords(A.mul(x, u))])
            s = pari.matinverseimage(U, v)
            cols.append([int(pari.lift(s[0, 0])), int(pari.lift(s[1, 0]))])
        return ((cols[0][0], cols[1][0]), (cols[0][1], cols[1][1]))
    RB = [rho0(e) for e in O.B]
    def rho(x):
        cs = [int(t.numerator)*pow(t.denominator, -1, q) for t in O.coords(x)]
        return tuple(tuple(sum(cs[m]*RB[m][i][j] for m in range(4)) % q for j in range(2)) for i in range(2))
    for x in O.B:
        for y in O.B:
            mx, my, mxy = rho(x), rho(y), rho(A.mul(x, y))
            assert tuple(tuple(sum(mx[i][k]*my[k][j] for k in range(2)) % q for j in range(2)) for i in range(2)) == mxy
    return rho

class SS:
    """supersingular points = Eichler orders of level N = disjoint union over classes i of O_i^x \\ prod_q P^1(Z/q)"""
    def __init__(self, A, C, N, primes):
        self.A, self.C, self.N, self.primes = A, C, N, primes
        t0 = time.time()
        self.rho = {q: splitting_fast(A, q) for q in primes}
        self.P1s = [P1(q) for q in primes]
        self.P1i = [{v: i for i, v in enumerate(L)} for L in self.P1s]
        self.radix = [len(L) for L in self.P1s]
        tot = 1
        for r_ in self.radix: tot *= r_
        self.tot = tot
        self.idx = []; self.reps = []; self.off = []
        for i in range(C.H):
            urho = [self.rhoall(u) for u in C.units[i]]
            idx = np.full(tot, -1, dtype=np.int64); start = len(self.reps); self.off.append(start)
            for code in range(tot):
                if idx[code] >= 0: continue
                P = self.decode(code)
                o = len(self.reps); self.reps.append((i, P))
                for R in urho: idx[self.encode(self.actpt(R, P))] = o
            self.idx.append(idx)
        self.S = len(self.reps)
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
    def index(self, i, P): return int(self.idx[i][self.encode(P)])
    def hecke_table(self, r):
        C = self.C
        T = np.zeros((self.S, r + 1), dtype=np.int32)
        for i in range(C.H):
            nb = []
            for J in C.neighbours(i, r):
                j, alpha = C.find(J)
                nb.append((j, self.rhoall(alpha)))
            for s in range(self.off[i], self.off[i + 1] if i + 1 < C.H else self.S):
                _, P = self.reps[s]
                for k, (j, R) in enumerate(nb): T[s, k] = self.index(j, self.actpt(R, P))
        return T

class HOp:
    """T_r - a_r as a sparse operator: (T x)(s) = sum_j x(T[s, j])"""
    def __init__(self, T, a): self.T, self.a = T, a
    def __matmul__(self, X):
        X = np.asarray(X, dtype=np.int64)
        return X[self.T].sum(axis=1) - self.a*X
    def dense(self):
        S = self.T.shape[0]
        A = np.zeros((S, S), dtype=np.int16)
        for j in range(self.T.shape[1]): np.add.at(A, (np.arange(S), self.T[:, j]), 1)
        A[np.arange(S), np.arange(S)] -= self.a
        return A.astype(np.int64)

def curve_tag(E):
    """8 hex digits of md5 of the minimal model: cache keys must name the curve, not only N (L-05, B-15)."""
    import hashlib
    m = pari.ellminimalmodel(E)
    return hashlib.md5(",".join(str(int(m[i])) for i in range(5)).encode()).hexdigest()[:8]

def tagged(cachefile, E):
    """g3_<N>_<ell>_... -> g3_<N>_<tag>_<ell>_... (idempotent)"""
    d, b = os.path.split(cachefile); t = curve_tag(E)
    if ("_%s_" % t) in b: return cachefile
    return os.path.join(d, re.sub(r"^(g3?_\d+)_", r"\g<1>_%s_" % t, b, count=1))

def verify_g(ss, E, g, mod, excl, HB, skip=()):
    """primes r < HB-th prime (r not dividing excl, not in skip) for which T_r g != a_r(E) g mod `mod`"""
    bad = []
    for r in pari.primes(HB):
        r = int(r)
        if excl % r == 0 or r in skip: continue
        T = ss.hecke_table(r)
        if not np.all(g[T].sum(axis=1) % mod == (int(pari.ellap(E, r))*g) % mod): bad.append(r)
    return bad

def load_verified(ss, E, mod, excl, cachefile, legacy=None):
    """load a cached g only if it is a Hecke eigenvector for THIS curve mod `mod` (L-05); legacy = untagged name.
    Checks the first HBLOAD primes (default 12); congruent forms mod `mod` share g, which is then still valid."""
    HB = int(os.environ.get("HBLOAD", "12"))
    for fn in [cachefile] + ([legacy] if legacy and legacy != cachefile else []):
        if not os.path.exists(fn): continue
        g = np.load(fn)
        if len(g) != ss.S: print("cache size mismatch, ignored:", fn, flush=True); continue
        bad = verify_g(ss, E, g, mod, excl, HB)
        if bad: print("cache is not an eigenvector for this curve, ignored:", fn, "bad r", bad, flush=True); continue
        print("g from cache", fn, "(verified on the first", HB, "primes)", flush=True)
        if fn != cachefile: np.save(cachefile, g)
        return g
    return None

def eigvec(ss, E, p, k, N, ell, cachefile):
    """g : SS -> Z/p^k, Hecke eigen with a_r(E) mod p^k (k = n-1)"""
    excl = N*ell*p
    legacy = cachefile; cachefile = tagged(cachefile, E)
    g = load_verified(ss, E, p**k, excl, cachefile, legacy)
    if g is not None: return g
    Rset = [int(r) for r in pari.primes(40) if excl % int(r)][:4]
    S = ss.S
    tabs = {r: ss.hecke_table(r) for r in Rset}
    rng = np.random.default_rng(7)
    t0 = time.time()
    rows = []
    for r in Rset:
        T = tabs[r]; ar = int(pari.ellap(E, r))
        rows.append(HOp(T, ar))
    def fm(Mnp, mod_):
        r_, c_ = Mnp.shape
        return flint.nmod_mat(r_, c_, [int(x) for x in (Mnp % mod_).flatten()], mod_)
    def tonp(X, rows_, cols_): return np.array([[int(X[i, j]) for j in range(cols_)] for i in range(rows_)], dtype=np.int64)
    def affine(es):
        """all h mod p with R_r h = -e_r (mod p) for every r: returns (h0, K) with h = h0 + K z; es=None -> homogeneous"""
        hom = es is None
        R0 = rows[0]
        ncol = S + (0 if hom else 1)
        Mf = flint.nmod_mat(S, ncol, p)
        acc = {}
        for jcol in range(R0.T.shape[1]):
            for srow, tcol in enumerate(R0.T[:, jcol].tolist()): acc[(srow, tcol)] = acc.get((srow, tcol), 0) + 1
        for srow in range(S): acc[(srow, srow)] = acc.get((srow, srow), 0) - R0.a
        for (i_, j_), v_ in acc.items():
            if v_ % p: Mf[i_, j_] = v_ % p
        del acc
        if not hom:
            for i_ in range(S):
                if es[0][i_] % p: Mf[i_, S] = int(es[0][i_] % p)  # D0 x + e t = 0  =>  D0 (x/t) = -e
        X, nul = Mf.nullspace(); X = tonp(X, ncol, nul)
        if hom: h0 = np.zeros(S, dtype=np.int64); K = X
        else:
            piv = next(c for c in range(nul) if X[S, c] % p)
            h0 = X[:S, piv]*pow(int(X[S, piv]), -1, p) % p
            K = np.array([X[:S, c] - X[S, c]*h0 for c in range(nul) if c != piv]).T % p
            # remaining columns span the homogeneous kernel
        for t in range(1, len(rows)):
            Rt = rows[t]
            RK = (Rt @ K) % p
            rhs = np.zeros(S, dtype=np.int64) if hom else (es[t] + Rt @ h0) % p  # RK z + rhs t = 0  =>  Rt(h0 + K z/t) = -e_t
            aug = np.hstack([RK, rhs[:, None]])
            Y, nl = fm(aug, p).nullspace(); Y = tonp(Y, aug.shape[1], nl)
            m = K.shape[1]
            if hom:
                # homogeneous: columns with last coord arbitrary; restrict to last coord 0 combos
                Z = np.array([Y[:m, c] for c in range(nl) if Y[m, c] % p == 0] + [], dtype=np.int64).T
                if Z.size == 0: Z = Y[:m, :0]
                K = (K @ Z) % p
            else:
                piv = next((c for c in range(nl) if Y[m, c] % p), None)
                assert piv is not None, ("no lift at operator", Rset[t])
                z0 = Y[:m, piv]*pow(int(Y[m, piv]), -1, p) % p
                h0 = (h0 + K @ z0) % p
                Z = np.array([ (Y[:m, c] - Y[m, c]*(Y[:m, piv]*pow(int(Y[m, piv]), -1, p))) % p for c in range(nl) if c != piv], dtype=np.int64).T
                K = (K @ Z) % p if Z.size else K[:, :0]
        return h0, K
    sparse = S > int(os.environ.get("DENSE", "15000"))
    part = lambda j: cachefile.replace(".npy", "_part%d.npy" % j)   # checkpoints: g mod p^j
    have = max([j for j in range(1, k + 1) if os.path.exists(part(j))], default=0)
    if have:
        g = np.load(part(have)); print("resume from", part(have), flush=True)
    elif sparse:
        g = wied_run(rows, Rset, p, S, "%d_%s_%d" % (N, curve_tag(E), ell), 0)
    else:
        _, K = affine(None)
        assert K.shape[1] == 1, ("eigenspace dim mod p", K.shape[1])
        g = K[:, 0] % p
    for R in rows: assert np.all((R @ g) % p == 0), "not an eigenvector mod p"
    print("mod p kernel %.1fs" % (time.time() - t0), flush=True)
    if not have: np.save(part(1), g); have = 1
    mod = p**have
    for step in range(have, k):
        es = []
        for R in rows:
            e = (R @ g) % (mod*p); assert np.all(e % mod == 0); es.append((e//mod) % p)
        if sparse: h0 = wied_run(rows, Rset, p, S, "%d_%s_%d" % (N, curve_tag(E), ell), 1, es=es, g=g % p, seed=7 + step)
        else: h0, _ = affine(es)
        g = (g + mod*h0) % (mod*p); mod *= p
        bad = [Rset[t] for t, R in enumerate(rows) if not np.all((R @ g) % mod == 0)]
        assert not bad, ("lift fails for", bad, "mod", mod)
        np.save(part(step + 1), g)
    print("eigvec mod %d done %.1fs" % (mod, time.time() - t0), flush=True)
    HB = int(os.environ.get("HB", "30"))
    bad = verify_g(ss, E, g, mod, excl, HB, skip=Rset)
    assert not bad, ("eigen check failed", bad)
    print("g verified for r <", HB, "mod", mod, "nonzero mod p:", int(np.count_nonzero(g % p)), flush=True)
    np.save(cachefile, g)
    return g

def gross_lambda(A, C, ss, g, E, N, p, n, ell, d):
    M = N//p; c = p**n; G1 = p**(n - 1)
    # base point: some class j0 with an optimal embedding of O_K, then conductor c
    start = None
    for j0 in range(C.H):
        Or = C.OR[j0]
        for s in Or.vecs_of_norm(-d):
            if s[0] == 0 and Or.contains(A.scal(Fr(1, 2), A.add((d, 0, 0, 0), s))):
                start = (j0, s); break
        if start: break
    assert start
    j0, s0 = start; Or = C.OR[j0]
    iota0 = lambda u, v: A.add((Fr(u), 0, 0, 0), A.scal(Fr(v), s0))
    x0 = None
    # conductor-c point: L = I_j0 beta + c I_j0 (norm c), L = I_j alpha, y = alpha iota0 alpha^-1 (class-number-one case: alpha = beta)
    I0 = C.I[j0]; bound = c
    tried = set()
    while x0 is None and bound < c*4096:
        bound *= 2
        for vv_ in qfmin_cols(Or.G, 2*bound*Or.gden):
            beta = Or.elt(vv_)
            nb = A.nrd(beta)
            if nb % c or (nb//c) % p or nb in tried and False: continue
            if all(t % p == 0 for t in Or.coords(beta)): continue
            L = A.lat([A.mul(e, beta) for e in I0.B] + [A.scal(c, e) for e in I0.B])
            if L.nrd_lat() != C.nI[j0]*c: continue
            jj, alpha = C.find(L)
            y = A.conjby(alpha, iota0(Fr(c*d, 2), Fr(c, 2)))
            if not C.OR[jj].contains(y): continue
            if any(C.OR[jj].contains(A.scal(Fr(1, p), A.add(y, (-m, 0, 0, 0)))) for m in range(p)): continue
            x0 = y; j0 = jj; break
    assert x0 is not None
    iota = lambda y, u, v: A.add((Fr(u) - Fr(v)*d, 0, 0, 0), A.scal(Fr(2*v, c), y))
    def canon(j, y):
        return (j, min(tuple(C.OR[j].coords(A.conjby(u, y))) for u in C.units[j]))
    PR = n + 8
    def wlog(u, v):
        Nm = Fr(u)**2 - d*Fr(v)**2
        Aa = ((Fr(u)**2 + d*Fr(v)**2)/Nm, 2*Fr(u)*Fr(v)/Nm)
        P_ = lambda t: pari(str(t.numerator))/pari(str(t.denominator)) + pari('O(%d^%d)' % (p, PR))
        a_ = (P_(Aa[0]), P_(Aa[1]))
        mul = lambda x, y: (x[0]*y[0] + d*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
        r = (pari(1) + pari('O(%d^%d)' % (p, PR)), pari(0) + pari('O(%d^%d)' % (p, PR)))
        for _ in range(p + 1): r = mul(r, a_)
        xx = (r[0] - 1, r[1]); L = (pari(0), pari(0)); pw = (pari(1), pari(0))
        for k in range(1, 4*(n + 3)):
            pw = mul(pw, xx); sg = 1 if k % 2 else -1
            L = (L[0] + sg*pw[0]/k, L[1] + sg*pw[1]/k)
        return int(pari.truncate(L[1]/p)) % G1 if G1 > 1 else 0
    def move(j, y, gens_right):
        L = A.lat([A.mul(e, t) for e in C.I[j].B for t in gens_right])
        j2, alpha = C.find(L)
        y2 = A.conjby(alpha, y)
        assert C.OR[j2].contains(y2)
        return j2, y2
    def act_local(j, y, u, v):
        it = iota(y, u, v)
        return move(j, y, [it, (p**(2*n), 0, 0, 0)])
    def act_prime(j, y, q, b):
        return move(j, y, [iota(y, q, 0), iota(y, Fr(c*(-b), 2), Fr(c, 2))])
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
    k0 = canon(j0, x0)
    nodes = {k0: (j0, x0, 0)}; frontier = [k0]; conflicts = 0
    while frontier:
        nf = []
        for key in frontier:
            j, y, w = nodes[key]
            mv = [(act_local(j, y, *tgen), (w + wt) % G1)] + [(act_prime(j, y, q, bq), (w + Wq) % G1) for (q, bq, Wq) in qgens]
            for ((j2, y2), w2) in mv:
                k2 = canon(j2, y2)
                if k2 in nodes:
                    if nodes[k2][2] != w2: conflicts += 1
                else: nodes[k2] = (j2, y2, w2); nf.append(k2)
        frontier = nf
    B0 = next(b for b in range(2*M) if (b*b - d) % (4*M) == 0)
    def red(j, y):
        xn = iota(y, Fr(c*(-B0), 2), Fr(c, 2))
        P = [kerline(ss.rho[q](y), q) if q == p else kerline(ss.rho[q](xn), q) for q in ss.primes]
        return ss.index(j, tuple(P))
    lam = 0; tot = 0
    for key, (j, y, w) in nodes.items():
        s = red(j, y); lam += w*int(g[s]); tot += int(g[s])
    ok = (len(nodes) == target and conflicts == 0 and tot % p == 0)
    return lam % G1, dict(h=h, points=len(nodes), target=target, conflicts=conflicts, sumg=tot % G1, ok=ok)

if __name__ == "__main__":
    CURVE = sys.argv[1]; p = int(sys.argv[2]); n = int(sys.argv[3]); ell = int(sys.argv[4]); ds = [int(t) for t in sys.argv[5:]]
    E = pari('ellinit(%s)' % CURVE); N = int(pari.ellglobalred(E)[0])
    aell = int(pari.ellap(E, ell)); k = n - 1
    print("N", N, "ell", ell, "a_ell", aell, "ell+1-a_ell", ell + 1 - aell, flush=True)
    assert N % ell and (ell*ell - 1) % p and (ell + 1 - aell) % p**k == 0, "ell not n-admissible"
    A = Alg(ell)
    primes = [int(t) for t in pari.factor(N)[0]]
    C = Classes(A, N*p)
    ss = SS(A, C, N, primes)
    os.makedirs(os.path.join(HERE, "cache"), exist_ok=True)
    g = eigvec(ss, E, p, k, N, ell, os.path.join(HERE, "cache", "g3_%d_%d_%d_%d.npy" % (N, ell, p, k)))
    for d in ds:
        if pari.kronecker(d, ell) != -1: print("d", d, "skip: ell not inert"); continue
        t0 = time.time()
        lam, info = gross_lambda(A, C, ss, g, E, N, p, n, ell, d)
        print("RESULT N=%d ell=%d p=%d n=%d d=%d Lambda=%d" % (N, ell, p, n, d, lam), info, "%.0fs" % (time.time() - t0), flush=True)
