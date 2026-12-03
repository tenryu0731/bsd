"""X-37 falsification tests (X440/X441).  Predictions recorded BEFORE running:

T1 (Lemma R, elliptic case): for g = rotation by angle a about p in H^2 and
    h = x g x^{-1} with d = dist(p, x p) > 0,  tr(g h^{-1}) = 2 + 2 sin^2(a)(cosh d - 1) > 2.
    Prediction: formula matches to 1e-9 on all 2000 random samples; 0 exceptions.
T2 (Lemma R, parabolic case): u = [[1,s],[0,1]], v = [[1,0],[t,1]], st != 0:
    max(|tr uv|, |tr uv^{-1}|) = 2 + |st| > 2.  Prediction: 0 exceptions in 2000 samples.
T3 (Lemma R, contrapositive on random Zariski-dense pairs): for random pairs of
    elliptic generators with distinct fixed points, some word of length <= 4 is hyperbolic.
    Prediction: 500/500 pairs.
T4 (Schur dichotomy / Frobenius-Schur): the space of G-equivariant antilinear maps
    J = M o conj on an irreducible V is <= 1-dim; J^2 = c*Id with c real.
    Prediction: S3 standard c > 0 (real type), Q8 c < 0 (quaternionic), Z/3 (omega) no J.
T5 (Hasse, normalisation of Frobenius): for 5077a1 (y^2+y=x^3-7x+6, rank 3) and 37a1
    (y^2+y=x^3-x, rank 1), every good prime l < 3000 has |a_l/sqrt(l)| < 2, i.e. the
    unitary Frobenius image in SL2(R) would be elliptic.  Prediction: 0 exceptions.
"""
import numpy as np

rng = np.random.default_rng(37)
TOL = 1e-9

def rot(a):
    return np.array([[np.cos(a), -np.sin(a)], [np.sin(a), np.cos(a)]])

def rand_sl2():
    while True:
        m = rng.normal(size=(2, 2))
        d = np.linalg.det(m)
        if d > 0.1:
            return m / np.sqrt(d)

def moebius(m, z):
    return (m[0, 0] * z + m[0, 1]) / (m[1, 0] * z + m[1, 1])

def hdist(z, w):
    return np.arccosh(1 + abs(z - w) ** 2 / (2 * z.imag * w.imag))

# T1
bad = 0
for _ in range(2000):
    a = rng.uniform(0.05, np.pi - 0.05)
    k = rand_sl2()                      # g fixes p = k(i)
    g = k @ rot(a) @ np.linalg.inv(k)
    x = rand_sl2()
    h = x @ g @ np.linalg.inv(x)
    p = moebius(k, 1j)
    d = hdist(p, moebius(x, p))
    lhs = np.trace(g @ np.linalg.inv(h))
    rhs = 2 + 2 * np.sin(a) ** 2 * (np.cosh(d) - 1)
    if abs(lhs - rhs) > TOL * max(1, abs(rhs)) or (d > 1e-6 and rhs <= 2):
        bad += 1
print(f"T1 elliptic formula: exceptions {bad}/2000")

# T2
bad = 0
for _ in range(2000):
    s, t = rng.normal(size=2)
    u = np.array([[1, s], [0, 1]]); v = np.array([[1, 0], [t, 1]])
    m = max(abs(np.trace(u @ v)), abs(np.trace(u @ np.linalg.inv(v))))
    if abs(m - (2 + abs(s * t))) > TOL or m <= 2:
        bad += 1
print(f"T2 parabolic: exceptions {bad}/2000")

# T3
import itertools
ok = 0
for _ in range(500):
    gens = []
    for _ in range(2):
        a = rng.uniform(0.05, np.pi - 0.05); k = rand_sl2()
        gg = k @ rot(a) @ np.linalg.inv(k)
        gens += [gg, np.linalg.inv(gg)]
    found = False
    for L in range(1, 5):
        for w in itertools.product(range(4), repeat=L):
            m = np.eye(2)
            for i in w:
                m = m @ gens[i]
            if abs(np.trace(m)) > 2 + 1e-9:
                found = True; break
        if found: break
    ok += found
print(f"T3 random elliptic pairs with a hyperbolic word (len<=4): {ok}/500")

# T4
def antilinear_space(mats):
    n = mats[0].shape[0]
    rows = []
    # condition rho(g) M - M conj(rho(g)) = 0, linear in M (complex)
    for g in mats:
        A = np.kron(g, np.eye(n)) - np.kron(np.eye(n), np.conj(g).T)
        rows.append(A)
    A = np.vstack(rows)
    u, s, vh = np.linalg.svd(A)
    null = vh[np.sum(s > 1e-9):].conj()
    return [v.reshape(n, n) for v in null]

w = np.exp(2j * np.pi / 3)
S3 = [np.array([[w, 0], [0, w.conjugate()]]), np.array([[0, 1], [1, 0]], dtype=complex)]
Q8 = [np.array([[1j, 0], [0, -1j]]), np.array([[0, 1], [-1, 0]], dtype=complex)]
Z3 = [np.array([[w]])]
for name, gens in [("S3 std", S3), ("Q8", Q8), ("Z/3 omega", Z3)]:
    sp = antilinear_space(gens)
    if not sp:
        print(f"T4 {name}: no equivariant antilinear J (complex type)")
        continue
    M = sp[0]
    JJ = M @ M.conj()
    c = JJ[0, 0]
    scalar = np.allclose(JJ, c * np.eye(M.shape[0]), atol=1e-9)
    print(f"T4 {name}: dim{{J}}={len(sp)}, J^2 scalar={scalar}, c={c.real:+.4f} (imag {abs(c.imag):.1e})")

# T5
def primes(n):
    s = np.ones(n, bool); s[:2] = False
    for i in range(2, int(n ** .5) + 1):
        if s[i]: s[i*i::i] = False
    return [int(p) for p in np.nonzero(s)[0]]

def a_l(coef, l):
    # y^2 + y = x^3 + A x + B  ->  #E(F_l) - affine: count via Legendre of 1+4f
    A, B = coef
    xs = np.arange(l)
    f = (xs ** 3 + A * xs + B) % l
    disc = (1 + 4 * f) % l
    leg = np.zeros(l, int)
    sq = np.zeros(l, bool); sq[(xs * xs) % l] = True
    leg[sq] = 1; leg[~sq] = -1; leg[0] = 0
    return -int(np.sum(leg[disc]))

for name, coef, N in [("5077a1", (-7, 6), 5077), ("37a1", (-1, 0), 37)]:
    ex = 0; cnt = 0; mx = 0
    for l in primes(3000):
        if l == 2 or N % l == 0:
            continue
        a = a_l(coef, l); cnt += 1
        r = abs(a) / np.sqrt(l); mx = max(mx, r)
        if r >= 2: ex += 1
    print(f"T5 {name}: good odd primes {cnt}, exceptions {ex}, max |a_l|/sqrt(l) = {mx:.4f}")
