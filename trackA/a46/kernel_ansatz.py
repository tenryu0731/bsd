"""A-46 (A492): systematic search for r x r matrices M = Phi(X), Phi Q-linear in the coordinates,
with a prescribed LINEAR kernel vector K(X) on V = {X : rank(X - X^T) <= 2}:
    Phi(X) K(X) = Z p(A)   (p(A) = the 4x4 sub-Pfaffians of A = X - X^T, Z constant),
which is linear in the unknowns (Phi, Z).  Coordinates: a_ij = X_ij - X_ji (i<j) and
h_ij = (X_ij + X_ji)/2 (i<=j), an invertible Q-linear change of the x_ij.
For a random member with Z != 0 we test det != 0 off V and compression over Q-bar
(Groebner basis [1] on all charts w_i = 1, v_j = 1).

Predictions (05:50Z, before the first run):
 (K1) K = A q: every solution is T_Y(A) + N_C(Aq) + lambda(A) q^T + lambda'(H) q^T (Z != 0 part
      of dimension 25 = all Z), and the compression locus over Q-bar is a curve.  80%.
 (K2) K = A q + H g (mixed): solutions with Z != 0 exist and a random one has NO compression
      over Q-bar (geometric counterexample to the square MCC_G(5) for X).  45%.
"""
import itertools, random, sys
import sympy as sp
import cypari2
pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)

def setup(r):
    a = {(i, j): sp.Symbol(f'a{i+1}{j+1}') for i in range(r) for j in range(i + 1, r)}
    h = {(i, j): sp.Symbol(f'h{i+1}{j+1}') for i in range(r) for j in range(i, r)}
    A = sp.zeros(r, r); H = sp.zeros(r, r)
    for (i, j), s in a.items(): A[i, j] = s; A[j, i] = -s
    for (i, j), s in h.items(): H[i, j] = s; H[j, i] = s
    coords = list(a.values()) + list(h.values())
    return A, H, coords

def pfaff4(A, idx):
    i, j, k, l = idx
    return A[i, j] * A[k, l] - A[i, k] * A[j, l] + A[i, l] * A[j, k]

def pfvec(A, r):
    return [pfaff4(A, [t for t in range(r) if t != s]) for s in range(r)] if r == 5 else \
           [pfaff4(A, list(c)) for c in itertools.combinations(range(r), 4)]

def solve(r, K, A, coords):
    """unknowns: Phi[t][a][b] (coordinate t, row a, col b), Z[a][i]"""
    P = pfvec(A, r)
    nc = len(coords)
    Kc = [[sp.Poly(K[b], *coords).coeff_monomial(coords[s]) for s in range(nc)] for b in range(r)]
    Pp = [sp.Poly(sp.expand(p), *coords).as_dict() for p in P]
    unk = [('phi', t, a_, b) for t in range(nc) for a_ in range(r) for b in range(r)] + \
          [('z', a_, i) for a_ in range(r) for i in range(len(P))]
    rows = {}
    def add(key, col, val):
        if val == 0: return
        rows.setdefault(key, {})
        rows[key][col] = rows[key].get(col, 0) + val
    for col, u in enumerate(unk):
        if u[0] == 'phi':
            _, t, a_, b = u
            for s in range(nc):
                c = Kc[b][s]
                if c != 0:
                    mono = tuple(sorted((t, s)))
                    add((a_, mono), col, c)
        else:
            _, a_, i = u
            for mono_exp, c in Pp[i].items():
                mono = tuple(sorted(k for k, e in enumerate(mono_exp) for _ in range(e)))
                add((a_, mono), col, -c)
    keys = list(rows)
    M = pari.matrix(len(keys), len(unk))
    for ri, key in enumerate(keys):
        for col, val in rows[key].items():
            M[ri, col] = int(val) if sp.Integer(val) == val else pari(str(val))
    ker = pari.matker(M)
    return unk, ker

def member(r, unk, ker, coords, rng, zero_only=False):
    n = len(ker)
    coeffs = [rng.randint(-3, 3) for _ in range(n)]
    vec = sum((ker[k] * coeffs[k] for k in range(n)), pari.vector(len(unk)))
    Phi = sp.zeros(r, r); Z = sp.zeros(r, r)
    for col, u in enumerate(unk):
        val = sp.Rational(str(vec[col]))
        if val == 0: continue
        if u[0] == 'phi':
            _, t, a_, b = u
            Phi[a_, b] += val * coords[t]
        else:
            Z[u[1], u[2]] = val
    return Phi, Z

def zpart_dim(unk, ker):
    zcols = [c for c, u in enumerate(unk) if u[0] == 'z']
    Zm = pari.matrix(len(zcols), len(ker))
    for k in range(len(ker)):
        for i, c in enumerate(zcols):
            Zm[i, k] = ker[k][c]
    return pari.matrank(Zm)

def compress_empty(M, coords, r):
    w = sp.symbols(f'w1:{r+1}'); v = sp.symbols(f'v1:{r+1}')
    eqs = []
    for t in coords:
        E = M.applyfunc(lambda e: sp.diff(e, t))
        e = sp.expand((sp.Matrix(w).T * E * sp.Matrix(v))[0, 0])
        if e != 0: eqs.append(e)
    for i in range(r):
        for j in range(r):
            sub = {w[i]: 1, v[j]: 1}
            vars_ = [s for s in w + v if s not in sub]
            G = sp.groebner([sp.expand(e.subs(sub)) for e in eqs], *vars_, order='grevlex')
            if not (len(G.exprs) == 1 and G.exprs[0] == 1):
                return False, (i, j, G.is_zero_dimensional)
    return True, None

if __name__ == '__main__':
    r = int(sys.argv[1]); mode = sys.argv[2]; seed = int(sys.argv[3])
    rng = random.Random(seed)
    A, H, coords = setup(r)
    q = sp.Matrix([rng.randint(-2, 2) for _ in range(r)]); q[0] = 1
    g = sp.Matrix([rng.randint(-2, 2) for _ in range(r)]); g[r - 1] = 1
    if mode == 'Aq':
        K = A * q
    elif mode == 'Aq+Hg':
        K = A * q + H * g
    elif mode == 'rand':   # random linear K in all coordinates
        K = sp.Matrix([sum(rng.randint(-2, 2) * c for c in coords) for _ in range(r)])
    K = K.applyfunc(sp.expand)
    unk, ker = solve(r, K, A, coords)
    print(f'r={r} mode={mode} seed={seed}: solution dim {len(ker)}, Z-part rank {zpart_dim(unk, ker)}', flush=True)
    if zpart_dim(unk, ker) == 0:
        sys.exit()
    for trial in range(2):
        Phi, Z = member(r, unk, ker, coords, rng)
        sub = {c: rng.randint(-5, 5) for c in coords}
        detoff = Phi.subs(sub).det()
        ok, info = compress_empty(Phi, coords, r)
        print(f'  trial {trial}: Z rank {Z.rank()}, det off V = {detoff}, no compression over Qbar: {ok} {info}', flush=True)
