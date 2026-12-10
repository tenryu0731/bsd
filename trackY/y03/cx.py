"""Y-03: small cochain complexes, F_p cohomology, integer homology (SNF), exact cosystolic expansion.
Simplicial 2-complexes given by vertex count and triangle list (edges = all faces of triangles + extra edges)."""
import itertools, numpy as np

def build(nv, tris, extra_edges=()):
    tris = sorted(set(tuple(sorted(t)) for t in tris))
    E = set(tuple(sorted(e)) for e in extra_edges)
    for a,b,c in tris:
        E |= {(a,b),(a,c),(b,c)}
    E = sorted(E); ei = {e:i for i,e in enumerate(E)}
    d0 = np.zeros((len(E), nv), dtype=np.int64)   # coboundary C^0 -> C^1
    for i,(a,b) in enumerate(E):
        d0[i,a] -= 1; d0[i,b] += 1
    d1 = np.zeros((len(tris), len(E)), dtype=np.int64)  # C^1 -> C^2
    for j,(a,b,c) in enumerate(tris):
        d1[j,ei[(b,c)]] += 1; d1[j,ei[(a,c)]] -= 1; d1[j,ei[(a,b)]] += 1
    assert not (d1 @ d0).any()
    return dict(nv=nv, E=E, T=tris, d0=d0, d1=d1)

def rank_mod(M, p):
    M = np.array(M, dtype=np.int64) % p
    r = 0; rows, cols = M.shape
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if M[i,c] % p: piv = i; break
        if piv is None: continue
        M[[r,piv]] = M[[piv,r]]
        inv = pow(int(M[r,c]), p-2, p)
        M[r] = (M[r]*inv) % p
        nz = np.nonzero(M[:,c])[0]
        for i in nz:
            if i != r: M[i] = (M[i] - M[i,c]*M[r]) % p
        r += 1
        if r == rows: break
    return r

def h1_dim(X, p):
    return X['d1'].shape[1] - rank_mod(X['d1'], p) - rank_mod(X['d0'], p)

def snf_diag(M):
    """Smith normal form invariant factors (nonzero) of an integer matrix, python ints."""
    A = [list(map(int,row)) for row in M]
    m = len(A); n = len(A[0]) if m else 0
    diag = []; t = 0
    while t < min(m,n):
        # find nonzero pivot with min abs
        best = None
        for i in range(t,m):
            for j in range(t,n):
                if A[i][j] and (best is None or abs(A[i][j]) < abs(A[best[0]][best[1]])):
                    best = (i,j)
        if best is None: break
        i,j = best
        A[t],A[i] = A[i],A[t]
        for row in A: row[t],row[j] = row[j],row[t]
        while True:
            done = True
            piv = A[t][t]
            for i in range(t+1,m):
                q = A[i][t]//piv
                if q:
                    A[i] = [x - q*y for x,y in zip(A[i],A[t])]
                if A[i][t]:
                    done = False
            for j in range(t+1,n):
                q = A[t][j]//piv
                if q:
                    for row in A: row[j] -= q*row[t]
                if A[t][j]: done = False
            if done: break
            # move smallest nonzero in row/col t to pivot
            cand = [(abs(A[i][t]),i,t) for i in range(t,m) if A[i][t]] + [(abs(A[t][j]),t,j) for j in range(t,n) if A[t][j]]
            _,i,j = min(cand)
            A[t],A[i] = A[i],A[t]
            for row in A: row[t],row[j] = row[j],row[t]
        diag.append(abs(A[t][t])); t += 1
    # fix divisibility chain
    from math import gcd
    changed = True
    while changed:
        changed = False
        for k in range(len(diag)-1):
            a,b = diag[k],diag[k+1]
            g = gcd(a,b)
            if g != a:
                diag[k], diag[k+1] = g, a*b//g; changed = True
    return diag

def integer_homology(X):
    """H_1(X;Z) = Z^{b1} + torsion from SNF of boundary d2 = d1^T; H^1 torsion = tors H_0? ; H^2 torsion = tors H_1."""
    d1 = X['d1']; d0 = X['d0']
    r0 = len(snf_diag(d0.T)) if d0.size else 0
    D = snf_diag(d1.T)   # boundary C_2 -> C_1
    nE = d1.shape[1]
    b1 = nE - r0 - len(D)
    tors = [x for x in D if x > 1]
    return b1, tors

def cosystolic(X, p, max_enum=6e7):
    """Exact: h = min_{f notin Z^1} |df| / dist(f, Z^1) (unnormalized), systole = min |z|, z in Z^1 \\ B^1.
    Enumerate all of C^1 = F_p^{|E|}. Returns dict or None if too large."""
    d1 = X['d1'] % p; d0 = X['d0'] % p
    nE = d1.shape[1]; nT = d1.shape[0]
    N = p**nE
    if N > max_enum: return None
    # pivot rows of d1 to identify class of df
    # class key: df itself encoded base p (nT small) -> use pivot coordinate subset
    M = d1.copy(); rows = []
    # choose rows forming basis of row-space-of-image coordinates: we need coordinates s.t. df -> projection injective on image.
    # image of d1 = column space; choose independent row subset R with rank = rank(d1) : then projection to R injective on image.
    r = rank_mod(d1, p); R = []
    for i in range(nT):
        if rank_mod(d1[R+[i]], p) > len(R): R.append(i)
        if len(R) == r: break
    B = d1[R]   # r x nE
    weights_p = p ** np.arange(r, dtype=np.int64)
    minw = np.full(p**r, 10**6, dtype=np.int64); dfw = np.zeros(p**r, dtype=np.int64)
    # cocycles & coboundaries for systole: z with d1 z = 0
    Bdim = rank_mod(d0, p)
    best_sys = None
    chunk = 1<<20
    pw = p ** np.arange(nE, dtype=np.int64)
    for start in range(0, N, chunk):
        idx = np.arange(start, min(N, start+chunk), dtype=np.int64)
        F = (idx[:,None] // pw[None,:]) % p                 # cochains
        w = (F != 0).sum(1)
        S = (F @ d1.T) % p
        sw = (S != 0).sum(1)
        key = ((F @ B.T) % p) @ weights_p
        np.minimum.at(minw, key, w)
        dfw[key] = sw
        # cocycles (key==0): systole needs z not in B^1 ; test later by membership
        zc = F[key == 0]; zw = w[key == 0]
        if len(zc):
            order = np.argsort(zw)
            for k in order:
                if zw[k] == 0: continue
                if best_sys is not None and zw[k] >= best_sys: break
                # z in B^1 ?  rank of [d0 | z]
                if rank_mod(np.column_stack([d0, zc[k]]), p) > Bdim:
                    best_sys = int(zw[k]); break
    mask = np.zeros(p**r, bool); mask[1:] = True
    ratio = dfw[mask] / minw[mask]
    h = float(ratio.min())
    k = np.argmin(ratio)
    return dict(h=h, h_num=int(dfw[mask][k]), h_den=int(minw[mask][k]), nE=nE, nT=nT,
                h_norm=h*nE/nT, systole=best_sys, rank_d1=r)
