"""Y-01 stage 3: finite shadow of principle 38 (1) 'the 7 types + L exhaust the known mechanisms forcing
semisimplicity'. Machine search for axiom sets that force a nilpotent N to vanish.
Objects on V = F_q^n: nilpotent N (Jordan normal form), nondegenerate bilinear beta, invertible A, subspace U.
Atoms (bits):
 0 sym      beta symmetric
 1 alt      beta alternating
 2 adjm     beta(Nx,y) = -beta(x,Ny)
 3 adjp     beta(Nx,y) = +beta(x,Ny)
 4 aniso    beta(x,x) != 0 for all x != 0
 5 comm     AN = NA
 6 twist    AN = c NA  (c a fixed element != 0,1)
 7 Areg     charpoly(A) squarefree (distinct eigenvalues over F-bar)
 8 Ass      A semisimple (minimal polynomial squarefree)
 9 Aisom    A^T beta A = beta
 10 Asplit  all eigenvalues of A in F_q
 11 Uker    U = ker N
 12 Unondeg beta|U nondegenerate
 13 Ufix    A u = u for u in U
 14 Upos    dim U >= 1
 15 Npoly   N in F[A]
A set S is FORCING (in the searched range) if some model with N = 0 satisfies S and no model with N != 0 does.
Output: minimal forcing sets.
Usage: python3 c12_carriers.py q n
"""
import sys, itertools, functools
import numpy as np
import sympy
import gf

NAMES = ['sym', 'alt', 'adjm', 'adjp', 'aniso', 'comm', 'twist', 'Areg', 'Ass', 'Aisom', 'Asplit',
         'Uker', 'Unondeg', 'Ufix', 'Upos', 'Npoly']
NB = len(NAMES)
x = sympy.symbols('x')


def partitions(n, maxp=None):
    if maxp is None:
        maxp = n
    if n == 0:
        yield []
        return
    for k in range(min(n, maxp), 0, -1):
        for rest in partitions(n - k, k):
            yield [k] + rest


def jordan_nilp(part):
    n = sum(part)
    N = np.zeros((n, n), dtype=np.int64)
    i = 0
    for k in part:
        for j in range(k - 1):
            N[i + j, i + j + 1] = 1
        i += k
    return N


@functools.lru_cache(maxsize=None)
def poly_info(cp, q):
    P = sympy.Poly(list(reversed(cp)), x, modulus=q)
    _, facs = P.factor_list()
    sqfree = all(e == 1 for _, e in facs)
    split = all(f.degree() == 1 for f, _ in facs)
    rad = sympy.Poly(1, x, modulus=q)
    for f, _ in facs:
        rad = rad * f
    radc = tuple(int(a) % q for a in reversed(rad.all_coeffs()))
    return sqfree, split, radc


def main():
    q = int(sys.argv[1]); n = int(sys.argv[2])
    c = 2 if q > 3 else 2  # fixed twist character value (!= 0, 1)
    I = np.eye(n, dtype=np.int64)
    # all invertible A
    allM = np.array(list(itertools.product(range(q), repeat=n * n)), dtype=np.int64).reshape(-1, n, n)
    dets = np.array([gf.det(M, q) for M in allM])
    GL = allM[dets != 0]
    # A-only features
    Afeat = np.zeros(len(GL), dtype=np.int64)
    for i, A in enumerate(GL):
        cp = tuple(gf.berkowitz(A, q))
        sq, sp, radc = poly_info(cp, q)
        f = 0
        if sq:
            f |= 1 << 7
        # semisimple: radical of charpoly kills A
        R = np.zeros((n, n), dtype=np.int64); Pw = I.copy()
        for a in radc:
            R = (R + a * Pw) % q; Pw = (Pw @ A) % q
        if not R.any():
            f |= 1 << 8
        if sp:
            f |= 1 << 10
        Afeat[i] = f
    # F[A] span basis per A, for Npoly
    # all forms beta (nondegenerate)
    forms = allM[dets != 0]
    realized = {0: set(), 1: set()}  # key: N!=0 ?
    vecs = np.array(list(itertools.product(range(q), repeat=n)), dtype=np.int64)[1:]
    for part in partitions(n):
        N = jordan_nilp(part)
        Nz = int(N.any())
        kerN = gf.nullspace(N, q)
        # subspaces U of ker N
        kd = kerN.shape[0]
        Us = [np.zeros((0, n), dtype=np.int64)]
        for d in range(1, kd + 1):
            for C in gf.all_subspaces(kd, d, q):
                Us.append((C @ kerN) % q)
        # A-N features
        AN = np.einsum('kij,jl->kil', GL, N) % q
        NA = np.einsum('ij,kjl->kil', N, GL) % q
        comm = ~((AN - NA) % q).reshape(len(GL), -1).any(1)
        twist = ~((AN - c * NA) % q).reshape(len(GL), -1).any(1)
        Npoly = np.zeros(len(GL), dtype=bool)
        for i, A in enumerate(GL):
            if not comm[i]:
                continue
            pw = [I]
            for _ in range(n - 1):
                pw.append((pw[-1] @ A) % q)
            Mx = np.array([P.reshape(-1) for P in pw]).T  # n^2 x n
            Npoly[i] = gf.rank(np.hstack([Mx, N.reshape(-1, 1)]), q) == gf.rank(Mx, q)
        AF = Afeat | (comm.astype(np.int64) << 5) | (twist.astype(np.int64) << 6) | (Npoly.astype(np.int64) << 15)
        for B in forms:
            f = 0
            if not ((B - B.T) % q).any():
                f |= 1
            if not ((B + B.T) % q).any():
                f |= 2
            NtB = (N.T @ B) % q; BN = (B @ N) % q
            if not ((NtB + BN) % q).any():
                f |= 4
            if not ((NtB - BN) % q).any():
                f |= 8
            if np.all(np.einsum('ij,jk,ik->i', vecs, B, vecs) % q != 0):
                f |= 16
            iso = ~((np.einsum('kji,jl,klm->kim', GL, B, GL) - B) % q).reshape(len(GL), -1).any(1)
            # U features
            Uf = []
            for U in Us:
                g = 0
                if U.shape[0] == kd:
                    g |= 1 << 11
                if U.shape[0] == 0 or gf.rank((U @ B @ U.T) % q, q) == U.shape[0]:
                    g |= 1 << 12
                if U.shape[0] >= 1:
                    g |= 1 << 14
                Uf.append((U, g))
            for Ui, (U, g) in enumerate(Uf):
                if U.shape[0]:
                    UA = np.einsum('kij,mj->kmi', GL, U) % q  # A u for each u (rows)
                    ufix = ~((UA - U[None]) % q).reshape(len(GL), -1).any(1)
                else:
                    ufix = np.ones(len(GL), dtype=bool)
                full = AF | (iso.astype(np.int64) << 9) | (ufix.astype(np.int64) << 13) | f | g
                realized[Nz].update(np.unique(full).tolist())
        print('partition', part, 'done', len(realized[0]), len(realized[1]), flush=True)
    R0 = np.array(sorted(realized[0]), dtype=np.int64)
    R1 = np.array(sorted(realized[1]), dtype=np.int64)
    forcing = []
    for S in range(1 << NB):
        if not np.any((R0 & S) == S):
            continue  # no model at all (even with N=0)
        if np.any((R1 & S) == S):
            continue
        forcing.append(S)
    minimal = [S for S in forcing if not any((T != S) and (T & S) == T for T in forcing)]
    print(f'q={q} n={n} models: N=0 feature-classes {len(R0)}, N!=0 feature-classes {len(R1)}; forcing sets {len(forcing)}; minimal {len(minimal)}')
    for S in sorted(minimal, key=lambda s: (bin(s).count('1'), s)):
        print('  MINIMAL', '{' + ', '.join(NAMES[i] for i in range(NB) if S >> i & 1) + '}')


if __name__ == '__main__':
    main()
