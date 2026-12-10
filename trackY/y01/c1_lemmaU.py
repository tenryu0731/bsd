"""Y-01 claim C1/C2: H-39 Lemma U (a),(b) -- exhaustive over small F_p.
beta: nondegenerate eps'-symmetric form with Gram matrix B; N with N^T B = eps B N
(i.e. beta(Nx,y) = eps beta(x,Ny)).
(a) primary components V_f, V_g with g !~ f^eps are beta-orthogonal.
(b) f !~ f^eps => V_f totally isotropic and V_f + V_{f^eps} nondegenerate.
Usage: python3 c1_lemmaU.py p nmax [random_samples_for_bigger_n]
"""
import sys, itertools, functools
import numpy as np
import sympy
import gf

x = sympy.symbols('x')


@functools.lru_cache(maxsize=None)
def factor_cp(cp, p):
    P = sympy.Poly(list(reversed(cp)), x, modulus=p)
    _, facs = P.factor_list()
    out = []
    for f, e in facs:
        c = [int(a) % p for a in reversed(f.all_coeffs())]  # low->high, monic
        out.append((tuple(c), e))
    return tuple(out)


def monic(c, p):
    c = gf.poly_trim(c)
    inv = pow(c[-1], p - 2, p)
    return tuple((a * inv) % p for a in c)


def f_eps(f, eps, p):
    # f(eps x)
    return monic([(a * (eps ** i)) % p for i, a in enumerate(f)], p)


def poly_at_matrix(f, N, p):
    n = N.shape[0]
    R = np.zeros((n, n), dtype=np.int64)
    Pw = np.eye(n, dtype=np.int64)
    for a in f:
        R = (R + a * Pw) % p
        Pw = (Pw @ N) % p
    return R


def forms(n, p, epsp):
    """Representatives of nondegenerate eps'-symmetric forms up to equivalence."""
    out = []
    if epsp == 1:
        # diag(1,...,1,d) with d = 1 or a non-square
        nonsq = next(a for a in range(2, p) if pow(a, (p - 1) // 2, p) == p - 1)
        for d in (1, nonsq):
            B = np.eye(n, dtype=np.int64)
            B[-1, -1] = d
            out.append(B)
    else:
        if n % 2:
            return []
        B = np.zeros((n, n), dtype=np.int64)
        for i in range(0, n, 2):
            B[i, i + 1] = 1
            B[i + 1, i] = p - 1
        out.append(B)
    return out


def adjoint_space(B, eps, p):
    """Basis of {N : N^T B - eps B N = 0} as list of n x n matrices."""
    n = B.shape[0]
    rows = []
    for i in range(n):
        for j in range(n):
            # entry (i,j) of N^T B - eps B N = sum_k N[k,i] B[k,j] - eps B[i,k] N[k,j]
            r = np.zeros(n * n, dtype=np.int64)
            for k in range(n):
                r[k * n + i] += B[k, j]
                r[k * n + j] -= eps * B[i, k]
            rows.append(r % p)
    ns = gf.nullspace(np.array(rows), p)
    return [v.reshape(n, n) for v in ns]


def check(N, B, eps, p, stats):
    n = N.shape[0]
    cp = tuple(gf.berkowitz(N, p))
    facs = factor_cp(cp, p)
    comps = {}
    for f, e in facs:
        M = gf.mat_pow(poly_at_matrix(f, N, p), n, p)
        comps[f] = gf.nullspace(M, p)
    bad = []
    for f in comps:
        for g in comps:
            fe = f_eps(f, eps, p)
            if g == fe:
                continue
            Vf, Vg = comps[f], comps[g]
            if np.any((Vf @ B @ Vg.T) % p):
                bad.append(('a', f, g))
        fe = f_eps(f, eps, p)
        if fe != f:
            Vf = comps[f]
            if np.any((Vf @ B @ Vf.T) % p):
                bad.append(('b-iso', f))
            if fe in comps:
                W = np.vstack([Vf, comps[fe]])
                G = (W @ B @ W.T) % p
                if gf.rank(G, p) != W.shape[0]:
                    bad.append(('b-hyp', f))
            else:
                bad.append(('b-missing-partner', f))
            stats['pairs'] += 1
    stats['N'] += 1
    return bad


def main():
    p = int(sys.argv[1]); nmax = int(sys.argv[2])
    nrand = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    rng = np.random.default_rng(20261209)
    total_bad = 0
    for n in range(1, nmax + 1):
        for epsp in (1, -1):
            for B in forms(n, p, epsp):
                for eps in (1, -1):
                    basis = adjoint_space(B, eps, p)
                    d = len(basis)
                    stats = {'N': 0, 'pairs': 0}
                    nb = 0
                    if p ** d <= 200000:
                        it = itertools.product(range(p), repeat=d)
                        mode = 'all'
                    else:
                        it = (rng.integers(0, p, size=d) for _ in range(nrand))
                        mode = f'rand{nrand}'
                    for coeffs in it:
                        N = np.zeros((n, n), dtype=np.int64)
                        for c, Bm in zip(coeffs, basis):
                            N = (N + int(c) * Bm) % p
                        bad = check(N, B, eps, p, stats)
                        if bad:
                            nb += 1
                            if nb <= 3:
                                print('  COUNTEREXAMPLE', bad, 'N=', N.tolist(), 'B=', B.tolist())
                    total_bad += nb
                    print(f"p={p} n={n} eps'={epsp:+d} det(B)={gf.det(B,p)} eps={eps:+d} dim={d} mode={mode} "
                          f"N={stats['N']} unpaired_factors={stats['pairs']} bad={nb}", flush=True)
    print('TOTAL_BAD', total_bad)


if __name__ == '__main__':
    main()
