"""Y-01 stage 3b: try to break candidate forcing sets (found at n <= 3, q = 3) in bigger (n, q).
Random model finder: beta of the required type, A random (isometry if required, by products of random
reflections/transvections), N ranging over the linear space cut out by the linear atoms, U over subspaces of ker N.
Usage: python3 c12b_verify.py q n trials
"""
import sys, itertools
import numpy as np
import sympy
import gf
from c12_carriers import NAMES, poly_info

SETS_TXT = """adjm adjp
comm twist
comm Areg
twist Areg
twist Npoly
Areg Npoly
Ass Npoly
adjm Uker Unondeg
adjp Uker Unondeg
sym adjm Unondeg Upos
Aisom Uker Unondeg Npoly
adjm twist Aisom Unondeg Upos
adjp twist Aisom Unondeg Upos
adjp Areg Aisom Ufix Upos
adjp Aisom Uker Ufix Npoly
sym adjm Areg Aisom Ufix Upos
sym Aisom Unondeg Ufix Upos Npoly
adjp Aisom Unondeg Ufix Upos Npoly
sym adjm
alt adjp
adjm aniso
adjp aniso
alt twist Aisom
adjm twist Aisom
adjp twist Aisom
alt Uker Unondeg
alt Unondeg Upos
adjm Unondeg Upos
adjp Unondeg Upos
sym Aisom Npoly
adjp Aisom Npoly
aniso Aisom Npoly
adjm Areg Aisom Asplit
Aisom Unondeg Upos Npoly
adjm Areg Aisom Ufix Upos"""


def rand_form(n, q, kind, rng):
    while True:
        M = rng.integers(0, q, size=(n, n))
        if kind == 'sym':
            B = (np.triu(M) + np.triu(M, 1).T) % q
        elif kind == 'alt':
            B = (np.triu(M, 1) - np.triu(M, 1).T) % q
        else:
            B = M % q
        if gf.det(B, q):
            return B


def rand_isometry(B, q, rng, steps=12):
    n = B.shape[0]
    g = np.eye(n, dtype=np.int64)
    sym = not ((B - B.T) % q).any()
    alt = not ((B + B.T) % q).any()
    for _ in range(steps):
        v = rng.integers(0, q, size=n)
        if sym:
            bv = int(v @ B @ v) % q
            if bv == 0:
                continue
            inv = pow(bv, q - 2, q)
            # r_v(x) = x - 2 B(x,v)/B(v,v) v
            r = (np.eye(n, dtype=np.int64) - 2 * inv * np.outer(v, v @ B.T)) % q
            # careful: B(x,v) = x^T B v -> row vector (B v)^T
            r = (np.eye(n, dtype=np.int64) - 2 * inv * np.outer(v, (B @ v))) % q
        elif alt:
            a = int(rng.integers(1, q))
            # transvection x -> x + a B(x,v) v  ; B(x,v) = x^T B v
            r = (np.eye(n, dtype=np.int64) + a * np.outer(v, (B @ v))) % q
        else:
            return None
        g = (g @ r) % q
    assert not ((g.T @ B @ g - B) % q).any()
    return g


def features_A(A, q):
    n = A.shape[0]
    cp = tuple(gf.berkowitz(A, q))
    sq, sp, radc = poly_info(cp, q)
    R = np.zeros((n, n), dtype=np.int64); Pw = np.eye(n, dtype=np.int64)
    for a in radc:
        R = (R + a * Pw) % q; Pw = (Pw @ A) % q
    return {'Areg': sq, 'Ass': not R.any(), 'Asplit': sp}


def linear_N_space(B, A, q, atoms, c):
    n = B.shape[0]
    rows = []
    def add(fn):
        for i in range(n):
            for j in range(n):
                r = np.zeros(n * n, dtype=np.int64)
                for k in range(n):
                    for l in range(n):
                        E = np.zeros((n, n), dtype=np.int64); E[k, l] = 1
                        r[k * n + l] = fn(E)[i, j] % q
                rows.append(r)
    if 'adjm' in atoms:
        add(lambda E: E.T @ B + B @ E)
    if 'adjp' in atoms:
        add(lambda E: E.T @ B - B @ E)
    if 'comm' in atoms:
        add(lambda E: A @ E - E @ A)
    if 'twist' in atoms:
        add(lambda E: A @ E - c * E @ A)
    basis = gf.nullspace(np.array(rows), q) if rows else np.eye(n * n, dtype=np.int64)
    if 'Npoly' in atoms:
        pw = [np.eye(n, dtype=np.int64)]
        for _ in range(n - 1):
            pw.append((pw[-1] @ A) % q)
        P = np.array([x.reshape(-1) for x in pw])
        # intersect span(basis) with span(P)
        M = np.vstack([basis, P]).T  # columns
        ns = gf.nullspace(M, q)
        vecs = [(ns_row[:basis.shape[0]] @ basis) % q for ns_row in ns]
        basis = gf.rowspace(np.array(vecs), q) if vecs else np.zeros((0, n * n), dtype=np.int64)
    return basis


def check_model(B, A, N, q, atoms, c):
    n = B.shape[0]
    if not N.any() or gf.mat_pow(N, n, q).any():
        return None
    kerN = gf.nullspace(N, q)
    kd = kerN.shape[0]
    needU = [a for a in atoms if a in ('Uker', 'Unondeg', 'Ufix', 'Upos')]
    cands = [np.zeros((0, n), dtype=np.int64)]
    for d in range(1, kd + 1):
        for C in gf.all_subspaces(kd, d, q):
            cands.append((C @ kerN) % q)
    for U in cands:
        ok = True
        if 'Uker' in atoms and U.shape[0] != kd: ok = False
        if ok and 'Upos' in atoms and U.shape[0] == 0: ok = False
        if ok and 'Unondeg' in atoms and U.shape[0] and gf.rank((U @ B @ U.T) % q, q) != U.shape[0]: ok = False
        if ok and 'Ufix' in atoms and U.shape[0] and ((A @ U.T - U.T) % q).any(): ok = False
        if ok:
            return U
    return None


def main():
    q = int(sys.argv[1]); n = int(sys.argv[2]); trials = int(sys.argv[3])
    c = 2
    rng = np.random.default_rng(5 + q * 10 + n)
    vecs = np.array(list(itertools.product(range(q), repeat=n)), dtype=np.int64)[1:]
    for line in SETS_TXT.strip().splitlines():
        atoms = set(line.split())
        kinds = ['sym'] if 'sym' in atoms else ['alt'] if 'alt' in atoms else ['sym', 'alt', 'gen']
        found = None
        for t in range(trials):
            kind = kinds[t % len(kinds)]
            if kind == 'alt' and n % 2:
                continue
            B = rand_form(n, q, kind, rng)
            if 'aniso' in atoms and not np.all(np.einsum('ij,jk,ik->i', vecs, B, vecs) % q):
                continue
            if 'Aisom' in atoms:
                A = rand_isometry(B, q, rng, steps=int(rng.integers(1, 2 * n + 2)))
                if A is None:
                    continue
            else:
                # sometimes diagonal-ish / structured A to hit Areg etc.
                if t % 3 == 0:
                    D = np.diag(rng.integers(1, q, size=n)); P = rng.integers(0, q, size=(n, n))
                    if not gf.det(P, q):
                        continue
                    Pinv = gf.nullspace(np.zeros((0, 0)), q) if False else None
                    A = (P @ D) % q  # not conjugate, just random
                    A = D
                else:
                    A = rng.integers(0, q, size=(n, n)) % q
                if not gf.det(A, q):
                    continue
            fa = features_A(A, q)
            if any(a in atoms and not fa[a] for a in ('Areg', 'Ass', 'Asplit')):
                continue
            L = linear_N_space(B, A, q, atoms, c)
            if L.shape[0] == 0:
                continue
            it = itertools.product(range(q), repeat=L.shape[0]) if q ** L.shape[0] <= 4000 else \
                (rng.integers(0, q, size=L.shape[0]) for _ in range(4000))
            for co in it:
                N = (np.array(co) @ L % q).reshape(n, n)
                U = check_model(B, A, N, q, atoms, c)
                if U is not None:
                    found = (B, A, N, U)
                    break
            if found:
                break
        status = 'BROKEN (model with N != 0)' if found else f'no model found in {trials} trials'
        print(f'q={q} n={n} {{{", ".join(sorted(atoms, key=NAMES.index))}}}: {status}', flush=True)
        if found:
            B, A, N, U = found
            print('    beta=', B.tolist(), 'A=', A.tolist(), 'N=', N.tolist(), 'U=', U.tolist())


if __name__ == '__main__':
    main()
