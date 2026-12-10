"""Y-01 claims on isometry groups over F_q (q odd prime), full enumeration.
 P37-6 : g in O(n):  (-1)^{dim ker(g-1)} = (-1)^n det g                       (principle 37 (6))
 OB    : g in O(n):  dim ker(g-1) == ord_{t=1} det(1-tg)  (mod 2)              (principle 18, S-78 lemma OB)
 P18o  : g in O(n):  Jordan blocks of eigenvalue +-1 of even size come in pairs (principle 18 main text, orthogonal reading)
 P18s  : g in Sp(n): same statement (principle 18 text says only "nondegenerate form")
 P38-3 : unipotent g in O(n) with n <= 2 is 1; nilpotent N in o(n), n <= 2, is 0 (principle 38 (3) note)
 P37-cd: codim of {g in SO(n): mult of eigenvalue 1 >= k} is k(k-1)/2 (k = n mod 2): point counts.
Usage: python3 c9_orth.py q n kind   kind in {o1, o2, sp}
"""
import sys, itertools, math
import numpy as np
import gf


def form(n, q, kind):
    if kind == 'sp':
        B = np.zeros((n, n), dtype=np.int64)
        for i in range(0, n, 2):
            B[i, i + 1] = 1; B[i + 1, i] = q - 1
        return B
    B = np.eye(n, dtype=np.int64)
    if kind == 'o2':
        B[-1, -1] = next(a for a in range(2, q) if pow(a, (q - 1) // 2, q) == q - 1)
    return B


def enumerate_isometries(B, q):
    n = B.shape[0]
    V = np.array(list(itertools.product(range(q), repeat=n)), dtype=np.int64)  # all vectors
    BV = (V @ B) % q  # row i: v_i^T B
    norms = np.einsum('ij,ij->i', BV, V) % q

    def rec(cols):
        j = len(cols)
        if j == n:
            yield np.array(cols, dtype=np.int64).T
            return
        mask = norms == B[j, j] % q
        for i, c in enumerate(cols):
            mask &= (BV @ c) % q == B[j, i] % q  # v^T B c == B[j,i]  (column j vs column i)
        for v in V[mask]:
            yield from rec(cols + [v])
    yield from rec([])


def jordan_sizes(g, lam, q):
    n = g.shape[0]
    M = (g - lam * np.eye(n, dtype=np.int64)) % q
    r = [n]
    P = np.eye(n, dtype=np.int64)
    for k in range(1, n + 1):
        P = (P @ M) % q
        r.append(gf.rank(P, q))
    # number of blocks of size >= k is r[k-1]-r[k]
    ge = [r[k - 1] - r[k] for k in range(1, n + 1)] + [0]
    return {k: ge[k - 1] - ge[k] for k in range(1, n + 1) if ge[k - 1] - ge[k]}


def main():
    q = int(sys.argv[1]); n = int(sys.argv[2]); kind = sys.argv[3]
    B = form(n, q, kind)
    bad = {'P37-6': 0, 'OB': 0, 'P18': 0, 'P38-3': 0}
    cnt = 0
    cd = {}
    ex = []
    for g in enumerate_isometries(B, q):
        cnt += 1
        I = np.eye(n, dtype=np.int64)
        dk = n - gf.rank((g - I) % q, q)
        dg = gf.det(g, q)
        dsign = 1 if dg == 1 else -1
        cp = gf.berkowitz(g, q)  # det(tI - g), low->high
        # algebraic multiplicity of 1: divide by (t-1) repeatedly
        c = list(cp); am = 0
        while True:
            # evaluate at 1
            if sum(c) % q:
                break
            # synthetic division by (t-1)
            new = [0] * (len(c) - 1); acc = 0
            for i in range(len(c) - 1, 0, -1):
                acc = (acc + c[i]) % q
                new[i - 1] = acc
            c = new; am += 1
        if kind != 'sp':
            if (-1) ** dk != (-1) ** n * dsign:
                bad['P37-6'] += 1
            if (dk - am) % 2:
                bad['OB'] += 1
                if len(ex) < 3:
                    ex.append(('OB', g.tolist(), dk, am))
            if dg == 1:
                key = (dk, am)
                cd[key] = cd.get(key, 0) + 1
        viol = False
        for lam in (1, q - 1):
            js = jordan_sizes(g, lam, q)
            for s, mult in js.items():
                if s % 2 == 0 and mult % 2:
                    viol = True
        if viol:
            bad['P18'] += 1
            if len(ex) < 6 and kind == 'sp':
                ex.append(('P18', g.tolist(), jordan_sizes(g, 1, q)))
        if n <= 2 and dk < n and am == n and kind != 'sp':
            bad['P38-3'] += 1  # unipotent but not identity
            ex.append(('P38-3', g.tolist()))
    print(f'q={q} n={n} kind={kind} |G|={cnt}')
    print('BAD', bad)
    for e in ex:
        print('  example', e)
    if cd:
        tot = sum(cd.values())
        for k in range(n + 1):
            geo = sum(v for (a, b), v in cd.items() if a >= k)
            alg = sum(v for (a, b), v in cd.items() if b >= k)
            print(f'  SO: k={k} #(dimker>=k)={geo} frac={geo/tot:.5f}  #(algmult>=k)={alg} frac={alg/tot:.5f}  q^-k(k-1)/2={q**(-k*(k-1)/2):.5f}')


if __name__ == '__main__':
    main()
