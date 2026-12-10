"""B-76: unipotent class weights in finite orthogonal groups O(a, F_q), q odd.
For Haar g in O(n,q), n -> infinity, V = V_1 (+) V_1^perp (V_1 = generalized 1-eigenspace, nondegenerate),
P(alg = a, form eps, unipotent part of Jordan type lam) = c_inf * #{u in Unip O(W_eps) of type lam} / |O(W_eps)|
(c_inf = limiting prob. that the complement has no eigenvalue 1; independent of a, lam).
So the conditional laws given geom = r (number of Jordan blocks) or alg = a only need
w(lam) = sum_eps #U_lam(O_a^eps) / |O_a^eps|.
Usage: python3 b76_weights.py q amax
"""
import sys, itertools, json
from fractions import Fraction
import numpy as np
sys.path.insert(0, '.')
import gf

def form(n, q, kind):
    B = np.eye(n, dtype=np.int64)
    if kind == 'o2':
        B[-1, -1] = next(a for a in range(2, q) if pow(a, (q - 1) // 2, q) == q - 1)
    return B

def enumerate_isometries(B, q):
    n = B.shape[0]
    V = np.array(list(itertools.product(range(q), repeat=n)), dtype=np.int64)
    BV = (V @ B) % q
    norms = np.einsum('ij,ij->i', BV, V) % q
    def rec(cols):
        j = len(cols)
        if j == n:
            yield np.array(cols, dtype=np.int64).T
            return
        mask = norms == B[j, j] % q
        for i, c in enumerate(cols):
            mask &= (BV @ c) % q == B[j, i] % q
        for v in V[mask]:
            yield from rec(cols + [v])
    yield from rec([])

def jordan_type_unipotent(g, q):
    n = g.shape[0]
    M = (g - np.eye(n, dtype=np.int64)) % q
    r = [n]; P = np.eye(n, dtype=np.int64)
    for k in range(1, n + 1):
        P = (P @ M) % q
        r.append(gf.rank(P, q))
    if r[n] != 0:
        return None  # not unipotent
    ge = [r[k - 1] - r[k] for k in range(1, n + 1)] + [0]
    lam = []
    for k in range(n, 0, -1):
        lam += [k] * (ge[k - 1] - ge[k])
    return tuple(lam)

def main():
    q = int(sys.argv[1]); amax = int(sys.argv[2])
    W = {}  # lam -> Fraction weight
    order = {}
    for a in range(1, amax + 1):
        for kind in ('o1', 'o2'):
            B = form(a, q, kind)
            cnt = {}; tot = 0
            for g in enumerate_isometries(B, q):
                tot += 1
                lam = jordan_type_unipotent(g, q)
                if lam is not None:
                    cnt[lam] = cnt.get(lam, 0) + 1
            order[(a, kind)] = tot
            for lam, c in cnt.items():
                W[lam] = W.get(lam, Fraction(0)) + Fraction(c, tot)
            print(f"a={a} {kind} |O|={tot} unipotents={sum(cnt.values())} types={dict(sorted(cnt.items()))}", flush=True)
    print("weights w(lam) = sum_eps #U_lam/|O|:")
    for lam in sorted(W, key=lambda l: (sum(l), l)):
        print(lam, W[lam], float(W[lam]))
    # algebraic conditioning: P(semisimple | alg = a)
    print("\nalgebraic conditioning  P(lam = 1^a | alg = a):")
    for a in range(1, amax + 1):
        tot = sum(w for l, w in W.items() if sum(l) == a)
        ss = W.get(tuple([1] * a), 0)
        print(f"a={a}: {float(ss/tot):.6g}   q^-(a(a-1)/2-floor(a/2)) = {q**-(a*(a-1)//2 - a//2):.6g}")
    print("\ngeometric conditioning  P(alg > r | geom = r), from types with r parts and |lam| <= amax:")
    for r in range(1, amax + 1):
        lams = [l for l in W if len(l) == r]
        tot = sum(W[l] for l in lams); ss = W.get(tuple([1] * r), 0)
        if tot:
            detail = {l: float(W[l] / ss) for l in sorted(lams, key=lambda l: (sum(l), l)) if l != tuple([1]*r)}
            print(f"r={r}: P(alg>r | geom=r) >= {float(1 - ss/tot):.6g} (truncated at |lam|<={amax}); ratios w(lam)/w(1^r) = {detail}; 1/q = {1/q:.4g}")

main()
