"""B-66: global pseudo-null at a good ordinary P in a g=1 skew (Hida x anticyclotomic) family.
Model: minimal complex [F -> F], F = kappa^n, n = a+b (a = r(E/Q) on Sel+, b = r(E^D/Q) on Sel-),
phi = x*W + y*A (+ optional higher terms respecting tau-symmetry), W = diag(W+,W-) (weight height,
tau-even), A = [[0,C],[-C^T,0]] (anticyclotomic height, tau-odd).  P in Ass(H~2) <=> primitive kernel
vector e of phi vanishes at (0,0).  Extra lines = span of coefficient vectors of e (degree m).
Predictions are in log/B.md B770/B771 (recorded before running)."""
import random, sys
from functools import lru_cache
import sympy as sp

x, y = sp.symbols('x y')

def rand_skew(k, rng, R=5):
    M = sp.zeros(k, k)
    for i in range(k):
        for j in range(i+1, k):
            v = rng.randint(-R, R)
            M[i, j] = v; M[j, i] = -v
    return M

def pfaffian_kernel(M):
    n = M.shape[0]
    ent = {(i, j): sp.Poly(sp.expand(M[i, j]), x, y) for i in range(n) for j in range(n)}
    zero = sp.Poly(0, x, y)
    @lru_cache(maxsize=None)
    def pf(idx):
        if len(idx) == 0:
            return sp.Poly(1, x, y)
        i = idx[0]; tot = zero
        for k in range(1, len(idx)):
            e = ent[(i, idx[k])]
            if e.is_zero: continue
            rest = idx[1:k] + idx[k+1:]
            s = 1 if k % 2 == 1 else -1
            tot = tot + s * e * pf(rest)
        return tot
    full = tuple(range(n))
    v = []
    for i in range(n):
        idx = full[:i] + full[i+1:]
        v.append(((-1) ** i) * pf(idx))
    return v

def build(a, b, rng):
    n = a + b
    Wp, Wm = rand_skew(a, rng), rand_skew(b, rng)
    C = sp.Matrix(a, b, lambda i, j: rng.randint(-5, 5))
    W = sp.diag(Wp, Wm) if b > 0 else Wp
    A = sp.zeros(n, n)
    A[:a, a:] = C; A[a:, :a] = -C.T
    Q1 = sp.diag(rand_skew(a, rng), rand_skew(b, rng)) if b > 0 else rand_skew(a, rng)
    Q2 = sp.diag(rand_skew(a, rng), rand_skew(b, rng)) if b > 0 else rand_skew(a, rng)
    C2 = sp.Matrix(a, b, lambda i, j: rng.randint(-5, 5)); Q3 = sp.zeros(n, n)
    Q3[:a, a:] = C2; Q3[a:, :a] = -C2.T
    return W, A, Wp, (Q1, Q2, Q3)

def analyse_M(M, a, W=None, A=None):
    n = M.shape[0]
    v = pfaffian_kernel(M)
    vv = sp.Matrix([p.as_expr() for p in v])
    assert sp.expand(M * vv) == sp.zeros(n, 1)
    nz = [p for p in v if not p.is_zero]
    if not nz:
        return None
    g = nz[0]
    for p in nz[1:]:
        g = sp.gcd(g, p)
    u = [sp.Poly(sp.div(p, g)[0], x, y) if not p.is_zero else p for p in v]
    ass = all(p.eval({x: 0, y: 0}) == 0 for p in u)
    m = min(min(sum(mon) for mon in p.monoms()) for p in u if not p.is_zero)
    vecs = [[(p.as_dict().get((m - j, j), 0) if not p.is_zero else 0) for p in u] for j in range(m + 1)]
    V = sp.Matrix(vecs)
    out = dict(m=m, ass=ass, tot=V.rank(), plus=V[:, :a].rank(), minus=V[:, a:].rank() if n > a else 0)
    if W is not None:
        out['iso'] = (V * W * V.T == sp.zeros(m + 1, m + 1)) and (V * A * V.T == sp.zeros(m + 1, m + 1))
    return out

if __name__ == '__main__':
    rng = random.Random(66)
    cases = [(1, 0), (2, 1), (1, 2), (3, 0), (2, 3), (3, 2), (4, 1), (1, 4), (4, 3), (3, 4), (5, 0), (2, 5), (5, 2),
             (6, 1), (2, 7), (4, 5), (5, 4), (3, 6), (6, 3), (7, 2), (5, 6), (6, 5), (4, 7)]
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    print("a b | trials | P in Ass (1st order) | degenerate(w or c) | m | plus-span max (ceil(a/2)) | minus | total | isotropic | higher-order keeps Ass")
    for (a, b) in cases:
        n = a + b
        tr = trials if n <= 9 else max(3, trials // 3)
        res = []; keep = 0; kept_tot = 0
        for t in range(tr):
            W, A, Wp, (Q1, Q2, Q3) = build(a, b, rng)
            r = analyse_M(x * W + y * A, a, W, A)
            if r is None: continue
            r['deg'] = (Wp.rank() < 2 * (a // 2)) or (b > 0 and A.rank() < 2 * min(a, b))
            res.append(r)
            if t < (2 if n <= 9 else 1):
                r2 = analyse_M(x * W + y * A + x**2 * Q1 + y**2 * Q2 + x * y * Q3, a)
                if r['ass'] and r2:
                    kept_tot += 1; keep += r2['ass']
        f = lambda k: sorted(set(r[k] for r in res))
        print(f"{a} {b} | {len(res)} | {sum(r['ass'] for r in res)} | {sum(r['deg'] for r in res)} | {f('m')} | "
              f"{max(r['plus'] for r in res)} ({(a+1)//2}) {f('plus')} | {f('minus')} | {f('tot')} | "
              f"{sum(r['iso'] for r in res)}/{len(res)} | {keep}/{kept_tot}", flush=True)
    print("controls (2,1):")
    for name in ['w=0', 'c=0']:
        cnt = 0
        for _ in range(10):
            Wp = sp.zeros(2, 2) if name == 'w=0' else rand_skew(2, rng)
            C = sp.zeros(2, 1) if name == 'c=0' else sp.Matrix(2, 1, lambda i, j: rng.randint(-5, 5))
            A = sp.zeros(3, 3); A[:2, 2:] = C; A[2:, :2] = -C.T
            r = analyse_M(x * sp.diag(Wp, sp.zeros(1, 1)) + y * A, 2)
            cnt += bool(r and r['ass'])
        print(f"  {name}: P in Ass (first order) {cnt}/10")
