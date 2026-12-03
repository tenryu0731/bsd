"""B-67 part 3: independent cross-check over Q (sympy, Pfaffian kernel, coefficient span) of the mod-q value-span
computation for T1/T2, and (T6) whether higher-order terms on a skew pencil make the lowest part of the primitive
kernel non-primitive (common factor g), which is the only way limits along curves could leave U_0."""
import random, sys, itertools
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import sympy as sp
from net_isotropy import skew, graded_dir, span_of_values, lin, comp_dims, rank_mod
x, y, z = sp.symbols('x y z')

def pf_kernel(M, gens):
    n = M.shape[0]
    from functools import lru_cache
    ent = {(i, j): sp.Poly(sp.expand(M[i, j]), *gens) for i in range(n) for j in range(n)}
    zero = sp.Poly(0, *gens)
    @lru_cache(maxsize=None)
    def pf(idx):
        if not idx: return sp.Poly(1, *gens)
        i = idx[0]; tot = zero
        for k in range(1, len(idx)):
            e = ent[(i, idx[k])]
            if e.is_zero: continue
            tot = tot + (1 if k % 2 else -1) * e * pf(idx[1:k] + idx[k+1:])
        return tot
    full = tuple(range(n))
    return [((-1)**i) * pf(full[:i] + full[i+1:]) for i in range(n)]

def primitive(v):
    nz = [p for p in v if not p.is_zero]
    g = nz[0]
    for p in nz[1:]: g = sp.gcd(g, p)
    return [sp.Poly(sp.div(p, g)[0], *p.gens) if not p.is_zero else p for p in v]

def coeff_span_rank(u, blocks):
    mons = sorted(set(m for p in u if not p.is_zero for m in p.monoms()))
    V = sp.Matrix([[p.as_dict().get(m, 0) if not p.is_zero else 0 for p in u] for m in mons])
    out, s = [], 0
    for k in blocks:
        out.append(V[:, s:s+k].rank() if k else 0); s += k
    return V.rank(), out

if __name__ == '__main__':
    rng = random.Random(6767)
    print("== X1 cross-check over Q (Pfaffian kernel) vs mod-q value span")
    W1, K, K2, F = (0, 0), (1, 0), (0, 1), (1, 1)
    for dims, chars in [((3, 0, 0, 0), None), ((5, 0, 0, 0), None), ((2, 1, 1, 1), [W1, K, K2]),
                        ((3, 2, 2, 0), [W1, K, K2]), ((5, 2, 2, 0), [W1, K, K2]), ((4, 1, 1, 1), [W1, K, K2, F])]:
        for t in range(2):
            n = sum(dims)
            if chars is None:
                mats = [skew(n, rng) for _ in range(3)]; blocks = [n]
            else:
                mats = [graded_dir(dims, psi, rng) for psi in chars]; blocks = list(dims)
            gens = (x, y, z, sp.Symbol('w'))[:len(mats)]
            M = sp.zeros(n, n)
            for c, A in zip(gens, mats): M += c * sp.Matrix(A)
            u = primitive(pf_kernel(M, gens))
            assert sp.expand(M * sp.Matrix([p.as_expr() for p in u])) == sp.zeros(n, 1)
            rq, bq = coeff_span_rank(u, blocks)
            B = span_of_values(lambda p: lin(mats, p), len(mats), rng, n=n)
            rm = (len(B), comp_dims(B, blocks)) if B else None
            print(f"  dims={dims} chars={'ungraded' if chars is None else len(chars)} : Q: dimU={rq} comps={bq} | mod q: {rm} | agree={rm == (rq, bq)}", flush=True)

    print("== T6 skew pencil xW+yA (+ tau-symmetric 2nd order): is the lowest part of the primitive kernel primitive?")
    cnt = {}
    for (a, b) in [(2, 1), (3, 2), (2, 3), (4, 1), (4, 3), (3, 4)]:
        n = a + b; res = []
        for t in range(3):
            Wp, Wm = skew(a, rng), skew(b, rng)
            C = sp.Matrix(a, b, lambda i, j: rng.randint(-5, 5))
            W = sp.diag(sp.Matrix(Wp), sp.Matrix(Wm)); A = sp.zeros(n, n); A[:a, a:] = C; A[a:, :a] = -C.T
            Q1 = sp.diag(sp.Matrix(skew(a, rng)), sp.Matrix(skew(b, rng))); Q2 = sp.diag(sp.Matrix(skew(a, rng)), sp.Matrix(skew(b, rng)))
            C3 = sp.Matrix(a, b, lambda i, j: rng.randint(-5, 5)); Q3 = sp.zeros(n, n); Q3[:a, a:] = C3; Q3[a:, :a] = -C3.T
            M = x*W + y*A + x**2*Q1 + y**2*Q2 + x*y*Q3
            u = primitive(pf_kernel(M, (x, y)))
            m = min(min(sum(mm) for mm in p.monoms()) for p in u if not p.is_zero)
            low = [sp.Poly(sum(c*x**i*y**j for (i, j), c in p.as_dict().items() if i+j == m), x, y) if not p.is_zero else p for p in u]
            nz = [p for p in low if not p.is_zero]; g = nz[0]
            for p in nz[1:]: g = sp.gcd(g, p)
            u1 = primitive(pf_kernel(x*W + y*A, (x, y)))
            r_low, _ = coeff_span_rank(low, [n]); r_pen, _ = coeff_span_rank(u1, [n])
            res.append((g.total_degree(), r_low, r_pen))
        print(f"  (a,b)=({a},{b}): (deg gcd of lowest part, span(lowest), span(pencil kernel)) = {res}", flush=True)
