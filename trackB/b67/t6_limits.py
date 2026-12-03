"""B-67 (T6): when the lowest part of the primitive kernel u of a skew pencil + 2nd-order terms has a common
factor g, compute limits of u along curves tangent to the roots of g and test whether they leave U_0 (span of the
lowest part) and whether the Sel+ part exceeds the pencil bound.  Prediction (Q6): log/B.md B780 (30%)."""
import random, sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import sympy as sp
from net_isotropy import skew
from crosscheck import pf_kernel, primitive
x, y, t = sp.symbols('x y t')
rng = random.Random(67067)
found = 0
for (a, b) in [(4, 1), (2, 3), (6, 1), (4, 3), (5, 2), (3, 2)]:
    n = a + b; done = 0; tries = 0
    while done < 3 and tries < 12:
        tries += 1
        Wp, Wm = skew(a, rng), skew(b, rng)
        C = sp.Matrix(a, b, lambda i, j: rng.randint(-5, 5))
        W = sp.diag(sp.Matrix(Wp), sp.Matrix(Wm)); A = sp.zeros(n, n); A[:a, a:] = C; A[a:, :a] = -C.T
        Q1 = sp.diag(sp.Matrix(skew(a, rng)), sp.Matrix(skew(b, rng))); Q2 = sp.diag(sp.Matrix(skew(a, rng)), sp.Matrix(skew(b, rng)))
        C3 = sp.Matrix(a, b, lambda i, j: rng.randint(-5, 5)); Q3 = sp.zeros(n, n); Q3[:a, a:] = C3; Q3[a:, :a] = -C3.T
        M = x*W + y*A + x**2*Q1 + y**2*Q2 + x*y*Q3
        u = primitive(pf_kernel(M, (x, y)))
        m = min(min(sum(mm) for mm in p.monoms()) for p in u if not p.is_zero)
        low = [sum(c*x**i*y**j for (i, j), c in p.as_dict().items() if i+j == m) if not p.is_zero else 0 for p in u]
        nzl = [sp.Poly(q, x, y) for q in low if q != 0]
        g = nzl[0]
        for q in nzl[1:]: g = sp.gcd(g, q)
        if g.total_degree() == 0: continue
        done += 1
        mons = sorted(set(mm for q in low if q != 0 for mm in sp.Poly(q, x, y).monoms()))
        V = sp.Matrix([[sp.Poly(q, x, y).as_dict().get(mm, 0) if q != 0 else 0 for q in low] for mm in mons])
        r0, r0p = V.rank(), V[:, :a].rank()
        # roots of g (binary form): factor over Q, take linear factors
        outs = []
        for fac, _ in sp.factor_list(g.as_expr())[1]:
            fp = sp.Poly(fac, x, y)
            if fp.total_degree() != 1: outs.append('nonlinear factor'); continue
            cx, cy = fp.coeff_monomial(x), fp.coeff_monomial(y)
            d = (cy, -cx)  # direction with fac(d) = 0
            vecs = []
            for _ in range(3):
                e = (rng.randint(-7, 7), rng.randint(-7, 7))
                sub = {x: d[0]*t + e[0]*t**2, y: d[1]*t + e[1]*t**2}
                ser = [sp.Poly(sp.expand(p.as_expr().subs(sub)), t) if not p.is_zero else None for p in u]
                k = min(min(mm[0] for mm in s.monoms()) for s in ser if s is not None and not s.is_zero)
                vecs.append([s.as_dict().get((k,), 0) if s is not None else 0 for s in ser])
            Vb = V.col_join(sp.Matrix(vecs))
            iso = (Vb * W * Vb.T == sp.zeros(Vb.shape[0], Vb.shape[0]))
            outs.append((Vb.rank() - r0, Vb[:, :a].rank() - r0p, 'U_lim W-isotropic' if iso else 'U_lim NOT W-isotropic'))
        print(f"(a,b)=({a},{b}) deg g={g.total_degree()} m={m} dim U0={r0} (Sel+ {r0p}, ceil(a/2)={(a+1)//2}) | limits along root directions: (new dims total, new dims Sel+) = {outs}", flush=True)
        found += 1
print("cases with non-primitive lowest part:", found)
