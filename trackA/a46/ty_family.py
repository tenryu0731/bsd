"""A-46 (A492): X-only family M = T_Y(A) (+ y (H g)^T), any r.  On V the matrix T_Y(A) kills
U = im A, and y (Hg)^T kills A H g in U, so det M = 0 on V.  Compression <=> rational
(w, v) != 0 with iota_v (Y^T w) = 0 (and w ⊥ y when the H-term is present).

Predictions (06:05Z, before the run; desk count: the 3-forms with a kernel vector have
codimension (r-1)(r-4)/2 in P(Lambda^3), r = 5: genus-one quintic P^4 ∩ G(2,5)):
 (T5)  r = 5, T_Y alone: compression locus over Q-bar is a curve (genus one, degree 5).  90%.
 (T5b) r = 5, T_Y + y (Hg)^T: locus = 5 points; for random data no rational one.  70%.
 (T6)  r = 6, T_Y alone: finitely many points over Q-bar; T_Y + y(Hg)^T: empty over Q-bar.  75%.
 (T7)  r = 7, T_Y alone: empty over Q-bar.  80%.
"""
import itertools, random, sys
import sympy as sp
sys.path.insert(0, '.')
from mcc_rr import triples, wedge3, T_Y

def build(r, seed, hterm):
    rng = random.Random(seed)
    a = {(i, j): sp.Symbol(f'a{i+1}_{j+1}') for i in range(r) for j in range(i + 1, r)}
    h = {(i, j): sp.Symbol(f'h{i+1}_{j+1}') for i in range(r) for j in range(i, r)}
    A = sp.zeros(r, r); H = sp.zeros(r, r)
    for (i, j), s in a.items(): A[i, j] = s; A[j, i] = -s
    for (i, j), s in h.items(): H[i, j] = s; H[j, i] = s
    Y = [[rng.randint(-2, 2) for _ in triples(r)] for _ in range(r)]
    M = T_Y(Y, A, r)
    y = sp.Matrix([rng.randint(-2, 2) for _ in range(r)]); y[0] = 1
    g = sp.Matrix([rng.randint(-2, 2) for _ in range(r)]); g[r-1] = 1
    if hterm:
        M = M + y * (H * g).T
    coords = list(a.values()) + (list(h.values()) if hterm else [])
    return dict(r=r, A=A, H=H, M=M.applyfunc(sp.expand), coords=coords, y=y, g=g, Y=Y)

def check_kernel(d):
    r = d['r']
    l = sp.Matrix(sp.symbols(f'l1:{r+1}')); c = sp.Matrix(sp.symbols(f'c1:{r+1}'))
    Am = l * c.T - c * l.T
    sub = {d['A'][i, j]: Am[i, j] for i in range(r) for j in range(i + 1, r)}
    kap = (d['A'] * d['H'] * d['g']).subs(sub)
    return all(sp.expand(e) == 0 for e in (d['M'].subs(sub) * kap)), all(sp.expand(e) == 0 for e in (d['M'].subs(sub) * l))

def eqs_of(d):
    r = d['r']
    w = sp.symbols(f'w1:{r+1}'); v = sp.symbols(f'v1:{r+1}')
    eqs = []
    for t in d['coords']:
        E = d['M'].applyfunc(lambda e: sp.diff(e, t))
        e = sp.expand((sp.Matrix(w).T * E * sp.Matrix(v))[0, 0])
        if e != 0: eqs.append(e)
    return eqs, w, v

def chart_status(eqs, w, v, i, j, extra_hyper=0, rng=None):
    sub = {w[i]: 1, v[j]: 1}
    vars_ = [s for s in w + v if s not in sub]
    E = [sp.expand(e.subs(sub)) for e in eqs]
    for _ in range(extra_hyper):
        E.append(sum(rng.randint(-5, 5) * s for s in vars_) + rng.randint(-5, 5))
    G = sp.groebner(E, *vars_, order='grevlex')
    if len(G.exprs) == 1 and G.exprs[0] == 1: return 'empty', G
    return ('0-dim' if G.is_zero_dimensional else 'pos-dim'), G

if __name__ == '__main__':
    r = int(sys.argv[1]); hterm = sys.argv[2] == 'H'; seed = int(sys.argv[3])
    d = build(r, seed, hterm)
    print(f'r={r} hterm={hterm} seed={seed}: M kills AHg on V: {check_kernel(d)[0]}; kills l: {check_kernel(d)[1]}', flush=True)
    eqs, w, v = eqs_of(d)
    print('  #eqs', len(eqs), flush=True)
    stats = {}
    for i in range(r):
        for j in range(r):
            st, G = chart_status(eqs, w, v, i, j)
            stats[(i, j)] = st
            if st != 'empty':
                print(f'  chart w{i+1}=1,v{j+1}=1: {st}', flush=True)
                if st == '0-dim' and r <= 5:
                    Gl = sp.groebner(G.exprs, *[s for s in w + v if s not in (w[i], v[j])], order='lex')
                    uni = [g for g in Gl.exprs if len(g.free_symbols) == 1]
                    print('    univariate factors:', [sp.factor_list(u) for u in uni[:1]], flush=True)
                break
        else:
            continue
        break
    print('  all charts empty' if all(s == 'empty' for s in stats.values()) else '  nonempty', flush=True)
