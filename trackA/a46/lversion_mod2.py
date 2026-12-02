"""A-46 (A493): l-version, r = 4: M = T_Y(A) + N_C(l) (T_Y(A) = Y'*A type for r = 4).
Compression <=> rational (w,v) != 0 with  iota_v(Y^T w) = 0  and  C(w) v = 0.
Search small integer Y, C with no solution mod 2 (exhaustive 2^4 x 2^4), so no rational
compression (descent).  Prediction (06:20Z): found within 20000 tries 85%."""
import itertools, random, sys
import sympy as sp
sys.path.insert(0, '.')
from mcc_rr import T_Y, N_C, triples

def eqs_for(r, Y, Cs):
    x = sp.Matrix(r, r, lambda i, j: sp.Symbol(f'x{i}{j}'))
    l = sp.Matrix(sp.symbols(f'l0:{r}'))
    A = x - x.T
    M = (T_Y(Y, A, r) + N_C(Cs, l, r)).applyfunc(sp.expand)
    w = sp.symbols(f'w0:{r}'); v = sp.symbols(f'v0:{r}')
    form = sp.expand((sp.Matrix(w).T * M * sp.Matrix(v))[0, 0])
    coords = [x[i, j] for i in range(r) for j in range(r)] + list(l)
    P = sp.Poly(form, *coords)
    eqs = [P.coeff_monomial(t) for t in coords]
    return M, [e for e in eqs if e != 0], w, v

def mod2_ok(eqs, w, v, r):
    fs = [sp.lambdify(w + v, e) for e in eqs]
    for wb in itertools.product((0, 1), repeat=r):
        if not any(wb): continue
        for vb in itertools.product((0, 1), repeat=r):
            if not any(vb): continue
            if all(f(*wb, *vb) % 2 == 0 for f in fs):
                return False
    return True

if __name__ == '__main__':
    r = 4; rng = random.Random(4)
    for n in range(20000):
        Y = [[rng.randint(0, 1) for _ in triples(r)] for _ in range(r)]
        Cs = []
        for a in range(r):
            C = sp.zeros(r, r)
            for i in range(r):
                for j in range(i + 1, r):
                    t = rng.randint(0, 1); C[i, j] = t; C[j, i] = -t
            Cs.append(C)
        M, eqs, w, v = eqs_for(r, Y, Cs)
        if mod2_ok(eqs, w, v, r):
            print(f'found after {n+1}: Y = {Y}, C = {[list(C) for C in Cs]}')
            print('M ='); sp.pprint(M)
            l = sp.Matrix(sp.symbols(f'l0:{r}')); c = sp.Matrix(sp.symbols(f'c0:{r}'))
            x = sp.Matrix(r, r, lambda i, j: sp.Symbol(f'x{i}{j}'))
            S = sp.Matrix(r, r, lambda i, j: sp.Symbol(f's{min(i,j)}{max(i,j)}'))
            sub = {x[i, j]: (S + l * c.T)[i, j] for i in range(r) for j in range(r)}
            print('M l = 0 on the model:', all(sp.expand(e) == 0 for e in M.subs(sub) * l))
            break
    else:
        print('none')
