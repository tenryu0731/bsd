# B-40 (B511): transverse Ribet module models for the GSp4 Saito-Kurokawa point.
# T_t = Q[t]_(t)[u]/(F), F monic in u of degree d with F(0,u) = u^d (local, d sheets over the
# transverse weight line Lambda_t).  I = m-primary ideal (reducibility ideal in the slice).
# With A' = T (rank-one Ribet module, multiplicity-one type), M = Hom_T(A', T/I) = T/I.
# Jordan type of M as Lambda_t-module = Jordan type of multiplication by t on T/I.
# Sch^Sel <=> all blocks have size 1 (under R=T, M = cyclotomic Selmer mod I).
# Exact arithmetic over Q (fractions).  Output: b40_models.out
from fractions import Fraction as Fr
import itertools, random

N = 8  # t-adic truncation; every I below contains t^N

def polymul(a, b):  # polys in (t,u): dict {(i,j): coeff}
    c = {}
    for (i, j), x in a.items():
        for (k, l), y in b.items():
            c[(i + k, j + l)] = c.get((i + k, j + l), 0) + x * y
    return {k: v for k, v in c.items() if v != 0}

def reduce(p, F, d):  # reduce u-degree with monic F (dict), truncate t^N
    p = {k: Fr(v) for k, v in p.items() if k[0] < N}
    lead = {k: v for k, v in F.items() if k[1] == d}
    assert lead == {(0, d): 1}
    tail = {k: -v for k, v in F.items() if k[1] < d}  # u^d = tail
    while True:
        hi = [k for k in p if k[1] >= d and p[k] != 0]
        if not hi:
            return {k: v for k, v in p.items() if v != 0}
        (i, j) = max(hi, key=lambda k: k[1])
        c = p.pop((i, j))
        for (a, b), v in tail.items():
            k = (i + a, j - d + b)
            if k[0] < N:
                p[k] = p.get(k, 0) + c * v

def vec(p, d):
    return [p.get((i, j), Fr(0)) for i in range(N) for j in range(d)]

def rank(rows):
    rows = [r[:] for r in rows if any(r)]
    r, ncol = 0, (len(rows[0]) if rows else 0)
    for c in range(ncol):
        piv = next((k for k in range(r, len(rows)) if rows[k][c] != 0), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for k in range(len(rows)):
            if k != r and rows[k][c] != 0:
                f = rows[k][c] / rows[r][c]
                rows[k] = [x - f * y for x, y in zip(rows[k], rows[r])]
        r += 1
    return r

def ideal_span(gens, F, d):
    rows = []
    for g in gens:
        for i in range(N):
            for j in range(d):
                rows.append(vec(reduce(polymul(g, {(i, j): 1}), F, d), d))
    return rows

def jordan_type(F, d, gens):
    """Jordan type of t acting on T/I (I = (gens) + t^N)."""
    gens = gens + [{(N, 0): 1}]
    I = ideal_span(gens, F, d)
    rI = rank(I)
    dim = N * d - rI
    # dim of t^k (T/I) = rank(I + t^k T) - rank(I)
    dims = []
    for k in range(N + 1):
        tk = ideal_span([{(k, 0): 1}], F, d)
        dims.append(rank(I + tk) - rI)
    # number of blocks of size >= k  = dim t^{k-1}M - dim t^k M ... with dims[k] = codim of t^kM? compute directly
    # rank(I + t^k T) - rank(I) = dim of t^k M inside M? No: (I + t^k T)/I = t^k M.
    sizes = [dims[k - 1] - dims[k] for k in range(1, N + 1)]  # number of blocks of size >= k
    part = []
    for k in range(1, N + 1):
        nk = sizes[k - 1] - (sizes[k] if k < N else 0)
        part += [k] * nk
    return dim, sorted(part, reverse=True)

def fiber_degree(F, d):
    return d

def show(name, F, d, gens, out):
    e, part = jordan_type(F, d, gens)
    out.append(f"{name}: d={d} e={e} Jordan type of t on T/I = {part}  SchSel-type={all(x == 1 for x in part)}  #blocks<=d: {len(part) <= d}")
    return e, part

out = []
u = lambda j=1: {(0, j): 1}
t = lambda i=1: {(i, 0): 1}
# M1: etale slice T = Lambda (d=1), I = (t^e): cyclic
for e in (1, 2, 3):
    show(f"M1 etale e={e}", {(0, 1): 1}, 1, [t(e)], out)  # F = u (T = Lambda), I=(t^e)
# M2: two transversal sheets u^2 - t^2, I = (t): (1,1)
F2 = {(0, 2): 1, (2, 0): -1}
show("M2 sheets u^2=t^2, I=(t)", F2, 2, [t(1)], out)
# M3: same T, I = (u - t, t^2): single block (2)
show("M3 sheets u^2=t^2, I=(u-t,t^2)", F2, 2, [{(0, 1): 1, (1, 0): -1}, t(2)], out)
# M4: r = 3 transversal sheets u^3 - t^3 ... (u)(u-t)(u+t) = u^3 - t^2 u, I=(t): (1,1,1); I=(u,t^3): (3)
F4 = {(0, 3): 1, (2, 1): -1}
show("M4a 3 sheets, I=(t)", F4, 3, [t(1)], out)
show("M4b 3 sheets, I=(u,t^3)", F4, 3, [u(), t(3)], out)
show("M4c 3 sheets, I=(u^2,t^2,ut)", F4, 3, [u(2), t(2), {(1, 1): 1}], out)
# M5: ramified single sheet u^2 = t (d=2, branch): I=(u) -> T/I = Lambda/t ; I=(t) -> (2)?
F5 = {(0, 2): 1, (1, 0): -1}
show("M5a ramified u^2=t, I=(u)", F5, 2, [u()], out)
show("M5b ramified u^2=t, I=(t)", F5, 2, [t(1)], out)

# random check of the bound #blocks <= d and of Sch^Sel => e <= d
random.seed(1)
bad = 0; tested = 0; collisions = {}
for trial in range(300):
    d = random.choice([1, 2, 3])
    # F = prod (u - c_i t^{k_i}) (reduced, d transversal/tangent sheets)
    F = {(0, 0): 1}
    for _ in range(d):
        c = random.choice([1, -1, 2, 3]); k = random.choice([1, 1, 2])
        F = polymul(F, {(0, 1): 1, (k, 0): -c})
    gens = []
    for _ in range(random.choice([1, 2])):
        g = {(random.randint(0, 2), random.randint(0, d - 1)): random.choice([1, -1, 2])}
        if random.random() < 0.5:
            g[(random.randint(0, 3), random.randint(0, d - 1))] = random.choice([1, 3])
        gens.append(g)
    gens.append(t(random.randint(1, 4)))
    try:
        e, part = jordan_type(F, d, gens)
    except AssertionError:
        continue
    if e == 0:
        continue
    tested += 1
    if len(part) > d: bad += 1
    if all(x == 1 for x in part) and e > d: bad += 1
    collisions.setdefault((d, e), set()).add(tuple(part))
out.append(f"random: tested={tested} violations(#blocks<=d, SchSel=>e<=d)={bad}")
multi = {k: sorted(v) for k, v in collisions.items() if len(v) > 1}
out.append(f"(d,e) with >1 Jordan type: {multi}")
print("\n".join(out))
open(__file__.replace('.py', '.out'), 'w').write("\n".join(out) + "\n")
