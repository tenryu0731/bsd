"""B-54 stage 1: invariants of finite-length modules over a DVR (modelled by nilpotent
operators over GF(p)), short exact sequences by brute force, additivity test.
Usage: python3 b54_models.py  (prints a report; deterministic)"""
import itertools, sys
from fractions import Fraction

def partitions(n, maxpart=None):
    if maxpart is None: maxpart = n
    if n == 0: yield (); return
    for k in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - k, k): yield (k,) + rest

# ---------- linear algebra over GF(p) ----------
def rref(rows, p):
    rows = [list(r) for r in rows]; piv = []; r = 0
    ncol = len(rows[0]) if rows else 0
    for c in range(ncol):
        pr = next((i for i in range(r, len(rows)) if rows[i][c] % p), None)
        if pr is None: continue
        rows[r], rows[pr] = rows[pr], rows[r]
        inv = pow(rows[r][c], p - 2, p)
        rows[r] = [x * inv % p for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] % p:
                f = rows[i][c]; rows[i] = [(a - f * b) % p for a, b in zip(rows[i], rows[r])]
        piv.append(c); r += 1
        if r == len(rows): break
    return [tuple(x) for x in rows[:r]], piv

def rank(rows, p):
    return len(rref(rows, p)[0]) if rows else 0

def jordan(lam):
    n = sum(lam); N = [[0] * n for _ in range(n)]; pos = 0
    for k in lam:
        for i in range(k - 1): N[pos + i][pos + i + 1] = 1  # row vector convention: e_{i+1} -> e_i
        pos += k
    return N

def apply(v, N, p):
    n = len(v); return tuple(sum(v[i] * N[i][j] for i in range(n)) % p for j in range(n))

def type_from_ranks(rk):
    # rk[j] = rank of N^j (rk[0]=dim); parts >= j+1 count = rk[j]-rk[j+1]
    parts = []
    for j in range(len(rk) - 1):
        cnt_ge = rk[j] - rk[j + 1]
        parts.append(cnt_ge)
    lam = []
    for j in range(len(parts)):
        nxt = parts[j + 1] if j + 1 < len(parts) else 0
        lam += [j + 1] * (parts[j] - nxt)
    return tuple(sorted(lam, reverse=True))

def subspaces(n, p):
    # all subspaces of GF(p)^n via RREF enumeration
    for d in range(n + 1):
        for piv in itertools.combinations(range(n), d):
            free = [(i, c) for i in range(d) for c in range(n) if c > piv[i] and c not in piv]
            for vals in itertools.product(range(p), repeat=len(free)):
                M = [[0] * n for _ in range(d)]
                for i in range(d): M[i][piv[i]] = 1
                for (i, c), v in zip(free, vals): M[i][c] = v
                yield [tuple(r) for r in M]

def ses_triples(lam, p):
    n = sum(lam); N = jordan(lam); out = set()
    powers = [None]  # images of basis under N^j computed per subspace
    for A in subspaces(n, p):
        d = len(A)
        # T-stable?
        if d and rank(A + [apply(v, N, p) for v in A], p) != d: continue
        # ranks of N^j on A and on B/A
        rkA = []; rkQ = []; cur = list(A); curB = [tuple(1 if i == j else 0 for i in range(n)) for j in range(n)]
        for j in range(n + 1):
            rkA.append(rank(cur, p) if cur else 0)
            rkQ.append((rank(curB + A, p) if (curB or A) else 0) - d)
            cur = [apply(v, N, p) for v in cur]; curB = [apply(v, N, p) for v in curB]
        out.add((type_from_ranks(rkA), lam, type_from_ranks(rkQ)))
    return out

# ---------- invariants ----------
def conj(lam):
    return tuple(sum(1 for k in lam if k > j) for j in range(lam[0])) if lam else ()

def fitt_orders(lam):
    # ord_T Fitt_i = sum of the smallest g-i parts (i<g), 0 for i>=g
    g = len(lam); s = sorted(lam)
    return [sum(s[:g - i]) for i in range(g + 1)]

INV = {
 'length Σk': lambda l: sum(l),
 'g = dim X/TX': lambda l: len(l),
 'dim X[T]': lambda l: len(l),
 'Fitting index min{i:ordFitt_i=0}': lambda l: next(i for i, o in enumerate(fitt_orders(l)) if o == 0),
 'Σmin(k,1)': lambda l: sum(min(k, 1) for k in l),
 'k_max (=ordFitt0-ordFitt1)': lambda l: max(l) if l else 0,
 'k_min (=ordFitt_{g-1})': lambda l: min(l) if l else 0,
 'Bockstein rank #{k=1}': lambda l: sum(1 for k in l if k == 1),
 'gen. Euler char defined (Sch)': lambda l: int(all(k == 1 for k in l)),
 'len ∧^2': lambda l: sum(min(a, b) for a, b in itertools.combinations(l, 2)),
 'Σmin(k,2)': lambda l: sum(min(k, 2) for k in l),
 'len T X (=Σ(k-1))': lambda l: sum(k - 1 for k in l),
 'length - g (Jordan defect)': lambda l: sum(l) - len(l),
}

def main():
    print('B-54 stage 1 report')
    for p, nmax in [(2, 6), (3, 5)]:
        trip = set()
        for n in range(1, nmax + 1):
            for lam in partitions(n): trip |= ses_triples(lam, p)
        parts = sorted({l for n in range(0, nmax + 1) for l in partitions(n)}, key=lambda l: (sum(l), l))
        idx = {l: i for i, l in enumerate(parts)}
        nontriv = [t for t in trip if t[0] and t[2]]
        print(f'\np={p}, sizes<={nmax}: partitions={len(parts)}, SES type-triples={len(trip)}, nontrivial={len(nontriv)}')
        # solve additivity: phi(B)-phi(A)-phi(C)=0, phi(())=0
        rows = [[0] * len(parts)]; rows[0][idx[()]] = 1
        for A, B, C in trip:
            r = [0] * len(parts); r[idx[B]] += 1; r[idx[A]] -= 1; r[idx[C]] -= 1; rows.append(r)
        # rank over Q
        M = [[Fraction(x) for x in r] for r in rows]; rk = 0; col = 0
        R = M
        for c in range(len(parts)):
            pr = next((i for i in range(rk, len(R)) if R[i][c] != 0), None)
            if pr is None: continue
            R[rk], R[pr] = R[pr], R[rk]
            for i in range(len(R)):
                if i != rk and R[i][c] != 0:
                    f = R[i][c] / R[rk][c]; R[i] = [a - f * b for a, b in zip(R[i], R[rk])]
            rk += 1
        print(f'  additive integer-valued functions: dimension = {len(parts) - rk}  (length spans it: check below)')
        # split-only additivity dimension
        print(f'  direct-sum-additive functions on sizes<={nmax}: dimension = {nmax} (one per block length)')
        for name, f in INV.items():
            add = all(f(B) == f(A) + f(C) for A, B, C in trip)
            eqg = all(f(l) == len(l) for l in parts)
            eqg_sch = all(f(l) == len(l) for l in parts if all(k == 1 for k in l))
            bad = next(((A, B, C) for A, B, C in trip if f(B) != f(A) + f(C)), None)
            print(f'  {name:34s} additive={str(add):5s} =g for all λ={str(eqg):5s} =g under Sch={str(eqg_sch):5s} non-additive witness={bad}')
    # B54-4: two-variable model, order along lines through 0 for f in k[[T,U]]
    print('\nB54-4: two-variable model (ord along line U = c T, generic c), components through 0')
    import sympy as sp
    T, U, c = sp.symbols('T U c')
    examples = {
        'T*(T-U) (2 smooth, transversal)': [T, T - U],
        'T*(T-U**2) (2 smooth, tangent)': [T, T - U**2],
        'T**2 - U**3 (cusp, 1 comp)': [T**2 - U**3],
        'T**2 (doubled, 1 comp)': [T**2],
        'T*(T-U)*(T+U) (3 smooth)': [T, T - U, T + U],
    }
    for name, comps in examples.items():
        f = sp.expand(sp.prod(comps))
        g_line = sp.expand(f.subs(U, c * T))
        poly = sp.Poly(g_line, T)
        ordg = min(m[0] for m in poly.monoms())
        mults = []
        for h in comps:
            hp = sp.Poly(sp.expand(h.subs(U, c * T)), T); mults.append(min(m[0] for m in hp.monoms()))
        # count of T-direction blocks at U=0: number of comps (with multiplicity) vanishing on U=0 line is ord_T f(T,0)
        ordT0 = min(m[0] for m in sp.Poly(sp.expand(f.subs(U, 0)), T).monoms())
        print(f'  {name:36s} generic line order={ordg}, comps={len(comps)}, comp mults={mults}, ord_T f(T,0)={ordT0}')

if __name__ == '__main__':
    main()
