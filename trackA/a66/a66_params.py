#!/usr/bin/env python3
"""A-66 model: parameters psi = (rho_E-sl2, Arthur-sl2 or Eisenstein exponent) into
every simple dual group (A1..A6, B2..B5, C3..C5, D4..D6, G2, F4, E6, E7, E8).

Configurations: Borel-de Siebenthal subsystems Phi1 x Phi2 (remove one node of the
extended Dynkin diagram; components commute), plus Levi subsystems.  h1 = principal
h of a Levi of Phi1 (image of rho_E: Sym^a pieces), h2 = principal h of a Levi of
Phi2 (Arthur SL2), or nu = half-integral exponent in the centre of a Levi (Eisenstein).
For each configuration with algebraic Ad (all <mu,alpha>-<mu',alpha> integral and the
E-piece twist integral) we decompose Ad under sl2 x sl2 by characters and test

 T1 (weight lemma)   E-piece (V(a)(x)V(b), a odd, weight +-1)  =>  Ad impure (b odd / nu != 0)
 T2 (regularity)     E-piece  =>  infinitesimal character mu=(h1+h2)/2+nu singular
 T3 (non-vacuity)    regular algebraic configurations exist (cohomological ones)
 T4 (CM)             E-pieces with a>=3 (CM only) also satisfy T1,T2
Note: the "algebraic" filter in analyse() is vacuous (p - q = <h1,alpha> is always an
integer), so every configuration is kept; the output label "algebraic" means "kept".
Algebraicity of the E-piece itself is imposed in the E-piece test (a odd AND b odd).
Exact arithmetic (Fractions).  Predictions recorded in log/A.md A690 (P4): 0 failures.
"""
from fractions import Fraction as Fr
from itertools import combinations, product
import sys

def cartan(typ, n):
    C = [[0]*n for _ in range(n)]
    for i in range(n): C[i][i] = 2
    def link(i, j, a=-1, b=-1): C[i][j] = a; C[j][i] = b
    if typ == 'A':
        for i in range(n-1): link(i, i+1)
    elif typ == 'B':
        for i in range(n-2): link(i, i+1)
        link(n-2, n-1, -2, -1)   # alpha_n short
    elif typ == 'C':
        for i in range(n-2): link(i, i+1)
        link(n-2, n-1, -1, -2)   # alpha_n long
    elif typ == 'D':
        for i in range(n-2): link(i, i+1)
        link(n-3, n-1)
    elif typ == 'G':
        link(0, 1, -1, -3)
    elif typ == 'F':
        link(0, 1); link(1, 2, -2, -1); link(2, 3)
    elif typ == 'E':
        # Bourbaki: 1-3-4-5-6-7-8, 2-4
        edges = [(0, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (1, 3)]
        for i, j in edges:
            if i < n and j < n: link(i, j)
    return C

def roots(C):
    """positive roots as integer coefficient vectors in simple roots (via strings)."""
    n = len(C)
    simple = [tuple(1 if k == i else 0 for k in range(n)) for i in range(n)]
    pos = set(simple); layer = list(simple)
    def pair(r, j):  # <r, alpha_j^vee>
        return sum(r[i]*C[i][j] for i in range(n))
    while layer:
        new = []
        for r in layer:
            for j in range(n):
                # p = how far r - k alpha_j stays a root
                p = 0
                while True:
                    s = list(r); s[j] -= p+1
                    if tuple(s) in pos: p += 1
                    else: break
                q = p - pair(r, j)
                if q > 0:
                    s = list(r); s[j] += 1; s = tuple(s)
                    if s not in pos: pos.add(s); new.append(s)
        layer = new
    return sorted(pos)

class RS:
    def __init__(s, typ, n):
        s.typ, s.n = typ, n
        s.C = cartan(typ, n)
        s.pos = roots(s.C)
        s.allr = s.pos + [tuple(-x for x in r) for r in s.pos]
        # symmetrised form: d_i = (alpha_i,alpha_i)/2 ;  C[i][j] = 2(a_i,a_j)/(a_i,a_i)
        n = s.n
        d = [None]*n; d[0] = Fr(1); changed = True
        while changed:
            changed = False
            for i in range(n):
                for j in range(n):
                    if d[i] is not None and d[j] is None and s.C[i][j] != 0:
                        d[j] = d[i]*Fr(s.C[j][i], s.C[i][j]); changed = True
        s.d = d
        s.B = [[s.C[i][j]*d[j] for j in range(n)] for i in range(n)]  # (a_i,a_j)
    def ip(s, x, y):
        return sum(x[i]*s.B[i][j]*y[j] for i in range(s.n) for j in range(s.n))
    def coroot_pair(s, h, r):
        """h given as a vector in coroot coordinates? we store h as a linear functional:
        h = dict root -> value; we represent h by its values on simple roots."""
        return sum(h[i]*r[i] for i in range(s.n))
    def highest(s):
        return max(s.pos, key=lambda r: sum(r))

def principal_h(rs, subsys_simple):
    """h (as values on simple roots of the ambient system) of the principal sl2 of the
    root subsystem with simple system subsys_simple (list of roots, coefficient vectors).
    h = 2 rho^vee of the subsystem = sum_{beta>0 in sub} beta^vee.  value on a root r:
    sum_beta 2(beta,r)/(beta,beta)."""
    sub = closure(rs, subsys_simple)
    subpos = positive_part(rs, sub, subsys_simple)
    vals = []
    for i in range(rs.n):
        e = tuple(1 if k == i else 0 for k in range(rs.n))
        v = sum(Fr(2)*rs.ip(b, e)/rs.ip(b, b) for b in subpos)
        vals.append(v)
    return vals

def closure(rs, simp):
    """root subsystem generated (Z-span intersected with roots) by simp."""
    if not simp: return set()
    # Z-span membership by solving over rationals then checking integrality via lattice:
    # simple approach: BFS reflections
    S = set(simp) | {tuple(-x for x in r) for r in simp}
    changed = True
    while changed:
        changed = False
        for a in list(S):
            for b in list(S):
                # reflection s_a(b) = b - <b,a^vee> a
                k = Fr(2)*rs.ip(b, a)/rs.ip(a, a)
                c = tuple(int(b[i] - k*a[i]) for i in range(rs.n))
                if c not in S and c in set(rs.allr):
                    S.add(c); changed = True
    return S

def positive_part(rs, sub, simp):
    # positive with respect to a generic functional positive on simp: use the
    # functional f(r) = <r, w> with w solving <a,w> = 1 for simp (least squares-free:
    # pick f = sum of fundamental coweights of the subsystem); simpler: a root of sub is
    # positive iff it is a nonneg. combination of simp -> test by height order
    allr = set(rs.allr)
    pos = set(simp); layer = list(simp)
    while layer:
        new = []
        for r in layer:
            for a in simp:
                c = tuple(r[i] + a[i] for i in range(rs.n))
                if c in sub and c not in pos:
                    pos.add(c); new.append(c)
        layer = new
    return pos

def extended_subsystems(rs):
    """Borel-de Siebenthal: simple system of extended diagram minus one node -> list of
    (components as lists of simple roots).  Also Levis (remove ordinary nodes)."""
    theta = rs.highest()
    ext = [tuple(1 if k == i else 0 for k in range(rs.n)) for i in range(rs.n)]
    ext.append(tuple(-x for x in theta))
    out = []
    for drop in range(len(ext)):
        simp = [ext[i] for i in range(len(ext)) if i != drop]
        out.append(components(rs, simp))
    # Levi subsystems with two components (remove one ordinary node)
    simp0 = ext[:-1]
    for drop in range(rs.n):
        simp = [simp0[i] for i in range(rs.n) if i != drop]
        out.append(components(rs, simp))
    return out

def components(rs, simp):
    comps = []; left = list(simp)
    while left:
        c = [left.pop()]; grow = True
        while grow:
            grow = False
            for r in list(left):
                if any(rs.ip(r, x) != 0 for x in c):
                    c.append(r); left.remove(r); grow = True
        comps.append(c)
    return comps

def subsets(lst, maxn=None):
    for k in range(len(lst)+1):
        for c in combinations(lst, k):
            yield list(c)

def decompose(char):
    """char: dict (x,y)->mult for sl2 x sl2 ; return dict (a,b)->mult of V(a)(x)V(b)."""
    c = lambda x, y: char.get((x, y), 0)
    out = {}
    for (x, y) in char:
        if x >= 0 and y >= 0:
            m = c(x, y) - c(x+2, y) - c(x, y+2) + c(x+2, y+2)
            if m: out[(x, y)] = m
    return out

def analyse(rs, h1, h2, nu, cm):
    """h1,h2,nu: lists of values on simple roots. returns record or None if not algebraic."""
    val = lambda h, r: sum(h[i]*r[i] for i in range(rs.n))
    char = {}
    zero_mu = 0; ehodge = False
    for r in rs.allr:
        a = val(h1, r); b = val(h2, r); v = val(nu, r)
        # Ad phi_infty on g_r: z^{a/2+b/2+v} zbar^{-a/2+b/2+v}
        p, q = a/2 + b/2 + v, -a/2 + b/2 + v
        if (p - q).denominator != 1: return None          # not even C-algebraic
        if p == 0: zero_mu += 1
        if (p, q) in [(0, -1), (-1, 0), (0, 1), (1, 0)]: ehodge = True
        key = (int(a), b + 2*v)
        char[key] = char.get(key, 0) + 1
    for _ in range(rs.n): char[(0, Fr(0))] = char.get((0, Fr(0)), 0) + 1
    # sl2 x (sl2 or torus): if nu != 0 treat second slot as a torus weight 2v (no sl2)
    singular = zero_mu > 0
    if all(x == 0 for x in nu):
        dec = decompose({(k[0], int(k[1])): m for k, m in char.items()
                         if k[1].denominator == 1})
        # E piece: V(a)(x)V(b), a odd (a=1, or any odd a if CM), b odd
        epiece = any(a % 2 == 1 and b % 2 == 1 and (a == 1 or cm) for (a, b) in dec)
        impure = any(b % 2 == 1 for (a, b) in dec)       # odd weight exists
        nontemp = any(b > 0 for (a, b) in dec)
    else:
        # Eisenstein: E piece = sl2-string with a odd (a==1 or cm) at exponent with
        # weight +-1 : torus weight 2v+b = +-1 on an odd-a string
        strings = {}
        for (a, w), m in char.items(): strings.setdefault(w, {})[a] = m
        epiece = False; impure = False
        for w, d in strings.items():
            dec1 = {a: d.get(a, 0) - d.get(a+2, 0) for a in d if a >= 0}
            if w != 0 and any(dec1.values()): impure = True
            if abs(w) == 1 and any(m and a % 2 == 1 and (a == 1 or cm) for a, m in dec1.items()):
                epiece = True
        nontemp = True
    return dict(epiece=epiece, singular=singular, impure=impure, ehodge=ehodge)

TYPES = [('A', n) for n in range(2, 7)] + [('B', n) for n in range(2, 6)] + \
        [('C', n) for n in range(3, 6)] + [('D', n) for n in range(4, 7)] + \
        [('G', 2), ('F', 4), ('E', 6), ('E', 7), ('E', 8)]

def main():
    tot = dict(conf=0, alg=0, e=0, e_cm_only=0, e_reg=0, e_pure=0, reg=0, hodge_reg=0,
               eis=0, eis_e=0, eis_e_reg=0)
    fails = []
    for typ, n in TYPES:
        rs = RS(typ, n)
        seen = set(); cnt = dict(alg=0, e=0, reg=0)
        for comps in extended_subsystems(rs):
            for i1, c1 in enumerate(comps):
                others = [c for j, c in enumerate(comps) if j != i1]
                rest = [r for c in others for r in c]
                sub1s = [s for s in subsets(c1) if s] if len(c1) <= 4 else [c1, c1[:1]]
                sub2s = list(subsets(rest)) if len(rest) <= 5 else [rest, rest[:1], [], rest[:2]]
                for s1 in sub1s:
                    h1 = principal_h(rs, s1)
                    for s2 in sub2s:
                        h2 = principal_h(rs, s2) if s2 else [Fr(0)]*rs.n
                        for cm in (False, True):
                            key = (tuple(h1), tuple(h2), cm)
                            if key in seen: continue
                            seen.add(key); tot['conf'] += 1
                            rec = analyse(rs, h1, h2, [Fr(0)]*rs.n, cm)
                            if rec is None: continue
                            tot['alg'] += 1; cnt['alg'] += 1
                            if not rec['singular']: tot['reg'] += 1; cnt['reg'] += 1
                            if rec['ehodge'] and not rec['singular']:
                                tot['hodge_reg'] += 1; fails.append(('T2h', typ, n, s1, s2))
                            if rec['epiece']:
                                tot['e'] += 1; cnt['e'] += 1
                                if cm:
                                    r0 = analyse(rs, h1, h2, [Fr(0)]*rs.n, False)
                                    if not r0['epiece']: tot['e_cm_only'] += 1
                                if not rec['singular']:
                                    tot['e_reg'] += 1; fails.append(('T2', typ, n, s1, s2, cm))
                                if not rec['impure']:
                                    tot['e_pure'] += 1; fails.append(('T1', typ, n, s1, s2, cm))
                        # Eisenstein: exponent nu on the centre of the Levi `rest`-complement
                    if not rest: continue
                    # nu = t * (fundamental coweight-like functional): value 1 on roots of
                    # c1 that are not in rest-span is too fiddly; use nu = t*h_rest-orth:
                    # functional vanishing on rest and on s1-subsystem, generic otherwise
                    for t in (Fr(1, 2), Fr(1, 4), Fr(1), Fr(3, 2)):
                        nu = central_functional(rs, s1 + rest, t)
                        if nu is None: continue
                        rec = analyse(rs, h1, [Fr(0)]*rs.n, nu, False)
                        if rec is None: continue
                        tot['eis'] += 1
                        if rec['epiece']:
                            tot['eis_e'] += 1
                            if not rec['singular']:
                                tot['eis_e_reg'] += 1; fails.append(('T2e', typ, n, s1, t))
        print(f"{typ}{n}: roots {len(rs.allr)}, algebraic {cnt['alg']}, E-piece {cnt['e']}, regular {cnt['reg']}")
    print("TOTAL", tot)
    print("failures", len(fails), fails[:5])

def central_functional(rs, simp, t):
    """functional on the root lattice vanishing on simp, normalised to take value t on
    some simple root outside span(simp); None if simp spans everything."""
    import itertools
    n = rs.n
    # solve: find vector f (values on simple roots) with sum f_i s_i = 0 for s in simp
    # use rational Gaussian elimination
    rows = [list(map(Fr, s)) for s in simp]
    # nullspace of rows
    M = [r[:] for r in rows]; piv = []; R = 0
    for c in range(n):
        p = next((i for i in range(R, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[R], M[p] = M[p], M[R]
        M[R] = [x / M[R][c] for x in M[R]]
        for i in range(len(M)):
            if i != R and M[i][c] != 0:
                M[i] = [M[i][k] - M[i][c]*M[R][k] for k in range(n)]
        piv.append(c); R += 1
    free = [c for c in range(n) if c not in piv]
    if not free: return None
    f = [Fr(0)]*n; f[free[0]] = Fr(1)
    for i, c in enumerate(piv): f[c] = -M[i][free[0]]
    # normalise so that the minimal nonzero |value| on roots equals t
    vals = [abs(sum(f[i]*r[i] for i in range(n))) for r in rs.pos]
    m = min(v for v in vals if v != 0)
    return [x * t / m for x in f]

if __name__ == '__main__':
    main()
