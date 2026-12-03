# H-43: sheet frame vs Jordan flag in the X-20 dictionary model.
# M = (+)_k Lambda/t^{c_k} (Lambda = k[[t]], k = GF(P)), sheet k <-> summand k.
# Checks: (1) the algebra A of maps induced on M/tM by End_Lambda(M) equals the
# pattern algebra {X : X[i][j] != 0 only if c_i <= c_j};
# (2) A-invariant subspaces of M/tM (enumerated over GF(2)-small field via
# all subspaces when s<=3, P=2) are exactly V_{<=c} = span{e_i : c_i <= c};
# (3) a sheet line e_j is A-invariant iff no other sheet i has c_i <= c_j.
import itertools
P = 2
def hom_basis(a, b):
    # Hom_Lambda(Lambda/t^a, Lambda/t^b): 1 -> t^j with j >= max(0, b-a), j < b
    return [j for j in range(max(0, b - a), b)]
def induced_algebra(c):
    s = len(c); mats = []
    for i in range(s):          # target summand i
        for j in range(s):      # source summand j
            for e in hom_basis(c[j], c[i]):
                X = [[0]*s for _ in range(s)]
                if e == 0: X[i][j] = 1   # nonzero on tops only if t^0
                mats.append(X)
    span = set()
    for X in mats:
        span.add(tuple(tuple(r) for r in X))
    pattern = {(i, j) for i in range(s) for j in range(s) if c[i] <= c[j]}
    got = {(i, j) for X in span for i in range(s) for j in range(s) if X[i][j]}
    return got == pattern, pattern
def all_subspaces(s):
    vecs = list(itertools.product(range(P), repeat=s))
    subs = set()
    for r in range(s + 1):
        for gens in itertools.combinations(vecs, r):
            S = {tuple([0]*s)}
            for g in gens:
                S = {tuple((x[k] + a*g[k]) % P for k in range(s)) for x in S for a in range(P)}
            subs.add(frozenset(S))
    return subs
def invariant(S, pattern, s):
    for (i, j) in pattern:
        for v in S:
            w = [0]*s; w[i] = v[j] % P
            # S must contain v + w (closure under elementary map E_ij)
            if tuple((v[k] + w[k]) % P for k in range(s)) not in S: return False
    return True
bad = 0; n = 0
for s in (1, 2, 3):
    subs = all_subspaces(s)
    for c in itertools.product(range(1, 4), repeat=s):
        n += 1
        ok, pat = induced_algebra(c)
        if not ok: bad += 1; print("pattern mismatch", c)
        inv = {S for S in subs if invariant(S, pat, s)}
        pred = set()
        for cut in set(c) | {0}:
            idx = [i for i in range(s) if c[i] <= cut]
            S = {tuple(v[k] if k in idx else 0 for k in range(s)) for v in itertools.product(range(P), repeat=s)}
            pred.add(frozenset(S))
        pred.add(frozenset(itertools.product(range(P), repeat=s)))
        if inv != pred: bad += 1; print("flag mismatch", c, len(inv), len(pred))
        for j in range(s):
            line = frozenset({tuple(a if k == j else 0 for k in range(s)) for a in range(P)})
            pred_line = all(not (c[i] <= c[j]) for i in range(s) if i != j)
            if (line in inv) != pred_line: bad += 1; print("line mismatch", c, j)
print("contact vectors:", n, "mismatches:", bad)
# Sch case: all c_k = 1 -> invariant subspaces only 0 and M/tM, but sheet frame has s lines.
