"""X-20: polarized 3-block GMA models over the regular ring T = k[[X,t]] with monomial ideals.

Exact combinatorics (no floating point, no truncation): monomial ideals are given by
their minimal generators (a,b) = X^a t^b.  Model hypotheses (log/X.md X272):
 (G) A_ij ideals, Chasles, A_ij A_ji in m ; (P) A_{rho,1}=A_{chi,rho}=J, A_{1,rho}=A_{rho,chi}=L,
 A_{1,chi}=U, A_{chi,1}=V ; (Irr) all nonzero ; (SK) I_tot subset (t) and t^n in I_tot ;
 (C) T/(I+X) = k[t]/t^N is Lambda_t-cyclic (automatic) ; (N) length M = N, where
 M = J / (L V + (I + X) J)  (a k[t]-module; X acts by 0).
Output: r = dim M/tM, Jordan type e of M as k[t]-module.  Sch^Sel in the model <=> e = (1^r).
"""
import itertools, sys
from collections import Counter

DEG = int(sys.argv[1]) if len(sys.argv) > 1 else 3

def minimize(gens):
    gens = set(gens)
    return frozenset(g for g in gens if not any(h != g and h[0] <= g[0] and h[1] <= g[1] for h in gens))

def mul(I, J):
    return minimize((a[0] + b[0], a[1] + b[1]) for a in I for b in J)

def add(I, J):
    return minimize(set(I) | set(J))

def member(m, I):
    return any(g[0] <= m[0] and g[1] <= m[1] for g in I)

def sub(I, J):  # I subset J
    return all(member(g, J) for g in I)

ONE = frozenset([(0, 0)])
MAXI = frozenset([(1, 0), (0, 1)])
Xi = frozenset([(1, 0)])

def all_ideals(deg):
    monos = [(a, b) for a in range(deg + 1) for b in range(deg + 1 - a)]
    out = set()
    for k in range(1, 4):
        for c in itertools.combinations(monos, k):
            out.add(minimize(c))
    return sorted(out, key=lambda I: (len(I), sorted(I)))

def quotient_monos(I, J, bound):
    """monomials of I not in J (J subset I), all with exponents < bound; None if infinite."""
    res = [(a, b) for a in range(bound) for b in range(bound) if member((a, b), I) and not member((a, b), J)]
    if any(a == bound - 1 or b == bound - 1 for a, b in res):
        return None
    return res

def jordan(monos):
    """k[t]-module spanned by monomials, t: (a,b)->(a,b+1) (zero if not in set)."""
    S = set(monos)
    heads = [m for m in S if (m[0], m[1] - 1) not in S]
    lens = []
    for a, b in heads:
        L = 0
        while (a, b + L) in S:
            L += 1
        lens.append(L)
    return tuple(sorted(lens))

def analyse(J, L, U, V, bound=40):
    I = add(mul(L, J), mul(U, V))
    # constraints
    if not (sub(mul(L, L), U) and sub(mul(U, J), L) and sub(mul(L, V), J) and sub(mul(J, J), V)):
        return None
    if not (sub(mul(L, J), MAXI) and sub(mul(U, V), MAXI)):
        return None
    if not all(g[1] >= 1 for g in I):          # I subset (t)
        return None
    tp = [g[1] for g in I if g[0] == 0]
    if not tp:                                  # t^n in I
        return None
    N = min(tp)
    den = add(mul(L, V), add(mul(I, J), mul(Xi, J)))
    q = quotient_monos(J, den, bound)
    if q is None:
        return None
    e = jordan(q)
    return dict(N=N, len=len(q), r=len(e), e=e, I=I)

def show(I):
    return "(" + ",".join(("X" + (f"^{a}" if a > 1 else "") if a else "") + ("t" + (f"^{b}" if b > 1 else "") if b else "") or "1" for a, b in sorted(I)) + ")"

if __name__ == "__main__":
    ids = all_ideals(DEG)
    print(f"monomial ideals with generators of degree <= {DEG}: {len(ids)}")
    stats = Counter()
    examples = {}
    for J, L in itertools.product(ids, ids):
        if not sub(mul(L, J), MAXI):
            continue
        for U in ids:
            if not (sub(mul(L, L), U) and sub(mul(U, J), L)):
                continue
            for V in ids:
                res = analyse(J, L, U, V)
                if res is None:
                    continue
                Nok = res["len"] == res["N"]
                deg = any(x >= 2 for x in res["e"])
                key = (res["r"], Nok, "degenerate" if deg else "SchSel")
                stats[key] += 1
                if key not in examples or len(show(J)+show(L)+show(U)+show(V)) < len(examples[key][0]):
                    examples[key] = (show(J)+" L="+show(L)+" U="+show(U)+" V="+show(V), res["e"], res["N"], show(res["I"]))
    for k in sorted(stats):
        print(f"r={k[0]} (N)={'yes' if k[1] else 'no '} {k[2]:10s}: {stats[k]:6d}  e.g. J={examples[k][0]}  e={examples[k][1]} N={examples[k][2]} I={examples[k][3]}")
