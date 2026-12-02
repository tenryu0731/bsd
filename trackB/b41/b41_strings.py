#!/usr/bin/env python3
r"""B-41: transverse non-discreteness of reducible parameters (exact, combinatorial).

A discrete Arthur parameter psi = sum pi_i[d_i] (Gee-Taibi 1807.03988 Def. 2.5.2; Arthur)
has unitary chi-self-dual cuspidal pi_i, so for a FIXED cuspidal mu the mu-isotypic exponents
of Std o psi (in units of the cyclotomic twist, doubled to stay integral) form a union of
centered strings S_b = {b-1, b-3, ..., -(b-1)} with distinct b (distinctness of pairs).

Transverse (cyclotomic relative) direction at a non-pure point (A-50 lemma PC'): a piece with
exponent e whose polarization partner is a *different* piece (-e, e != 0) is moved to e+t and
its partner to -e-t (doubled: m -> m+2t, -m -> -m-2t).

Checks:
 T1  bound: in any union of centered strings of total size n every doubled exponent has |m| <= n-1.
     Hence the set of integers t keeping a string-union is finite (|m+2t| <= n-1).
 T2  minimal (SK / BC / Sp_2n pair = one S_2 string alone): only t in {0, -1} (t=-1 is the swap).
 T3  exhaustive search, all string unions of total size <= NMAX: list every (config, pair, t)
     with t not in {0, -m} (non-trivial recombination) that is again a union of DISTINCT strings.
 T4  p-adic neighbourhood: for every configuration of size n, t in p^N Z \ {0} with p^N > n
     never gives a string union (follows from T1; checked).
"""
from collections import Counter
from itertools import combinations
import sys

NMAX = 12

def string(b):
    return [b - 1 - 2 * j for j in range(b)]

def partitions_distinct(n, maxpart=None):
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield []
        return
    for b in range(min(n, maxpart), 0, -1):
        for rest in partitions_distinct(n - b, b - 1):
            yield [b] + rest

def partitions_any(n, maxpart=None):
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield []
        return
    for b in range(min(n, maxpart), 0, -1):
        for rest in partitions_any(n - b, b):
            yield [b] + rest

def multiset_of(bs):
    c = Counter()
    for b in bs:
        c.update(string(b))
    return c

def decompositions(c, distinct=True):
    """all lists of string lengths whose union is the multiset c"""
    n = sum(c.values())
    gen = partitions_distinct(n) if distinct else partitions_any(n)
    return [bs for bs in gen if multiset_of(bs) == c]

def main():
    out = []
    viol = 0
    # T1
    for n in range(1, NMAX + 1):
        for bs in partitions_any(n):
            for m in multiset_of(bs):
                if abs(m) > n - 1:
                    viol += 1
    out.append(f"T1 bound |m| <= n-1 over all string unions n<={NMAX}: violations {viol}")
    # T2
    sk = [t for t in range(-50, 51) if decompositions(Counter([1 + 2 * t, -1 - 2 * t]))]
    out.append(f"T2 minimal pair {{1+2t, -1-2t}}, t in [-50,50], string-union: t = {sk}")
    # T3
    recomb = []
    trivial_only = 0
    total_cases = 0
    for n in range(2, NMAX + 1):
        for bs in partitions_distinct(n):
            c = multiset_of(bs)
            pairs = sorted({m for m in c if m > 0})
            for m in pairs:
                for t in range(-(n + 2), n + 3):
                    if t == 0 or t == -m:
                        continue
                    total_cases += 1
                    d = Counter(c)
                    d[m] -= 1
                    d[-m] -= 1
                    d[m + 2 * t] += 1
                    d[-m - 2 * t] += 1
                    d = +d
                    dec = decompositions(d)
                    if dec:
                        recomb.append((tuple(bs), m, t, tuple(dec[0])))
                        if abs(m + 2 * t) > n - 1:
                            viol += 1
    out.append(f"T3 configs with distinct strings, n<={NMAX}: moves tested {total_cases}, "
               f"non-trivial recombinations {len(recomb)}")
    for r in recomb[:12]:
        out.append(f"   {list(r[0])} move pair +-{r[1]} by t={r[2]} -> {list(r[3])}")
    if recomb:
        smallest = min(sum(r[0]) for r in recomb)
        out.append(f"   smallest total size with a recombination: n = {smallest}")
        maxt = max(abs(r[2]) for r in recomb)
        out.append(f"   max |t| among recombinations: {maxt} (bound from T1: |m+2t| <= n-1)")
    # T4
    bad = 0
    for p in (2, 3, 5, 7):
        for n in range(2, NMAX + 1):
            N = 0
            while p ** N <= n:
                N += 1
            for bs in partitions_distinct(n):
                c = multiset_of(bs)
                for m in {m for m in c if m > 0}:
                    for k in (1, -1, 2, -2, 3):
                        t = k * p ** N
                        d = Counter(c)
                        d[m] -= 1; d[-m] -= 1
                        d[m + 2 * t] += 1; d[-m - 2 * t] += 1
                        if decompositions(+d, distinct=False):
                            bad += 1
    out.append(f"T4 t in p^N Z, p^N > n (p=2,3,5,7, |k|<=3): string unions found {bad}")
    out.append(f"TOTAL violations {viol + bad}")
    print("\n".join(out))
    return 0 if viol + bad == 0 else 1

if __name__ == "__main__":
    sys.exit(main())
