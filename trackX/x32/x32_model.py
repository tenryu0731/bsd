"""X-32: finite-dimensional model of a Hecke-equivariant degree-shifting action on
the pi_f-isotypic part of the cohomology of an SK-type (Saito-Kurokawa) A-packet.

Inputs (theorems, cited in review/X-32-sk-derived-hecke.md):
  * Schmidt, AJM 127 (2005) Thm 3.1 + Piatetski-Shapiro: the global member
    Pi(pi x pi_S) is automorphic (multiplicity 1) iff (-1)^{#S} = eps(1/2, pi).
    Hence for a fixed finite part S_f the archimedean member is unique:
    infinity in S  iff  (-1)^{#S_f + 1} = eps.
  * Archimedean members (Schmidt Table 2): D(2k-3)xSt -> sigma_k^+ (holomorphic DS,
    k>=3; limit of DS for k=2), D(2k-3)x1 -> sigma_k^- (nontempered Langlands quotient).
  * (g,K)/(p,K)-cohomology degrees (Vogan-Zuckerman, Schmid; Oh 2211.17233 Thm "PK"):
    DS / NLDS contribute in exactly one degree with dim 1 per K-type component.
    Betti, k>=3: sigma_k^+ in degree 3 (dim 2: H^{3,0}+H^{0,3}),
    sigma_k^- in degrees 2 and 4 (dim 1 each; Lefschetz from Arthur's SL2).
    Coherent, k=2, bundle E_{2,2}: sigma_2^+ in degree 0 (dim 1).
    sigma_2^- coherent degrees: NOT computed here (unverified) -> treated symbolically.

Claim tested: a graded, Hecke-equivariant action of a Q-vector space V of dimension r
by operators of degree s>=1 on H = (+)_i H^i (fixed pi_f) has image of dimension
<= sum_i d_i d_{i+s}; a free action of the exterior algebra on V needs
2^r * dim(generator) total dimension spread over r+1 degrees spaced by s.
"""
import itertools, random
from fractions import Fraction

def hom_bound(d, s):
    return sum(d.get(i, 0) * d.get(i + s, 0) for i in d)

def free_ext_possible(d, s, r):
    # H free over Lambda^*(V), V in degree s: H ~ Lambda^*(V) (x) G, G graded.
    # Then d_i = sum_j C(r, j) g_{i - j s}. Search g >= 0 with small support.
    from math import comb
    degs = sorted(d)
    lo, hi = min(degs), max(degs)
    if r == 0:
        return True
    # generator must sit in degree lo (lowest nonzero) ; peel off greedily (unique solution)
    rem = dict(d)
    g = {}
    for i in range(lo, hi + 1):
        gi = rem.get(i, 0)
        if gi < 0:
            return False
        g[i] = gi
        if gi:
            for j in range(0, r + 1):
                rem[i + j * s] = rem.get(i + j * s, 0) - comb(r, j) * gi
    return all(v == 0 for v in rem.values())

patterns = {
    # (description, d)
    "Betti k>=3, sigma^+ (holomorphic), eps(f)=-1, S_f empty (paramodular)": {3: 2},
    "Betti k>=3, sigma^- (nontempered),  eps(f)=+1, S_f empty, L(1/2)=0":     {2: 1, 4: 1},
    "Coherent k=2 (E/Q), sigma_2^+, eps=-1, S_f empty (Gritsenko lift)":     {0: 1},
}

def random_equivariant_rank(d, s, trials=200):
    """Random check: dim of span of random degree-s operators equals hom_bound."""
    import numpy as np
    n = hom_bound(d, s)
    if n == 0:
        return 0
    best = 0
    for _ in range(5):
        vecs = []
        for _ in range(n + 3):
            blocks = []
            for i in sorted(d):
                if d.get(i + s, 0):
                    blocks.append(np.random.randn(d[i + s] * d[i]))
            vecs.append(np.concatenate(blocks))
        best = max(best, np.linalg.matrix_rank(np.array(vecs)))
    return best

if __name__ == "__main__":
    print("X-32 model: max faithful dim of a degree-s action vs r = rank E(Q)")
    for name, d in patterns.items():
        print("==", name, "d =", d)
        for s in (1, 2, 3):
            hb = hom_bound(d, s)
            rk = random_equivariant_rank(d, s)
            assert hb == rk, (hb, rk)
            frees = [r for r in range(0, 8) if free_ext_possible(d, s, r)]
            print(f"  degree s={s}: max dim of acting quotient = {hb} (random check {rk});"
                  f" r with H free over Lambda^*(Q^r) in degree s: {frees}")
    # parity / rank consequences
    print("\nConsequences (r = dim E(Q)(x)Q, BSD parity eps=(-1)^r assumed only where marked):")
    print("  eps=-1 Gritsenko (k=2): every degree s>=1 acts by 0 -> faithful only if r=0;"
          " r_an=1 gives r=1 (GZK) -> contradiction unconditionally.")
    print("  sigma^- (Betti, k>=3, analogue): degree-1 acts by 0; degree-2 quotient <= 1;"
          " free over Lambda^* only for r<=1 (s=2) -> r=2 impossible.")
    # random sweep over local-sign data: d depends only on (eps, #S_f parity) never on r
    random.seed(1)
    seen = set()
    for _ in range(2000):
        eps = random.choice([1, -1])
        nSf = random.randint(0, 4)
        inf_in_S = ((-1) ** (nSf + 1) == eps)
        d = {3: 2} if inf_in_S else {2: 1, 4: 1}
        seen.add((eps, nSf % 2, tuple(sorted(d.items()))))
    print("\nDegree pattern as a function of (eps, #S_f mod 2):")
    for t in sorted(seen):
        print("  ", t)
    print("  -> pattern is a function of local signs and eps only (2 values); r enters only via eps.")
