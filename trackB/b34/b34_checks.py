#!/usr/bin/env python3
"""B-34: two bookkeeping checks (no arithmetic data; pure counting).

(i)  LLSWW arXiv:2004.11510 section 4.4 (pro-bicyclic case, Theorem 4.4.3):
     for (chi, psi): G ->> A x B with A finite (A = Z/p^t), the coefficient ring R
     must be a nonzero quotient of A with a*|R| < p*|A|.  For the auxiliary-prime
     character chi_l, |A| = p^{v_p(l-1)}, so R = Z/p^s with s <= v_p(l-1): the mixed
     Massey products (chi_l^(a), lambda, psi^(b)) never have Z_p (or Q_p) coefficients.
     Over Q the S-ramified abelian pro-p group has Z_p-rank 1 (Kronecker-Weber), so
     there is no second Z_p-direction to replace chi_l.
(ii) Balakrishnan-Bianchi-Dogra arXiv:2604.20662 Lemma 4.9 / section 4.3:
     the global bound is a function of R = dim H^1_f(Q, V_pE) (Selmer rank = r + t),
     because E(V) is an extension of H^1_f(G_T, V) by V.  The rank-2 count 5 < 8 used
     for Lemma 4.10 is C(R+2,3) + dim H^1_f(Q, V(1)) with R = 2; with R = r + t, t >= 1
     it is >= 11 >= 8 and the determinantal relation is no longer forced.
"""
from math import comb

def vp(n, p):
    v = 0
    while n % p == 0:
        n //= p; v += 1
    return v

def part_i(p=3, bound=200):
    print(f"(i) p={p}: max coefficient ring Z/p^s for chi_l (s <= v_p(l-1)), first primes l < {bound}")
    primerange = lambda a, b: [n for n in range(max(a,2), b) if all(n % d for d in range(2, int(n**0.5)+1))]
    rows = []
    for l in primerange(2, bound):
        if l == p:
            continue
        t = vp(l - 1, p)
        if t == 0:
            continue
        # largest a with a*p^s < p^{t+1} for s = t (R = A): a < p
        rows.append((l, t, p - 1))
    for l, t, amax in rows[:12]:
        print(f"  l={l:4d}  v_p(l-1)={t}  R <= Z/{p}^{t}  (a <= {amax} when R = A)")
    print("  no l gives R = Z_p: the l-direction is finite; Q has a unique Z_p-extension.")

def part_ii():
    print("(ii) BBD Lemma 4.9 bound and the rank-2 count of section 4.3 as functions of R = r + t")
    H1fV1 = 1   # dim H^1_f(Q, V(1)) = 1 (assumption in BBD section 4.3 / 6.3)
    local = 8   # dim of the local target stated in BBD section 4.3
    print("   R   C(R+3,3)+1 (Lemma 4.9, S-units term 0)   C(R+2,3)+1 (cubic part, 4.3)   < 8 ?")
    for R in range(1, 6):
        full = comb(R + 3, 3) + H1fV1
        cubic = comb(R + 2, 3) + H1fV1
        print(f"  {R:2d}   {full:10d}                                {cubic:6d}                   {cubic < local}")
    print("  r = 2, t = 0: 5 < 8 (BBD).  r = 2, t = 1 (R = 3): 11 >= 8, relation not forced.")
    print("  no term depends on r separately from R: r enters only via J(Q) (x) Q_p = H^1_f(Q,V) in 4.3.")

if __name__ == "__main__":
    part_i()
    print()
    part_ii()
