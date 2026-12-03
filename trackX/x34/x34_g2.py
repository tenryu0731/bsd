#!/usr/bin/env python3
"""X-34: non-tempered A-parameters of G2 built from rho_E (weight k), CM and non-CM.

Exact bookkeeping (no numerics):
  1. decompose g2 under SL2^L x SL2^S (dual long / short root SL2s, mutual centralizers);
  2. for the two families through SL2 x_{mu2} SL2
       "Sym3-type"  : Galois rho -> SL2^S, Arthur SL2 -> SL2^L  (Ad > Sym^3 rho (x) nu(2))
       "nu4-type"   : Galois rho -> SL2^L, Arthur SL2 -> SL2^S  (Ad > rho (x) nu(4))
     list the pieces h^1(E)(n) of Ad psi^*(1), the infinitesimal character, its singular roots,
     and the pieces entering Arthur's epsilon_psi (symplectic Galois part (x) even nu);
  3. for CM E split Sym^3 rho_E = Ind psi^3 (+) rho_E(-1) and redo the bookkeeping.
Convention (A-65): rho_E|.|^x <-> h^1(E)(1/2+x); x runs over the nu(d)-weights, and with
h^1(E)^vee = h^1(E)(1) the piece h^1(E)(n) of Ad psi gives h^1(E)(2-n) in Ad psi^*(1).
"""
from fractions import Fraction as Fr
from itertools import product

# G2 roots, alpha short, beta long; inner product (a,a)=1, (b,b)=3, (a,b)=-3/2
def ip(u, v):
    return Fr(u[0]*v[0]) + 3*Fr(u[1]*v[1]) - Fr(3, 2)*(u[0]*v[1] + u[1]*v[0])
pos = [(1,0),(0,1),(1,1),(2,1),(3,1),(3,2)]
roots = pos + [(-a,-b) for a,b in pos]
def pair(r, c):   # <r, c^vee>
    return 2*ip(r, c)/ip(c, c)
S, L = (1,0), (3,2)       # short root alpha, long root 3a+2b (orthogonal)
assert ip(S, L) == 0
wt = {r: (int(pair(r, S)), int(pair(r, L))) for r in roots}  # (h_S, h_L) eigenvalues

def decompose(weights):
    """weights: multiset of (a,b) incl. Cartan zeros; return list of (n_S, n_L) highest weights."""
    from collections import Counter
    W = Counter(weights); out = []
    while sum(W.values()):
        a = max(x for (x, y), m in W.items() if m)
        b = max(y for (x, y), m in W.items() if m and x == a)
        out.append((a, b))
        for i, j in product(range(-a, a+1, 2), range(-b, b+1, 2)):
            W[(i, j)] -= 1
            assert W[(i, j)] >= 0
    return sorted(out)

g2w = list(wt.values()) + [(0,0), (0,0)]
dec = decompose(g2w)
print("P1 g2 under SL2^S x SL2^L (highest weights (n_S, n_L)):", dec)
assert dec == [(0,2), (2,0), (3,1)]
print("   => g2 = sl2^L + sl2^S + V3^S (x) V1^L   [P1 holds]")
seven = [wt[r] for r in roots if ip(r, r) == 1] + [(0,0)]
print("   7 under SL2^S x SL2^L:", decompose(seven), " (V2^S + V1^S(x)V1^L)")

def lam(k, family):
    # infinitesimal character on the Cartan spanned by h_S,h_L:  Galois weight-k rho_inf -> (k-1)/2 h,
    # Arthur SL2 principal -> 1/2 h  (values as multiples of the eigenvalue of h)
    if family == "Sym3":   # Galois on S, Arthur on L
        return lambda a, b: Fr(k-1, 2)*a + Fr(1, 2)*b
    else:                  # nu4: Galois on L, Arthur on S
        return lambda a, b: Fr(1, 2)*a + Fr(k-1, 2)*b

print("\nP2 infinitesimal character: singular roots (h_S, h_L) by weight k")
P2 = {}
for fam in ("Sym3", "nu4"):
    for k in (2, 4, 6, 8):
        f = lam(k, fam)
        sing = sorted(w for w in wt.values() if f(*w) == 0)
        P2[(fam, k)] = sing
        print(f"   {fam:5s} k={k}: singular roots {sing if sing else 'none (regular)'}")
assert P2[("Sym3", 2)] == [(-1, 1), (1, -1)] and P2[("nu4", 2)] == [(-1, 1), (1, -1)]
assert not P2[("Sym3", 4)] and P2[("nu4", 4)] and not P2[("nu4", 6)]

# P3: pieces of Ad psi as (Galois part, nu(d)).  Galois parts for rho_E (weight 1 motive h^1(E)):
#   Sym^m rho_E for non-CM is irreducible; for CM Sym^2 = chi_K + Ind psi^{2}(.)  Sym^3 = Ind psi^3 + rho_E(-1).
def ad_pieces(family, cm):
    if family == "Sym3":
        sym2 = ["chi_K", "Ind psi^2"] if cm else ["Sym2 rho"]
        sym3 = ["Ind psi^3", "rho_E"] if cm else ["Sym3 rho"]
        return [(g, 1) for g in sym2] + [("1", 3)] + [(g, 2) for g in sym3]
    else:
        sym2 = ["chi_K", "Ind psi^2"] if cm else ["Sym2 rho"]
        return [(g, 1) for g in sym2] + [("1", 3), ("rho_E", 4)]

def twists(d):   # Tate twists 1/2 + x for x in nu(d) weights (|.|^x, x = (d-1)/2, ..., -(d-1)/2)
    return [Fr(1, 2) + Fr(d-1-2*i, 2) for i in range(d)]

symplectic = {"rho_E", "Sym3 rho", "Ind psi^3"}   # unitary normalisations, det = 1
print("\nP3/P4 E-pieces h^1(E)(n) of Ad psi^*(1) and epsilon_psi inputs")
P3 = {}
for fam, cm in product(("Sym3", "nu4"), (False, True)):
    pcs = ad_pieces(fam, cm)
    epieces = sorted({n for g, d in pcs if g == "rho_E" for n in twists(d)})
    # Ad psi^*(1): dual of h^1(E)(n) is h^1(E)(1-n), twisted by 1 gives h^1(E)(2-n)
    dual = sorted({2 - n for n in epieces})
    eps = [f"eps(1/2,{g})" for g, d in pcs if g in symplectic and d % 2 == 0]
    P3[(fam, cm)] = (dual, eps)
    print(f"   {fam:5s} {'CM ' if cm else 'nCM'}: pieces {pcs}")
    print(f"         h^1(E)(n) in Ad*(1): n in {[str(x) for x in dual] or '-'};  eps_psi = {' * '.join(eps)}")
assert P3[("Sym3", False)][0] == [] and P3[("Sym3", True)][0] == [1, 2]
assert P3[("nu4", False)][0] == [0, 1, 2, 3] and P3[("nu4", True)][0] == [0, 1, 2, 3]
assert P3[("Sym3", True)][1] == ["eps(1/2,Ind psi^3)", "eps(1/2,rho_E)"]
assert P3[("nu4", False)][1] == ["eps(1/2,rho_E)"]

# where do the singular roots sit?  For Sym3-type CM the h_S-weights +-1 of Sym^3 rho_inf are the rho_E(-1) part.
print("\n   singular roots (+-1,-+1) lie in V3^S (x) V1^L with h_S-weight +-1:")
print("     Sym3-type: the (z/zbar)^{+-1/2} part of Sym^3 rho_inf = rho_E part for CM, inside irreducible Sym^3 for non-CM")
print("     nu4-type : the middle nu(4)-weights +-1 times rho_inf weights -+1")
print("   => 'E-piece => singular' holds in both families; the converse fails (non-CM Sym3-type is singular, no E-piece).")

# P4: subregular G2(a1) and regular orbits: centralizer finite (S3) or trivial -> Galois part has finite image
print("\nP4 other non-tempered orbits: G2(a1) centralizer S3 (Artin parts only), regular: trivial -> no h^1(E).")
print("\nall assertions passed")
