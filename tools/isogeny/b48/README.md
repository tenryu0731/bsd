# B-48: quadratic twists of an isogeny class (scripts only)

Numerical falsification test for campaign B-48 (research notes: `bsd-research/review/B-48-twist-isogeny.md`, log B590–B591).

- `find_base.py`: base curves y² = x³ + ax² + bx with analytic rank 2 (and rank-0 controls).
- `twistlocal.py DMAX [refine]`: for each base E and squarefree d (2 ≤ |d| ≤ DMAX), Δk(d) = ord₂ Q(φ^d) − ord₂ Q(φ), with Q(φ) = ellbsd(E)/ellbsd(E′) for the 2-isogeny φ with kernel (0,0).
  - P1: Δk is constant on classes of d with the same local key (sign, class in ℚ₂^×/squares, Legendre symbols at odd p | N, multiset of (#E[2](F_p), #E′[2](F_p)) for p | d, p ∤ 2N).
  - P2: explicit contribution δ_p = [(a²−4b | p) = 1] − [(b | p) = 1] for p | d, p ∤ 2N; the coarse key (`twistlocal.out`) fails only at p | gcd(N, d); with `refine` (adds (d/p | p) there) there are 0 violations (`twistlocal_refine.out`).
  - P3: (−1)^Δk = w(E^d)·w(E).
- Requires cypari2 (PARI 2.19.1 used). Not a proof; this is a test of locality of the twist correction.
