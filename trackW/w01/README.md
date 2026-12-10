# W-01: p-admissible primes and Brandt class-set sizes

`admissible.py` lists, for 389a1 and K = Q(sqrt(-7)), the three smallest p-admissible primes
(Howard, Bipartite Euler systems, Def. 3.1.1; Kim arXiv:2203.12161 §2.4) for 5 <= p <= P,
and checks the elementary bound l >= (sqrt(p) - 1)^2 (W-01 "Lemma 可動").

Run: `pip install cypari2 && python3 admissible.py 3000` (about 1 minute).
Result (2026-12-10): 0 violations; median l_min/(p log p) = 1.17; mass lower bound of the
definite quaternion class set N*prod(l_i - 1)/12 is >= 3.4e6 already at p = 7.
Notes: bsd-research/review/W-01-gross-points.md (project files).
