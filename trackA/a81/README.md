# A-81: embedding E[p] into a fixed motive K (numeric falsification test)

`embed_test.py` sieves the primes p for which E[p] could be a constituent of K[p]
(necessary condition: P_{E,l} | P_{K,l} mod p for all good l < LMAX),
for K = E (x) E' (x) w^j and Sym^2 E (x) w^j.  Pure Python, no PARI.

    python3 embed_test.py 3000 200 > embed_test.out

Result (2026-12-10): only p = 5 for E' = 11a1 (Eisenstein congruence, j in {0,-1});
Sym^2 only p = 2 (Frobenius twist in char 2) and p = 5 for 11a1.
Write-up: bsd-research/review/A-81-noncritical-embedding.md (project files).
