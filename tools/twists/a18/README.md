# A-18: Galois-conjugate twists at depth 1

Numerical falsification test for "GIAO" for Dirichlet twists L(E, chi, s), chi of order k with phi(k) = 4.

- `search.py curves.txt Q out`: for each curve, prime conductors q < Q and k in {5, 8, 10, 12}, decides L(E, chi, 1) = 0 exactly with modular symbols (PARI `msfromell`/`mseval`; even chi uses the + symbol, odd chi the - symbol).
- `verify.py`: for every hit, computes |L^(d)(E, chi^s, 1)| (d = 0, 1, 2) for all s in (Z/k)^x with `lfuntwist`, 38 digits, and `lfuncheckfeq`.
- Result (PARI 2.19.1, 2026-12-01): 87 hits (k=5: 32, 8: 15, 10: 17, 12: 23) over 16 curves with q < 3000; in all 87 the analytic order is 1 for all 4 conjugates (min |L'| = 0.25, functional-equation check <= 2^-118).

Log: bsd-research/log/A.md A223.
