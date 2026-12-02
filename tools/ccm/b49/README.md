# B-49: Weil quadratic form of L(E,s) with derivative (jet) terms

Scripts only, no Lean. Reuses `../h32/ccm_lfun.py` (H-32). Run from this directory; `pip install cypari2 mpmath`.

- `jetform.py`: matrix of Q^(j)(f) = QW(x^j f) = sum_gamma m_gamma |f^^(j)(gamma)|^2 from the prime side of the explicit formula, in the H-32 basis e_n on [-L/2, L/2] (closed-form autocorrelations, Gauss-Legendre for the archimedean integral, 40 digits).
- `check0.py`: j = 0 agrees with H-32 `build()` to 3e-30. `check1.py`: j = 0, 1 against the zero sum (PARI zeros T <= 400) for a cos^2 bump, relative 1e-12.
- `run_jet.py <curve> <lambda^2>...`: candidate forms C0 = QW, C1 = QW(f) + QW(xf), C2 = QW - r'|f^(0)|^2 (r' = 0..4), C3 = QW - r|f^(0)|^2 + sum_{j<r} |f^(j)(0)|^2/j!^2 (r inserted by hand). Outputs `run_*.out`.

Observed (numerical, convergence not proved): C1 gives an even minimizer with a center zero of order 2 for both 37a1 (r = 1) and 389a1 (r = 2); r enters only as a weight. C2 is >= 0 exactly for r' <= r and about -7 for r' = r + 1 (all four curves). C3 puts order r at the center only because r is an input; the smallest eigenvalue stays simple. Write-up: bsd-research/review/B-49-jetform.md (project files).
