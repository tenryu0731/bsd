# H-32: CCM-type truncated Weil quadratic form for L(E,s)

Own implementation (no code from Connes–Consani–Moscovici arXiv:2511.22755). Scripts only, no Lean.

- `ccm_lfun.py`: matrix of the Weil quadratic form Q(f) = sum_gamma m_gamma |f^(gamma)|^2 for L(E,s) in the basis e_n(x) = exp(2 pi i n x/L)/sqrt(L) on [-L/2, L/2], L = log(lambda^2).
- `q0.py`: normalization check against PARI zeros (relative error about 1e-10 for 27a and 389a1).
- `run_global.py <curve> <lambda^2>...`: minimal eigenvector without a parity restriction; real zeros of xi^ and shape comparison with Lambda(1+it)/t^k.
- `run_ccm.py`, `center_r2.py`, `checkR.py`: parity-restricted runs, the center for rank 2, and a check that D T - T D has rank 2 (the CCM matrix form).

Observed (numerical, convergence not proved): for analytic rank r >= 1 the global minimizer is odd, xi^ has one exact simple zero at the center, and xi^ approaches Lambda(1+it)/t^(r-1) (389a1, 9248 = y^2 = x^3 - 17x, 5077a1). The Weil form carries the multiplicity of a zero only as a weight, not in the spectrum.

Requirements: `pip install cypari2 mpmath`. Write-up: bsd-research/review/H-32-cm-o2.md (project files).
