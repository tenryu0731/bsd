# D-03: rank-2 curves with nontrivial Sha, shape-of-lattice test (principle 34)

- `search2.py seed B4 B6 target Nlo Nhi q`: random general Weierstrass curves -> minimal model -> `ellrank` (r = R = 2) -> `ellsaturation` (primes <= 100) -> `ellheightmatrix` -> `ellanalyticrank` (L''(1)). Sha_an = L''(1)/2 * T^2 / (Omega * Reg * prod c). All curves with 2-descent Sha[2] (s > 0) are kept, s = 0 curves with probability q (column 12 = weight). Resumable (deterministic RNG). `run2.sh` = the 4-worker run used.
- `out/s.*.tsv`: columns key(minimal ainvs), N, analytic rank, s, #T, prod c, Omega, L''(1)/2, Reg, Sha_an, saturated generators, weight (stage-1 files s.1xx/2xx have no weight column and keep all rank-2 curves).
- `feat.py in out`: shape (LLL-reduced Gram: y = sqrt(Reg)/lambda_1, x), size, local, internal, reduction images for p < 50, a_p, p-adic Gram mod p (p = 3, 5, 7).
- `ana.py`, `ana_ks.py`: nested CV (does Sha add to shape prediction beyond Reg/size/local/internal?), residual tests, conductor halves, matched controls. Results in `ana3.out`, `ana_ks.out`.
- `iso.py`: Sha_an across the isogeny class (all Sha = 4 curves found have class size 1).
- Run analysis with `OMP_NUM_THREADS` set.

Result (log/D.md D10–D12 in the project files): 5,855 curves, 272 with genuine Sha = 4. Raw: Sha > 1 lattices are rounder (-0.47 sd), fully explained by small Reg / large N; Sha adds <= 0.003 R^2 to the shape after Reg + local structure. Null.
