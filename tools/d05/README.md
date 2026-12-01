# D-05: rank-3 curves with Sha = 4 vs Sha = 1 — p-adic height Gram mod p and real lattice shape (null)

Campaign log: `bsd-research/log/D.md` D30–D35, handoff `bsd-research/handoff/D-05.md`.

- `gen3.py seed X Y Nlo Nhi tag` — family G: y² = x³ + a₂x² + a₄x + a₆ through 3 random integral points (|x| ≤ X, |y| ≤ Y), minimal model, root number −1, N in range ⇒ rank ≥ 3. `ellrank` with the 3 points as hint; r = R = 3 and s > 0 (2-descent-visible Sha[2]) always get saturation, regulator, L‴(1)/6 and Sha_an; s = 0 only with probability `QS`. `run.sh` restarts it every `MAXC` curves (cypari2 memory growth).
- `padic3.py in out` — canonical p-adic height Gram (M₁ − s₂M₂) on the real-LLL basis for p in `PRIMES` (good ordinary, non-anomalous, p ∤ ∏c); k = min valuation, v(det) − 3k, rank mod p, kernel line; real successive minima (s₁ = λ₁/Reg^{1/3}, od = λ₁λ₂λ₃/Reg).
- `feat5.py` — covariates without L* (log|Δ|, log Ω, log j, sign Δ, bad/additive primes, naive height, reduction image). `ana3.py` — Mantel–Haenszel over (p, conductor half). `shape5.py padic feat [keys]` — shape regression.
- `search3.py` — quadratic-twist variant (rank 3 rate 0.3%, not used).
- `data/`: all.tsv (1,237 rank-3 curves: 378 Sha_an = 4, 859 Sha_an = 1), padic.out, feat5.out; split_1556.keys = exploratory part, new.keys = confirmation part.

Result: p-adic MH OR 1.06 (p = 0.67); real shape effect −0.3σ in the coarse model vanishes with size/local covariates (+0.16σ, p = 0.057; conductor halves disagree in sign). PARI 2.19.1 (cypari2). Numerical, single run, no independent recomputation.
