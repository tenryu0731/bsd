# V-02 M2: modular degrees of rank-0 curves with #Sha = 25, 49 (conductor <= 5000)

- `lmfdb_sha25_rank0.json`, `lmfdb_sha49_rank0.json`: LMFDB ec_curvedata (rank 0, sha = 25 / 49, sorted by conductor, first 60).
- `moddeg.py` -> `moddeg.out`, `moddeg.json`: for each isogeny class, PARI `ellisomat` + `ellmoddegree` on every curve; checks whether p | (minimal degree in class).
- `sha275.py` -> `sha275.out`: analytic Sha of each curve in class 275.b.
- Result: 28 / 29 classes have p | degree of the optimal curve; exception 275.b (rational 5-isogeny, Sha = 25 only on the non-optimal 275.b1).
- Write-up: bsd-research/review/V-02-torsion-sha.md (project files).
