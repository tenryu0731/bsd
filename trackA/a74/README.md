# A-74: relaxed (non-self-dual) families through E need no partner Selmer

Detail: bsd-research/review/A-74-relaxed-families.md (project files). Log: log/A.md A770–A772.

- `relaxed_lines.py` — E1–E5: span U of extra lines for relaxed cyc / cyc+wt / 3 directions / self-dual control / alternating-only (exact mod 2^61−1).
- `degenerate.py`, `table.py`, `scan.py` — degenerate heights; empirical rule dim U = min(s, rk W + 1, rk W + rk H − s + 2).
- `krylov.py` — Lemma Krylov: U = span{(H⁻¹W)^k H⁻¹ℓ} (28/28).
- `crosscheck_sympy.py` — independent check over ℚ (22/22, needs sympy).

Scripts only (no Lean). The wall does not move: positions are functions of heights (principle 23), points need O1_p (principle 38).
