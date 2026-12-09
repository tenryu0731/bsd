# M-01: unit-root parameter test (script only, no Lean)

Campaign M-01 (2026-12-09): non-vanishing of the p-adic regulator of 389a1 via a Brumer-type route.
Write-up: bsd-research/review/M-01-brumer-389.md (project files).

- `u_test.py` / `u_test.out`: algdep test of PARI `ellpadics2` (unit-root slope, Katz E2 = -12u) for 389a1, 11a1, 37a1 (non-CM) and j=0,1728 CM curves.
- `cm2.py` / `cm2.out`: CM controls with j != 0, 1728 (49a1, conductor 256 j=8000, conductor 121 j=-32768). All rational.
- `frob.py`: cross-check of ellpadics2 against the unit eigenvector of `ellpadicfrobenius` for 389a1 (p = 5, 7, 11).

Requires cypari2 (PARI 2.19.1). Run with `python3 -I u_test.py` from this directory.
