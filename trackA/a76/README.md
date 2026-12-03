# A-76: Kriz–Nordentoft horizontal p-adic L-function vs principle 16 (P)(c)

Scripts only (no Lean). Requires `cypari2` (PARI >= 2.15). `a76_tame*.py` import `eds.py`
from `bsd-research/trackB/b21/` (B-21 elliptic divisibility sequences); copy it next to the scripts.

- `a76_orderly.py CURVES p LMAX` — T-adic valuation of theta_l mod p (pushed to Z/p) for orderly vs Kato primes l.
- `a76_rlin.py ai p LMAX q1,q2,...` — tests whether c1(l) = kappa * dlog_l(r) for a fixed rational r supported on the q's (37a1: no solution with support <= 109).
- `a76_tame.py ai p LMAX A,B,d` — rank 1: c1(l) vs #E(F_l) * (tame Mazur–Tate height <P,P>_l).
- `a76_tame2.py ai p LMAX "P1;P2;..."` — rank r: c_r(l) vs #E(F_l) * det(tame MT height matrix).

Results (orderly l): 37a1 p=3 91/91, p=5 89/89; 389a1 p=3 98/98, p=5 85/85; 5077a1 p=5 90/90 (zero patterns all agree).
Runs: `python3 a76_tame.py "[0,0,1,-1,0]" 3 3000 0,0,1`, `python3 a76_tame2.py "[0,1,1,-2,0]" 3 3000 "[-1,1];[0,0]"`,
`python3 a76_tame2.py "[0,0,1,-7,6]" 5 4000 "[0,2];[1,0];[2,0]"`. Details: bsd-research/review/A-76-horizontal-padic-L.md.
