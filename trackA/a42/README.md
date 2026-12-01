# A-42: n >= ceil(r/2) for the p-adic closure of Gamma in the G_m^r-extension G of E

Exponent bookkeeping for the interpolation-determinant proof (project notes: bsd-research/review/A-42-interpolation.md).
Exact rational / integer arithmetic only; the transcendence argument itself is on paper (self-written, unrefereed,
depends on the zero estimate "theorem Z" of B-31 and on standard facts about Neron biextension metrics).

- `count.py` / `count.out`: (P1) contradiction iff n < r/2 (r <= 200), (P2) letting T0 grow never helps,
  (P3) minimal total degree of L distinct monomials, table of the resulting corank bounds.
