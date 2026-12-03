# F-70: audit checks (scripts only, no Lean)

Report: `bsd-research/review/F-70-audit.md` (project files). Requires `cypari2` (`pip install cypari2`, PARI 2.19.1)
and `eds.py` from `trackB/b21/` (project files) next to the scripts.

- `f70_tame.py ai p LMAX "P1;P2;..."` — A-76 check with an independent tool: the tame Mazur–Tate height h_l
  computed WITHOUT elliptic divisibility sequences, from the exact global multiple Q = nP (n = order of P mod l),
  the product formula and the canonical local height on E_1(Q_l): h(P) = chi_l(-A/B)/n^2 for x(Q)=A/D^2, y(Q)=B/D^3
  (Tamagawa numbers 1). Compares with the EDS height (ratio constant 1/2 mod p) and with c_r(theta_l) vs #E(F_l)*det.
  Results: 37a1 p=3 91/91 (zero type 129/129), p=5 89/89 (106/106); 389a1 p=3 98/98 (131/131), p=5 85/85 (105/105);
  5077a1 p=5 51/51 (62/62) for l < 2000.
- `f70_lin.py` — B-72 tame local complex with the Fox term c*N (72/72 give (d,2d,d)); X-42 bordered-Pfaffian
  equivalence with U = span of generic radical lines (6/6; including kernels of special members breaks it for C3);
  I-38 stabiliser Lie algebra dimensions (6,2,3,12,0) and fixed vectors (0,0,1,0,4).
