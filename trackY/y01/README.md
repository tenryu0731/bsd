# Y-01: machine search for counter-models to closed principles (scripts only)

Exact finite-field computations (F_3, F_5, F_7). No Lean. Report: bsd-research/review/Y-01-machine-search.md (project files).

- `gf.py` — small exact linear algebra over F_p.
- `c1_lemmaU.py p nmax nrand` — H-39 Lemma U (a)(b).
- `c4_pencil.py p n samples` — alternating pencils: U isotropic (B-66), dim U = eps+1 <= ceil(n/2) (B-67), A-77 "unique half".
- `c7_bordered.py p n samples` — A-77 bordered Pfaffian: U^perp = ker beta, dim U = rank beta.
- `c9_orth.py q n {o1,o2,sp}` — full enumeration of O(n,F_q)/Sp(n,F_q): parity identities (principles 18, 37 (6)), codimension of multiplicity strata (geometric vs algebraic).
- `c12_carriers.py q n` — all 2^16 axiom sets: minimal sets forcing a nilpotent N to vanish (finite shadow of principle 38 (1)).
- `c12b_verify.py q n trials` — independent randomized model finder that tries to break those sets in larger (n, q).

Result: 0 counterexamples; principle 37 (6) codimension k(k-1)/2 holds for geometric multiplicity only (algebraic multiplicity: floor(k/2)); no forcing set outside the D/A/P types.
