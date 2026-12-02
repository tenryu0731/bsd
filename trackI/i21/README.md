# I-21: alternating forms on V_p Sha (scripts only)

`i21_models.py` (exact rational arithmetic, sympy) checks the elementary lemmas of campaign I-21:

- T1 pencil lemma: bilinear words in symmetric forms H + c_i l l^T are symmetric.
- T2 three generic symmetric forms give a nonzero alternating word.
- T3 lemma V: for an alternating form B on S with radical R and a subspace P,
  dim S/P = dim(R/(R cap P)) + dim(Pbar cap Pbar^perp) mod 2.
- T4 toy worlds satisfying Howard (arXiv:1202.6343) Thm 4.2, Cor 4.3(d), Conj 4.4 with dim S/P odd.
- T5 Milnor-Wall check for unipotent isometries of a split quadratic space.
- T6 elliptic K3 with Picard number 19: the Hodge alternating form on the rank-3 transcendental
  lattice has a 1-dimensional irrational radical.

Run: `python3 -I i21_models.py` (output in `i21_models.out`, about 1 minute).
Notes are in the project files (bsd-research/review/I-21-alternating.md); no Lean in this campaign.
