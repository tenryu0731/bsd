# A-58: multiplicity one over a division ring (scripts)

Campaign A-58 (`bsd-research/review/S-55-tickets.md` §1, write-up `bsd-research/review/A-58-division.md`).
Lean: `trackB/BsdB/DivisionMultiplicity.lean`.

- `schur_examples.py` / `.out`: the Schur algebra of the faithful 2-dimensional representation of the dicyclic
  group Dic_n (Q8 = Dic_2) is the quaternion algebra (t^2 - 4, -1) over F = Q(z_2n)^+. Local Hilbert symbols in PARI.
  For n <= 30 the local index over Q_p is 2 at a finite p only for n = 2 (p = 2) and n = q^k with q ≡ 3 mod 4
  (p = q: Dic_3, 7, 9, 11, 19, 23, 27); always 2 at every real place.
- `dic3_fields.py` / `.out`: Dic3 fields L = (S3-closure of a cubic with resolvent Q(sqrt 5)) . Q(zeta_5),
  unramified at 3. First: cubic disc 5780 = 2^2 5 17^2, L of degree 12 with disc supported on {2, 5, 17},
  Galois group with element orders [1,2,3,3,4^6,6,6] (= Dic3).
- `ordinary_curves.py` / `.out`: curves good ordinary at 3 with conductor prime to 2·5·17
  (11a1, 19a1, 43a1, 389a1, 433a1; 37a1 and 5077a1 are supersingular at 3).

Run: `python3 <script>.py` (needs `pip install cypari2`; seconds each).
