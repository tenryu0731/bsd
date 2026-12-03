# A-75: what the two-variable leading form sees of T = H^-1 W

`a75_check.py` (sympy exact over Q, mpmath 60 digits; ~6 min) checks, for H symmetric (cyclotomic height),
W alternating (weight height), l = log_p:
- N1: det(xH+yW) = det H * det(x + yT), odd y-powers vanish (T lies in so(Sel,H)).
- N2: nilpotent T in so(H) all give the same leading form x^s det H, while Jordan type and dim U (Krylov space of A-74) vary.
- N3: residues of (xH+yW)^-1 l at the zero directions of the leading form are eigenvectors of T and span U (branch lemma, Kato version).
- N4: g/f with g = l^T adj(xH+yW) l is the moment generating function m_k = l^T T^k H^-1 l; Krylov Gram matrix is Hankel.
Write-up: bsd-research/review/A-75-operator-HinvW.md (project files).
