# B-21: the x_i^2 coefficients of derived Mazur–Tate elements come from the E_S(Q) rows of R_S

Test of the leading-term part of Mazur–Tate 1987 Conjecture 4 (Darmon 1994 Conj. 2.4:
theta_m = ±#Sha·J_S·R_S in I^r/I^{r+1}) at Kurihara primes l (p || #E(F_l), loc_l != 0), where
E_S(Q) = ker(E(Q) -> E(F_l) ⊕ ...) has index p in E(Q)⊗Z_p, so R_S is NOT the E×E height determinant.

- `eds.py`: normalised elliptic divisibility sequence V_n = d^{n^2-1} psi_n(P) mod l (double / double-add ladder).
  By Ayad's theorem d(nP) = d(P)|V_n| when P is nonsingular mod every prime (points are multiplied by the
  product of Tamagawa numbers first). `t_eds.py` checks against PARI.
- Tame l-part of the Mazur–Tate pairing (MT87 p.747, quoted in Portillo-Bobadilla arXiv:1709.01204 (18)):
  <P,Q>_l = d(P'+P)d(P'+Q)/(d(P')d(P'+P+Q)) mod l for Q reducing to O mod l. With P' = kP, Q = N P:
  <P, N P>_l = V_{k+1}V_{k+N}/(V_k V_{k+N+1}) (independent of k by Ward's relation).
- `b21a.py` (rank 2, data = B-13 outA): prediction
  [x^2] = C·u_l·a1·q(w)/δ^2, [xy] = -C·u_l·a1·H(w,w)/δ^2 (mod p), a1 = <x1, p x1>_l, q(w) = <w,w>_l,
  u_l = #E(F_l)/p, δ = det of the basis (x1, w); `ana.py` fits one C per curve.
  Result: 68/68 curves, 377 pairs, 0 failures (13502d2 uses B-15's corrected table outB15/A).
- `b21b.py` (rank 3, data = B-16 out/A.*.json): single theta_{l p^{n+1}}:
  R_S ∝ (-x a)·det(-x Q + y H|ker); pairs theta_{l1 l2 p^{n+1}}: R_S ∝ x1 x2 a1 a2 (-x1 q1(w) - x2 q2(w) + y H(w,w)),
  all other degree-3 coefficients 0. `ana3.py`: singles 329/329, pairs 881/881 (8,810 coefficients), the pair
  constant is -1 times the single constant in 47/47 groups ((-1)^{nu(m)}). For p = 3 the coefficient [x^3] is
  not defined (x^3 = 0 in F_3[Z/3]) and is excluded.
- Log: bsd-research/log/B.md B330–B335, handoff/B-21.md.
