# I-34 check: (T1) Deligne cohomology dims vs Gamma-factor zero orders; (T2) random weight -1 real Hodge
# structures: alpha: M_B^+ (x) R -> M_C/F^0 is an isomorphism (Lemma VD_inf).
# Predictions (logged in I300 before running): T1 center rows give 0/0 and no Gamma pole; weight<=-3 rows
# dim H^1_D == Gamma order; T2 rank == g in all trials.
import numpy as np, itertools
rng = np.random.default_rng(34)

def gamma_order(hodge, s0):
    # hodge: list of (p,q,sign) ; pairs p<q listed once with sign None; p==q with F_inf eigenvalue sign
    o = 0
    for p, q, e in hodge:
        if p < q:
            o += 1 if (s0 - p) <= 0 else 0                     # Gamma_C(s-p)
        elif p == q:
            d = 0 if e == (-1) ** p else 1                      # Gamma_R(s-p+d)
            x = s0 - p + d
            o += 1 if (x <= 0 and x % 2 == 0) else 0
    return o

def deligne(hodge, w, n):
    dimt = sum((1 if p < q else 1) * (2 if p < q else 1) * 0 for p, q, e in hodge)  # placeholder
    # dim M_dR/F^n = number of Hodge classes with p < n (pairs count both (p,q),(q,p))
    dimt = 0; plus = 0
    for p, q, e in hodge:
        if p < q:
            dimt += (1 if p < n else 0) + (1 if q < n else 0)
            plus += 1                                            # pair: one +1, one -1 eigen
        else:
            dimt += 1 if p < n else 0
            plus += 1 if e * (-1) ** n == 1 else 0
    return dimt, plus

motives = {
  'h1(E)':        (1, [(0, 1, None)]),
  'Sym2 h1(E)':   (2, [(0, 2, None), (1, 1, +1)]),
  'Sym3 h1(E)':   (3, [(0, 3, None), (1, 2, None)]),
  'h1(E)xh1(E2)': (2, [(0, 2, None), (1, 1, +1), (1, 1, -1)]),
  'ad0':          (0, [(-1, 1, None), (0, 0, +1)]),   # Sym2(1) as weight 0
  'h3 (Sym2 x h1)': (3, [(0, 3, None), (1, 2, None), (1, 2, None)]),
}
bad = 0
print("T1  motive  w  n  weight(M(n))  s0  dim t  d+  dimH0_D dimH1_D  GammaOrd  note")
for name, (w, hod) in motives.items():
    for n in range(-1, w + 4):
        wt = w - 2 * n
        if wt > -1: continue
        s0 = w + 1 - n
        dimt, plus = deligne(hod, w, n)
        h0, h1 = 0, dimt - plus                  # alpha injective for weight <= -1 (Lemma)
        g = gamma_order(hod, s0)
        if wt == -1:
            note = 'CENTER'; ok = (h1 == 0 and g == 0 and dimt == plus)
        elif wt == -2:
            note = 'near-center (Beilinson pole case, not asserted)'; ok = True
        else:
            note = ''; ok = (h1 == g and h1 >= 0)
        bad += (not ok)
        print(f"   {name:14s} {w} {n:2d} {wt:3d} {s0:3d} {dimt:3d} {plus:3d} {h0:3d} {h1:3d} {g:3d}  {note}{'' if ok else '  <-- MISMATCH'}")
print("T1 mismatches:", bad)

# T2: random weight -1 real Hodge structures with antiholomorphic involution
fails = 0; trials = 0
for g in range(1, 6):
    for _ in range(200):
        A = rng.normal(size=(g, g)) + 3 * np.eye(g)
        J = np.block([[np.zeros((g, g)), -np.linalg.inv(A)], [A, np.zeros((g, g))]])   # J^2=-1
        F = np.diag([1.0] * g + [-1.0] * g)                                            # FJ=-JF
        assert np.allclose(J @ J, -np.eye(2 * g)) and np.allclose(F @ J, -J @ F)
        # random change of basis to hide the normal form
        P = rng.normal(size=(2 * g, 2 * g)); Pi = np.linalg.inv(P)
        J2, F2 = P @ J @ Pi, P @ F @ Pi
        # weight -1: V_C = H^{-1,0} (+i eigen of J) (+) H^{0,-1}; F^0 = H^{0,-1} (-i eigenspace)
        ev, evec = np.linalg.eig(J2)
        Fm = evec[:, np.isclose(ev, -1j)]                        # F^0
        Bp = np.linalg.svd(F2 - np.eye(2 * g))[2][-g:].T          # basis of fixed space of F_inf (real)
        Mrk = np.linalg.matrix_rank(np.hstack([Bp.astype(complex), Fm]), tol=1e-8)
        trials += 1; fails += (Mrk != 2 * g)                       # alpha iso <=> M_B^+ + F^0 = V_C
print("T2 trials", trials, "failures", fails)
