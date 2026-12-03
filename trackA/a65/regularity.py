"""A-65: Eisenstein-type parameters rho_E (+) chi on GL_N.  Pure bookkeeping (exact rationals).

Conventions (unitary normalisation).  A block B|.|^x of a GL_N parameter has archimedean
exponents  e + x  (e in the exponents of B):  rho_E (weight-2 newform): {+1/2,-1/2};
weight-k form f_k: {+(k-1)/2, -(k-1)/2};  Hecke character of finite order (Artin): {0};
Arthur block nu(k): {(k-1)/2, ..., -(k-1)/2}  (Tate type).
Motives:  rho_E|.|^x  <->  h^1(E)(1/2+x);   |.|^y <-> Q(y).
Ad^*psi(1) contains h^1(E)(n) (x Artin) with  n in {3/2 + x - y, 3/2 + y - x}  for every
Tate-type exponent y of another block.  E(Q)(x)Q = H^1_mot(h^1(E)(1)) needs n = 1.

C1 (Lemma 'regular'): n = 1 occurs  <=>  an exponent of rho_E|.|^x coincides with a Tate-type
    exponent y  (infinitesimal character singular).  Check on all block configurations.
C2 (GL_3, P = P_{2,1}, Kostant): for lambda dominant (|lambda_i| <= 6) and w in W^P with the
    GL_2 part of w(lambda+rho) of difference 1 (weight 2), record u_0 = mean(GL_2) - GL_1 part and
    boundary degree 1 + l(w).  Prediction: u_0 never in {+1/2,-1/2}; degrees {1,3}.
C3 (control): same for weight-k forms, k = 3..6.  Prediction: u_0 = 1/2 (centre, critical) occurs
    exactly for k even >= 4 (H132 (5): 'weight 4 appears').
C4 (U(3) endoscopic, restriction to C^x):  (pi_{E,K} (x) mu) (+) chi with exponents (m+1/2, m-1/2, c),
    m, c in Z (mu conjugate-symplectic).  The twist psi = mu chi^{-1} has infinity exponent m - c.
    Finite-order psi (E(K)^psi piece) needs m - c = +-1/2 -> impossible with m,c in Z;  piece
    h^1(E_K)(x)psi(1) with psi Artin <=> c = m +- 1/2 <=> singular.  Check over a grid.
"""
from fractions import Fraction as Fr
import itertools

half = Fr(1, 2)

def nset(x, ys):
    out = set()
    for y in ys:
        out.add(Fr(3, 2) + x - y); out.add(Fr(3, 2) + y - x)
    return out

# ---------------- C1 ----------------
def c1():
    bad = 0; tot = 0; hit = 0
    shifts = [Fr(k, 2) for k in range(-9, 10)]
    tate_blocks = {'chi': [Fr(0)], 'nu2': [half, -half], 'nu3': [Fr(1), Fr(0), Fr(-1)],
                   'nu4': [Fr(3, 2), half, -half, Fr(-3, 2)]}
    for name, ex in tate_blocks.items():
        for x in shifts:
            for t in shifts:
                ys = [e + t for e in ex]
                n_has_1 = 1 in nset(x, ys)
                Eexp = {x + half, x - half}
                singular = any(y in Eexp for y in ys)
                tot += 1; hit += n_has_1
                if n_has_1 != singular: bad += 1
    print(f"C1: configurations {tot}, with E(Q)-piece {hit}, mismatches (n=1 <=> singular) {bad}")
    return bad

# ---------------- Kostant for GL_3 ----------------
def kostant_gl3(k_target, lam_range=6):
    """return list of (lambda, arrangement, l(w), u0, degree) where GL_2 block has difference k-1."""
    res = []
    rho = (1, 0, -1)
    for l1 in range(-lam_range, lam_range + 1):
        for l2 in range(-lam_range, l1 + 1):
            for l3 in range(-lam_range, l2 + 1):
                v = (l1 + rho[0], l2 + rho[1], l3 + rho[2])
                for perm in itertools.permutations(range(3)):
                    arr = [v[i] for i in perm]
                    if not arr[0] > arr[1]: continue          # Levi-dominant on GL_2 block
                    length = sum(1 for i in range(3) for j in range(i + 1, 3) if arr[i] < arr[j])
                    if arr[0] - arr[1] != k_target - 1: continue
                    u0 = Fr(arr[0] + arr[1], 2) - arr[2]
                    res.append(((l1, l2, l3), tuple(arr), length, u0, 1 + length))
    return res

def c2():
    r = kostant_gl3(2)
    us = sorted({x[3] for x in r}); degs = sorted({x[4] for x in r})
    centre = [x for x in r if abs(x[3]) == half]
    small = sorted({abs(x[3]) for x in r})[:3]
    deg_by_sign = sorted({(x[3] > 0, x[4]) for x in r})
    print(f"C2: weight 2, GL_3 P_(2,1): {len(r)} (lambda,w); |u0| smallest {small}; centre hits {len(centre)}; "
          f"degrees {degs}; (u0>0, degree) pairs {deg_by_sign}")
    return len(centre)

def c3():
    out = {}
    for k in range(3, 7):
        r = kostant_gl3(k)
        out[k] = sum(1 for x in r if x[3] == half)
        crit = sorted({x[3] for x in r if abs(x[3]) < Fr(k - 1, 2)})
        print(f"C3: weight {k}: (lambda,w) {len(r)}, centre u0=1/2 hits {out[k]}, critical-range u0 {crit}")
    return out

def c4():
    """m in 1/2+Z (mu conjugate-symplectic shifts rho_E exponents to integers), c in Z."""
    bad = 0; tot = 0; reg_fin = 0
    for m2 in range(-13, 14, 2):
        m = Fr(m2, 2)
        for c in range(-6, 7):
            ex = [m + half, m - half, Fr(c)]
            regular = len(set(ex)) == 3
            n1 = 1 in nset(m, [Fr(c)])          # piece h^1(E_K)(x)psi(1), psi = mu chi^-1 of exponent m-c
            tot += 1
            if n1 == regular: bad += 1          # want n1 <=> singular
            if regular and m - c == 0: reg_fin += 1   # finite-order psi: impossible since m-c in 1/2+Z
    print(f"C4: U(3) grid {tot}, mismatches (E(K)^psi piece <=> singular) {bad}; regular with finite-order psi {reg_fin}")
    return bad + reg_fin

if __name__ == '__main__':
    b1 = c1(); cen = c2(); o3 = c3(); b4 = c4()
    ok = (b1 == 0 and cen == 0 and all((o3[k] > 0) == (k % 2 == 0) for k in o3) and b4 == 0)
    print("ALL PREDICTIONS:", "HELD" if ok else "FAILED")
