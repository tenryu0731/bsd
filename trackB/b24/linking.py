"""B-24 stage 3: arithmetic 'helicity' from Morishita prime linking numbers.
H(X) = sum_{p!=q in P} b_p b_q (q/p) / sum b_p^2, b_p = a_p/sqrt(p), P = primes p<=X, p=1 mod 4, p∤N.
Control T(X) = (sum b_p)^2 / sum b_p^2.  Null: random signs on a_p (same |a_p|).
Usage: python3 linking.py [X]
"""
import sys, numpy as np, cypari2
pari = cypari2.Pari(); pari.allocatemem(2*10**9)
X = int(sys.argv[1]) if len(sys.argv) > 1 else 10**5
CURVES = [("11a1",0),("37b1",0),("37a1",1),("43a1",1),("389a1",2),("433a1",2),("5077a1",3),
          ("234446a1",4)]
AINV = {"11a1":[0,-1,1,-10,-20],"37b1":[0,1,1,-23,-50],"37a1":[0,0,1,-1,0],"43a1":[0,1,1,0,0],
        "389a1":[0,1,1,-2,0],"433a1":[1,0,0,0,1],"5077a1":[0,0,1,-7,6],"234446a1":[1,-1,0,-79,289]}
ps = np.array([int(p) for p in pari.primes(pari.primepi(X)) if int(p) % 4 == 1], dtype=np.int64)
# Legendre matrix S[i,j] = (ps[j] / ps[i]) via Euler's criterion, vectorised
def powmod(b, e, m):
    r = np.ones_like(b); b = b % m
    while e:
        if e & 1: r = (r * b) % m
        b = (b * b) % m; e >>= 1
    return r
n = len(ps); S = np.zeros((n, n), dtype=np.int8)
for i, p in enumerate(ps):
    v = powmod(ps.copy(), (int(p) - 1) // 2, int(p))
    S[i] = np.where(v == 1, 1, np.where(v == 0, 0, -1))
assert (S == S.T).all()  # reciprocity for p,q = 1 mod 4
np.fill_diagonal(S, 0)
Sf = S.astype(np.float64)
rng = np.random.default_rng(20261201)
print(f"X={X} #P={n}")
for name, r in CURVES:
    E = pari.ellinit(AINV[name]); N = int(pari.ellglobalred(E)[0])
    a = np.array([int(pari.ellap(E, int(p))) if N % int(p) else 0 for p in ps], dtype=np.float64)
    b = a / np.sqrt(ps)
    den = (b * b).sum()
    H = b @ Sf @ b / den
    T = b.sum() ** 2 / den
    w = a * np.log(ps) / ps                      # explicit-formula weights
    C = w.sum() / (0.5 * np.log(X))              # Mestre-type bias, ~ -(r - 1/2) up to O(1/log X)
    H2 = w @ Sf @ w / (w * w).sum()
    null = []
    for _ in range(200):
        bb = b * rng.choice([-1.0, 1.0], size=n)
        null.append(bb @ Sf @ bb / (bb * bb).sum())
    null = np.array(null); z = (H - null.mean()) / null.std()
    null2 = []
    for _ in range(200):
        ww = w * rng.choice([-1.0, 1.0], size=n)
        null2.append(ww @ Sf @ ww / (ww * ww).sum())
    null2 = np.array(null2); z2 = (H2 - null2.mean()) / null2.std()
    print(f"{name:9s} r={r} C={C:7.3f} T={T:7.3f} H={H:7.3f} (null {null.mean():6.3f}±{null.std():5.3f}, z={z:5.2f})"
          f" H2={H2:7.3f} (null {null2.mean():6.3f}±{null2.std():5.3f}, z={z2:5.2f})")
