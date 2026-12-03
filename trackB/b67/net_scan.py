"""B-67 part 2: scan of the graded 3-direction nets (how far U ∩ Sel(E/Q) goes beyond ceil(a/2)),
non-skew pencils (T4), b=0 weighted leading parts (T5), higher-order terms on a skew pencil (T6),
and a sympy cross-check over Q of T1/T2 via the Pfaffian kernel.  Predictions: log/B.md B780/B781."""
import random, sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from net_isotropy import *

def graded_run(dims, chars, rng, tr):
    best = -1; tot = []
    for _ in range(tr):
        r = run_graded(dims, chars, rng, 1)[0]
        if r and r[0] >= 2:
            best = max(best, r[1][0]); tot.append(r[0])
    return best, tot

if __name__ == '__main__':
    rng = random.Random(670)
    tr = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    W1, K, K2, F = (0, 0), (1, 0), (0, 1), (1, 1)
    print("== S1 scan T2 (weight, chi_K, chi_K'): a | (b,c,d) -> max dim U∩Sel(E/Q) over trials (extra lines only, dimU>=2); ceil(a/2); a")
    for a in range(1, 12):
        row = []
        for (b, c, d) in [(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0), (1, 1, 1), (2, 1, 0), (2, 2, 0), (2, 2, 1), (3, 3, 0), (3, 3, 1), (4, 4, 0)]:
            if (a+b+c+d) % 2 == 0: continue
            best, tot = graded_run((a, b, c, d), [W1, K, K2], rng, tr)
            row.append(f"({b}{c}{d}):{best if best >= 0 else '-'}")
        print(f"  a={a:2d} ceil={((a+1)//2)} | " + " ".join(row), flush=True)
    print("== S2 scan T2c (weight, chi_K, chi_K', chi_F) same format")
    for a in range(1, 12):
        row = []
        for (b, c, d) in [(1, 0, 0), (1, 1, 0), (1, 1, 1), (2, 1, 0), (2, 2, 0), (2, 2, 1), (3, 3, 0), (3, 3, 1)]:
            if (a+b+c+d) % 2 == 0: continue
            best, tot = graded_run((a, b, c, d), [W1, K, K2, F], rng, tr)
            row.append(f"({b}{c}{d}):{best if best >= 0 else '-'}")
        print(f"  a={a:2d} ceil={((a+1)//2)} | " + " ".join(row), flush=True)

    print("== T4 non-skew pencils xW+yA (generic rank n-1): n | dim U generic | dim U with constant left kernel (eta=0) | dim left-U")
    for n in [3, 5, 6, 7, 9]:
        g, s, sl = [], [], []
        for _ in range(tr):
            mats = [[[rnd(rng) for _ in range(n)] for _ in range(n)] for _ in range(2)]
            # make generic rank n-1: last row = random combination of the others with linear coefficients? simplest: zero
            # generic: replace last column by combination to force singularity is not linear; use (n-1) x n padded by zero row
            M0 = [row[:] for row in mats[0]]; M1 = [row[:] for row in mats[1]]
            # generic singular pencil: rows n-1 = rows 0..n-2 combined with constant coefficients c, rotated by a random invertible
            # constant left transform -> eta=0 case
            for M in (M0, M1): M[-1] = [0]*n
            B = span_of_values(lambda p: lin([M0, M1], p), 2, rng, n=n)
            s.append(len(B) if B else None)
            # generic Kronecker singular pencil with eps=eta: build L_eps (+) L_eps^T (+) regular, then random conj
            eps = (n-1)//2; reg = n - 1 - 2*eps
            P0, P1 = zeros(n), zeros(n)
            for i in range(eps):           # L_eps: eps x (eps+1), rows 0..eps-1, cols 0..eps
                P0[i][i] = 1; P1[i][i+1] = 1
            for j in range(eps):           # L_eps^T: (eps+1) x eps, rows eps..2eps, cols eps+1..2eps
                P0[eps+j][eps+1+j] = 1; P1[eps+j+1][eps+1+j] = 1
            for k in range(reg):
                P0[2*eps+1+k][2*eps+1+k] = 1; P1[2*eps+1+k][2*eps+1+k] = rnd(rng)
            S = [[rnd(rng) for _ in range(n)] for _ in range(n)]; T = [[rnd(rng) for _ in range(n)] for _ in range(n)]
            mul = lambda X, Y: [[sum(X[i][k]*Y[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
            Q0, Q1 = mul(mul(S, P0), T), mul(mul(S, P1), T)
            B2 = span_of_values(lambda p: lin([Q0, Q1], p), 2, rng, n=n)
            tr_ = lambda X: [list(r) for r in zip(*X)]
            B3 = span_of_values(lambda p: lin([tr_(Q0), tr_(Q1)], p), 2, rng, n=n)
            g.append(len(B2) if B2 else None); sl.append(len(B3) if B3 else None)
        print(f"  n={n}: Kronecker eps=eta: right {sorted(set(g), key=str)} left {sorted(set(sl), key=str)} | eta=0 (zero row): right {sorted(set(s), key=str)}")

    print("== T5 b=0 (Sel(E^D)=0), a odd: leading weighted part; 'W!=0': xW+Y*Q2 ; 'W=0': X^2*Q1+Y*Q2 (Y=y^2)")
    for a in [3, 5, 7, 9]:
        r1, r2 = [], []
        for _ in range(tr):
            Wm, Q1, Q2 = skew(a, rng), skew(a, rng), skew(a, rng)
            B = span_of_values(lambda p: lin([Wm, Q2], p), 2, rng, n=a); r1.append(len(B) if B else None)
            B = span_of_values(lambda p: lin([Q1, Q2], [p[0]*p[0] % Q, p[1]]), 2, rng, n=a); r2.append(len(B) if B else None)
        print(f"  a={a}: ceil(a/2)={(a+1)//2} | W!=0: dimU {sorted(set(r1), key=str)} | W=0: dimU {sorted(set(r2), key=str)}")
    print("== T5' W=0 with a general weighted-degree-2 part X^2*Q1 + X*Y*Q3 + Y^2*Q4 in (X, Y) with deg X = deg Y")
    for a in [3, 5, 7, 9]:
        r = []
        for _ in range(tr):
            Q1, Q3, Q4 = skew(a, rng), skew(a, rng), skew(a, rng)
            B = span_of_values(lambda p: lin([Q1, Q3, Q4], [p[0]*p[0] % Q, p[0]*p[1] % Q, p[1]*p[1] % Q]), 2, rng, n=a)
            r.append(len(B) if B else None)
        print(f"  a={a}: degree-2 skew matrix polynomial in 2 variables: dimU {sorted(set(r), key=str)} (pencil bound {(a+1)//2})")
