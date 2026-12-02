# X-22 stage 2: WWE-type hypothesis (F-37 note on WWE 1804.06400 lem. "goren and I principal"):
# T~ = T x_{T/I} Lambda  (add the reducible family = the t-axis as a component).
# Paper claim (X291): if T~ is Gorenstein then I = omega_T (Lambda-dual), hence mu(I) = type(T),
# and T Gorenstein & T~ Gorenstein => I principal => e <= 1 (lemma P).
# Check: for lines models, T~ = ring of the m points plus the point (1,0,...,0) (t-axis), since the
# kernel of T~ -> T restricted to the axis is t^2 Lambda = (axis part of I) when some quadric has c != 0.
# Prediction (before running): mu(I) == type(T) whenever T~ is Gorenstein (100% if the proof is right);
# 5 lines in A^4 (T Gor, Sch, e=2) always has T~ non-Gorenstein.
import random
from x22_lines import analyse
random.seed(2291)
rows = []
for (N, m) in [(2, 3), (2, 4), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7)]:
    for trial in range(3):
        pts = [[1] + [random.randint(-9, 9) for _ in range(N)] for _ in range(m)]
        r = analyse(pts, K=5 if N <= 3 else 4)
        rt = analyse(pts + [[1] + [0]*N], K=5 if N <= 3 else 4)
        typeT, typeTt = r["socle"], rt["socle"]
        rows.append((N, m, r["e"], r["sch"], typeT, typeTt, r["mu"]))
        print(f"N={N} m={m} trial={trial}: e={r['e']} Sch={r['sch']} type(T)={typeT} type(T~)={typeTt} mu(I)={r['mu']}")
bad = [x for x in rows if x[5] == 1 and x[6] != x[4]]
print("# rows with T~ Gorenstein but mu(I) != type(T):", bad)
print("# rows with T Gor & T~ Gor & Sch & e>=2:", [x for x in rows if x[4] == 1 and x[5] == 1 and x[3] and x[2] >= 2])
print("# rows with T Gor & Sch & e>=2 (T~ type shown):", [(x[0], x[1], x[5]) for x in rows if x[4] == 1 and x[3] and x[2] >= 2])
