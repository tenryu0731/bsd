# X-42 follow-up (written after seeing C3 in x42_gp3.out): how low ranks of two members bound dim U.
# Crude bound derived after the fact: dim U <= rk(Q1) + rk(Q2) + rad(W) (and permutations).
import random, sys
sys.path.insert(0, '.')
from x42_gp3 import randalt, span_U, rank
random.seed(7)
print("s rkW rkQ1 rkQ2 dimU bound=min over roles of (rk others + rad self)")
for s in (5, 7, 9):
    for rw in range(2, s, 2):
        for r1 in range(2, s, 2):
            for r2 in range(r1, s, 2):
                F = [randalt(s, rw), randalt(s, r1), randalt(s, r2)]
                _, d = span_U(F, s)
                rk = [rw, r1, r2]
                bound = min(min(s, rk[(i+1)%3] + rk[(i+2)%3] + (s - rk[i])) for i in range(3))
                flag = "" if d <= bound else "  <-- bound violated"
                print(s, rw, r1, r2, d, bound, flag)
