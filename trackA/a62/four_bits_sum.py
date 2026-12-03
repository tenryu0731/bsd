"""A-62 supplement: the t >= 1 world realises all 16 combos (AS-32_W, AS-33_W, AS-58, AS-59).
Orthogonal-sum construction (GF(3)):  M = M1 (+) M2,  M1 = F^4 semisimple with b1 = [[h_W, I],[I, 0]],
W = first two coordinates, c1 = (0, l)  (so h|_W = h_W, lam|_W = l);  M2 a small Jordan module carrying
the Selmer-side pattern, orthogonal to M1.  The enumeration in four_bits.py capped dim S <= 3,
which is too small for the four combos with dim W = 2 and AS-32_W false (dimension, not a relation).
"""
import itertools
from four_bits import jordan_N, nullspace, bits_on, module_bits, rank_mod
p = 3
W_side = {(1, 1): ([[1, 0], [0, 1]], [1, 0]), (1, 0): ([[1, 0], [0, 0]], [0, 1]),
          (0, 1): ([[1, 0], [0, 0]], [1, 0]), (0, 0): ([[0, 0], [0, 0]], [1, 0])}
# Selmer side: (partition of M2, c2 in Jordan coordinates (top of a block = first basis vector))
S_side = {(1, 1): ([], []), (1, 0): ([2], [1, 0]), (0, 1): ([2], [0, 0]), (0, 0): ([2, 2], [1, 0, 0, 0])}
def block_form(part):
    n = sum(part); B = [[0]*n for _ in range(n)]; pos = 0
    for m in part:
        for i in range(m): B[pos+i][pos+m-1-i] = 1      # b(N^i e, N^j e) = [i+j = m-1]
        pos += m
    return B
bad = 0; rows = []
for (a, b_), (hW, l) in W_side.items():
    for (A, Bb), (part2, c2) in S_side.items():
        n2 = sum(part2); n = 4 + n2
        N = [[0]*n for _ in range(n)]; N2 = jordan_N(part2) if part2 else []
        for i in range(n2):
            for j in range(n2): N[4+i][4+j] = N2[i][j]
        B = [[0]*n for _ in range(n)]
        for i in range(2):
            for j in range(2): B[i][j] = hW[i][j]
            B[i][2+i] = B[2+i][i] = 1
        B2 = block_form(part2) if part2 else []
        for i in range(n2):
            for j in range(n2): B[4+i][4+j] = B2[i][j]
        assert rank_mod(B, p) == n
        c = [0, 0] + list(l) + list(c2)
        K = nullspace(N, p, n)
        Wb = [[1 if k == i else 0 for k in range(n)] for i in range(2)]
        as58, as59, as28 = module_bits(N, c, p, n)
        w32, w33, w13, _, ok, _, _ = bits_on(Wb, B, c, p, 1)
        got = (int(w32), int(w33), int(as58), int(as59)); want = (a, b_, A, Bb)
        if got != want or not ok: bad += 1
        rows.append((want, got, part2, len(K)))
for want, got, part2, s in rows: print("want", want, "got", got, " M2 partition", part2, " dim S", s)
print("bad", bad, "of", len(rows))
