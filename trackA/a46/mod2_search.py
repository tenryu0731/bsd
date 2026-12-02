"""A-46 (A493): X-only counterexample to the square MCC_G(r) via M = T_Y(A).
Compression of M  <=>  rational w, v != 0 with iota_v (Y^T w) = 0 (coefficient of each a_jk),
i.e. the 3-form Y^T w has a kernel vector (r = 5: the bivector dual to Y^T w is decomposable,
a point of the genus-one quintic P^4 ∩ G(2,5)).  Descent: if all solutions mod 2 have w = 0 or
v = 0, there is no rational solution (scale to integers; if w = 0 mod 2 halve w, etc.).
We search Y in {0,1}^{r x C(r,3)} with no solution mod 2 (exhaustive over F_2^r x F_2^r).

Prediction (06:00Z): for r = 5 a random 0/1 matrix Y works with probability ~ e^{-4.7} ~ 1%
(expected number of decomposable vectors in a random 5-dim subspace of Lambda^2 F_2^5 is
31*155/1023); found within 2000 tries 95%.  r = 6, 7: found 80%.
"""
import itertools, random, sys

def triples(r): return list(itertools.combinations(range(r), 3))
def pairs(r): return list(itertools.combinations(range(r), 2))

def beta_coeffs(r, Y):
    """beta_{jk}(w, v) = sum_{a, i} w_a v_i Y[a][t] sign, t = sorted(i,j,k); returns for each
    pair (j,k) the list of (a, i, sign*Y[a][t]) with nonzero coefficient (over Z)."""
    T = triples(r); idx = {t: n for n, t in enumerate(T)}
    out = {}
    for (j, k) in pairs(r):
        terms = []
        for i in range(r):
            if i in (j, k): continue
            t = tuple(sorted((i, j, k)))
            # (v ^ A)_t = v_{t0} A_{t1 t2} - v_{t1} A_{t0 t2} + v_{t2} A_{t0 t1}; coefficient of A_jk
            pos = t.index(i)
            sign = [1, -1, 1][pos]
            for a in range(r):
                y = Y[a][idx[t]]
                if y: terms.append((a, i, sign * y))
        out[(j, k)] = terms
    return out

def has_mod2_solution(r, Y):
    B = beta_coeffs(r, Y)
    for wb in range(1, 2 ** r):
        w = [(wb >> a) & 1 for a in range(r)]
        # linear system in v over F_2: rows = pairs, row vector c_i = sum_a w_a coeff
        rows = []
        for (j, k), terms in B.items():
            row = 0
            for (a, i, c) in terms:
                if w[a] and (c % 2):
                    row ^= (1 << i)
            rows.append(row)
        # rank over F_2
        rank = 0; basis = []
        for rw in rows:
            for b in basis:
                rw = min(rw, rw ^ b)
            if rw:
                basis.append(rw); rank += 1
        if rank < r:
            return True, w
    return False, None

if __name__ == '__main__':
    r = int(sys.argv[1]); tries = int(sys.argv[2]); seed = int(sys.argv[3])
    rng = random.Random(seed)
    nT = len(triples(r))
    for n in range(tries):
        Y = [[rng.randint(0, 1) for _ in range(nT)] for _ in range(r)]
        sol, w = has_mod2_solution(r, Y)
        if not sol:
            print(f'r={r}: found after {n+1} tries: Y = {Y}', flush=True)
            break
    else:
        print(f'r={r}: none in {tries}', flush=True)
