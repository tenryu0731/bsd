# X-22: test of "lemma G candidate" (A-51 §2.2):
#   T 1-dim local, reduced, Gorenstein, finite over Lambda = k[[t]], I ideal with T/I = Lambda/t^e,
#   Sch-type  t*I ⊆ I^2   ==>  e <= 1 ?
# Model: T = homogeneous coordinate ring (localized at the origin) of the cone over m general
# points p_j = (1, a_j) in P^N, i.e. m lines through 0 in A^{N+1}; coordinates x_0 = t, x_1..x_N = u.
# A homogeneous f of degree k restricts to sheet j as f(p_j) s^k, so T_k = span{(mono(p_j))_j} ⊆ Q^m,
# products are pointwise, and t acts as the identity on value vectors (t(p_j) = 1).
# Everything is graded and exact over Q (Fraction), no truncation.
# Checks per model: e = length T/I for I = (u_1..u_N); Sch-type t*I ⊆ I^2 (all degrees, stabilises);
# mu(I); Gorenstein (socle of T/tT one-dimensional); and an independent polynomial-side check:
# t*u_i and t^3 lie in I_P^2 + a (a = ideal of the points) by linear algebra on monomials, plus the
# rank criterion of X290: the (t^2, t*u_i)-coefficients of the quadrics in a span k^{N+1}.
import itertools, random
from fractions import Fraction as F

def rank_basis(vecs):
    """row-reduced basis (list of rows) of span(vecs)"""
    rows = []; piv = []
    for v in vecs:
        v = [F(x) for x in v]
        for (c, r) in zip(piv, rows):
            if v[c]:
                f = v[c]; v = [a - f*b for a, b in zip(v, r)]
        nz = [i for i, x in enumerate(v) if x]
        if nz:
            c = nz[0]; f = v[c]; v = [x/f for x in v]
            for i in range(len(rows)):
                if rows[i][c]:
                    g = rows[i][c]; rows[i] = [a - g*b for a, b in zip(rows[i], v)]
            rows.append(v); piv.append(c)
    return rows

def dim(vecs): return len(rank_basis(vecs))
def pmul(a, b): return [x*y for x, y in zip(a, b)]
def monos(nv, k): return [m for m in itertools.product(range(k+1), repeat=nv) if sum(m) == k]
def ev(m, p):
    r = F(1)
    for e, x in zip(m, p): r *= F(x)**e
    return r

def analyse(pts, K=6):
    m = len(pts); N = len(pts[0]) - 1
    T = {k: rank_basis([[ev(mo, p) for p in pts] for mo in monos(N+1, k)]) for k in range(K+1)}
    X = [[F(p[i]) for p in pts] for i in range(N+1)]          # x_0 = t (all ones), x_i = u_i
    U = X[1:]
    I = {0: []}
    for k in range(1, K+1): I[k] = rank_basis([pmul(u, b) for u in U for b in T[k-1]])
    I2 = {0: [], 1: []}
    for k in range(2, K+1): I2[k] = rank_basis([pmul(pmul(a, b), c) for a in U for b in U for c in T[k-2]])
    sch = all(dim(I2[k] + [pmul(X[0], b) for b in I[k-1]]) == len(I2[k]) for k in range(2, K+1))
    stab = len(I2[K]) == len(T[K])                      # once I^2_k = T_k it stays (t is a unit on vectors)
    e = sum(len(T[k]) - len(I[k]) for k in range(K+1))
    mI = {k: rank_basis([pmul(x, b) for x in X for b in I[k-1]]) if k >= 1 else [] for k in range(K+1)}
    mu = sum(len(I[k]) - len(mI[k]) for k in range(K+1))
    # T/tT socle: x in T_k with u_i x in t*T_k (= T_k as vectors? no: t*T_{k}) -> compare in degree k+1
    soc = 0
    for k in range(K):
        tT = [pmul(X[0], b) for b in T[k-1]] if k >= 1 else []
        tTk1 = rank_basis([pmul(X[0], b) for b in T[k]])
        # solve for coefficients c over basis T[k]: u_i * (sum c_j b_j) in span(tTk1) for all i
        B = T[k]
        if not B: continue
        # build linear map c -> (u_i * x mod tTk1)_i ; kernel dimension
        cols = []
        for b in B:
            col = []
            for u in U:
                v = pmul(u, b)
                # reduce modulo tTk1
                for r in tTk1:
                    c = next(i for i, x in enumerate(r) if x)
                    if v[c]: f = v[c]; v = [a - f*bb for a, bb in zip(v, r)]
                col += v
            cols.append(col)
        rk = dim(cols)
        ker = len(B) - rk                     # dim of S_k (as subspace of T_k)
        # S_k contains t*T_{k-1}; socle part = ker - dim(tT_{k-1}) (tT_{k-1} ⊆ S_k always)
        soc += ker - dim(tT)
    return dict(m=m, N=N, e=e, sch=sch, stab=stab, mu=mu, socle=soc,
                hilb=[len(T[k]) for k in range(K+1)])

def poly_check(pts):
    """independent check on the polynomial side: a_2 = quadrics through the points;
    t*u_i in span(u_a u_b) + a_2 ; t^3 in span(u_a u_b x_c) + a_2 * linear ; rank criterion."""
    N = len(pts[0]) - 1; nv = N + 1
    M2 = monos(nv, 2); M3 = monos(nv, 3)
    # kernel of evaluation on quadrics
    A = [[ev(mo, p) for mo in M2] for p in pts]
    # nullspace via rank_basis on augmented transpose
    rows = rank_basis(A); piv = [next(i for i, x in enumerate(r) if x) for r in rows]
    free = [j for j in range(len(M2)) if j not in piv]
    a2 = []
    for f in free:
        v = [F(0)]*len(M2); v[f] = F(1)
        for r, c in zip(rows, piv): v[c] = -r[f]
        a2.append(v)
    idx2 = {mo: i for i, mo in enumerate(M2)}; idx3 = {mo: i for i, mo in enumerate(M3)}
    def mono(*ix):
        m = [0]*nv
        for i in ix: m[i] += 1
        return tuple(m)
    uu = []
    for a in range(1, nv):
        for b in range(a, nv):
            v = [F(0)]*len(M2); v[idx2[mono(a, b)]] = F(1); uu.append(v)
    base2 = uu + a2
    ok_tu = all(dim(base2 + [[F(1) if j == idx2[mono(0, i)] else F(0) for j in range(len(M2))]]) == dim(base2)
                for i in range(1, nv))
    # degree 3
    def times(q, c):
        v = [F(0)]*len(M3)
        for mo, i in idx2.items():
            if q[i]:
                m = list(mo); m[c] += 1; v[idx3[tuple(m)]] += q[i]
        return v
    base3 = [times(q, c) for q in uu for c in range(nv)] + [times(q, c) for q in a2 for c in range(nv)]
    t3 = [F(0)]*len(M3); t3[idx3[mono(0, 0, 0)]] = F(1)
    ok_t3 = dim(base3 + [t3]) == dim(base3)
    # rank criterion: coefficients of t^2, t*u_i in the quadrics of a
    crit = dim([[q[idx2[mono(0, 0)]]] + [q[idx2[mono(0, i)]] for i in range(1, nv)] for q in a2])
    return dict(n_quadrics=len(a2), tu_in=ok_tu, t3_in=ok_t3, rank_crit=crit, need=nv)

if __name__ == "__main__":
    random.seed(22)
    print("# X-22 lines model: m general points (1, a) in P^N, I = (u_1..u_N), Lambda = k[[t]]")
    print("# predictions (X290, before running): N=3,m=5 Gorenstein & Sch & e=2 (90%); N=2,m=4 (CI) never Sch (95%)")
    cases = [(2, 3, "3 lines in A^3 (A-51 type, non-Gor)"), (2, 4, "4 lines in A^3 (CI)"),
             (3, 5, "5 lines in A^4 (Gor, non-CI)"), (3, 6, "6 lines in A^4"), (3, 4, "4 lines in A^4"),
             (4, 6, "6 lines in A^5 (Gor, non-CI)"), (5, 7, "7 lines in A^6 (Gor, non-CI)")]
    summary = {}
    for (N, m, name) in cases:
        for trial in range(3):
            pts = [[1] + [random.randint(-9, 9) for _ in range(N)] for _ in range(m)]
            r = analyse(pts, K=5 if N <= 3 else 4); pc = poly_check(pts)
            gor = r["socle"] == 1
            print(name, "trial", trial, "pts", pts)
            print("   hilb", r["hilb"], "e", r["e"], "mu(I)", r["mu"], "socle(T/tT)", r["socle"],
                  "Gorenstein", gor, "Sch t*I⊆I^2", r["sch"], "stable", r["stab"])
            print("   poly side: #quadrics", pc["n_quadrics"], "t*u_i in I_P^2+a", pc["tu_in"],
                  "t^3 in I_P^2+a", pc["t3_in"], "rank crit", pc["rank_crit"], "/", pc["need"])
            assert r["stab"]
            assert r["sch"] == (pc["tu_in"] and pc["t3_in"]) == (pc["rank_crit"] == pc["need"])
            summary.setdefault(name, []).append((r["e"], gor, r["sch"]))
    print("# summary (e, Gorenstein, Sch) per trial")
    for k, v in summary.items(): print("  ", k, v)
    cex = [k for k, v in summary.items() if any(g and s and e >= 2 for e, g, s in v)]
    print("# Gorenstein & Sch-type & e>=2 found in:", cex)
