# B-60 check: rational content of GW(Q) and GW(Q_p).
# C1: for squarefree a (|a|<=300), minimal n with n<a> ~ n<sgn a> over Q (Hasse-Minkowski).
#     Prediction (logged in B711 before running): n in {1,2,4} always (so <a>-<sgn a> is torsion,
#     GW(Q) (x) Q = Q^2 via (rank, signature)); n=1 iff a=+-1; n<=2 iff |a| is a sum of two squares.
# C2: W(Q_p) is finite (all elements torsion) for p in {2,3,5,7,11}: order of <1> and of each <u>
#     in W(Q_p); prediction: every order divides 8 (in fact <1> has order 2 if p=1 mod 4, 4 if p=3 mod 4,
#     8 if p=2), so any additive map GW(Q_p) -> Q_p factors through rank.
from itertools import product

def vp(n, p):
    k = 0
    while n % p == 0:
        n //= p; k += 1
    return k, n

def legendre(a, p):
    a %= p
    if a == 0: return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1

def hilbert(a, b, p):
    # (a,b)_p for nonzero integers a,b; p prime or 0 for infinity
    if p == 0:
        return -1 if (a < 0 and b < 0) else 1
    al, u = vp(a, p); be, v = vp(b, p)
    if p != 2:
        s = (-1) ** (al * be * ((p - 1) // 2))
        return s * legendre(u, p) ** be * legendre(v, p) ** al
    eps = lambda x: ((x - 1) // 2) % 2
    om = lambda x: ((x * x - 1) // 8) % 2
    e = eps(u) * eps(v) + al * om(v) + be * om(u)
    return (-1) ** (e % 2)

def primes_of(xs):
    ps = {2}
    for x in xs:
        x = abs(x); d = 2
        while d * d <= x:
            while x % d == 0:
                ps.add(d); x //= d
            d += 1
        if x > 1: ps.add(x)
    return sorted(ps)

def sqfree_part(n):
    s = -1 if n < 0 else 1; n = abs(n); r = 1; d = 2
    while d * d <= n:
        while n % (d * d) == 0: n //= d * d
        if n % d == 0: r *= d; n //= d
        d += 1
    return s * r * n

def invariants_Q(form, places):
    n = len(form)
    disc = 1
    for a in form: disc *= a
    sig = sum(1 if a > 0 else -1 for a in form)
    hasse = tuple(
        eval_prod([hilbert(form[i], form[j], p) for i in range(n) for j in range(i + 1, n)])
        for p in places)
    return (n, sqfree_part(disc), sig, hasse)

def eval_prod(xs):
    r = 1
    for x in xs: r *= x
    return r

def iso_Q(f, g):
    places = [0] + primes_of(f + g)
    return invariants_Q(f, places) == invariants_Q(g, places)

def c1():
    out = []; bad = 0
    for a in range(-300, 301):
        if a == 0 or sqfree_part(a) != a: continue
        s = 1 if a > 0 else -1
        n = next((n for n in (1, 2, 4, 8, 16) if iso_Q([a] * n, [s] * n)), None)
        two_sq = all(p == 2 or p % 4 == 1 for p in primes_of([a]) if abs(a) % p == 0)
        pred_ok = (n in (1, 2, 4)) and ((n == 1) == (a in (1, -1))) and ((n <= 2) == two_sq)
        if not pred_ok: bad += 1; out.append((a, n, two_sq))
    return bad, out

def unit_reps(p):
    # representatives of Q_p^x / squares
    if p == 2: return [1, 3, 5, 7, 2, 6, 10, 14]
    nr = next(x for x in range(2, p) if legendre(x, p) == -1)
    return [1, nr, p, nr * p]

def iso_Qp(f, g, p):
    if len(f) != len(g): return False
    df = eval_prod(f); dg = eval_prod(g)
    # same square class in Q_p
    q = df * dg
    k, u = vp(q, p)
    if k % 2: return False
    if p != 2 and legendre(u, p) != 1: return False
    if p == 2 and u % 8 != 1: return False
    hf = eval_prod([hilbert(f[i], f[j], p) for i in range(len(f)) for j in range(i + 1, len(f))])
    hg = eval_prod([hilbert(g[i], g[j], p) for i in range(len(g)) for j in range(i + 1, len(g))])
    return hf == hg

def witt_order(a, p):
    # smallest n with n<a> hyperbolic over Q_p, i.e. n even and n<a> ~ (n/2)<1,-1>
    for n in (2, 4, 8, 16, 32):
        if iso_Qp([a] * n, [1, -1] * (n // 2), p): return n
    return None

def c2():
    res = {}
    for p in (2, 3, 5, 7, 11, 13):
        res[p] = {u: witt_order(u, p) for u in unit_reps(p)}
    return res

if __name__ == '__main__':
    bad, out = c1()
    print('C1 squarefree a in [-300,300]: prediction failures =', bad, out[:10])
    r = c2()
    for p, d in r.items():
        print('C2 p=%d orders in W(Q_p):' % p, d, 'all finite & |8:', all(v is not None and 8 % v == 0 for v in d.values()))
