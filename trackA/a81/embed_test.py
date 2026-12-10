"""A-81 numeric falsification test (necessary condition only).

For fixed motives K built from E (and a second curve E'), list the primes p
for which E[p] could be a Jordan-Holder constituent of K[p]:
  necessary condition: for every good prime l != p,
  P_E,l(x) = x^2 - a_l x + l divides P_K,l(x) mod p.
K in: E (x) E' (x) w^j  (Rankin-Selberg, 4-dim),  Sym^2 E (x) w^j (3-dim).
j ranges over a fixed window (a fixed motive has a fixed twist).
Pure python, point counting.  Usage: python3 embed_test.py [LMAX] [PMAX]
"""
import sys

CURVES = {  # [a1,a2,a3,a4,a6], conductor
    "389a1": ([0, 1, 1, -2, 0], 389),
    "11a1": ([0, -1, 1, -10, -20], 11),
    "37a1": ([0, 0, 1, -1, 0], 37),
    "5077a1": ([0, 0, 1, -7, 6], 5077),
}

def primes(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** .5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]

def ap(c, l):
    a1, a2, a3, a4, a6 = c
    if l == 2:
        cnt = 0
        for x in range(2):
            for y in range(2):
                if (y*y + a1*x*y + a3*y - x**3 - a2*x*x - a4*x - a6) % 2 == 0: cnt += 1
        return l + 1 - (cnt + 1)
    b2 = a1*a1 + 4*a2; b4 = 2*a4 + a1*a3; b6 = a3*a3 + 4*a6
    # y'^2 = x^3 + b2/4... use 4x^3 + b2 x^2 + 2 b4 x + b6
    leg = [0] * l
    for t in range(1, l): leg[t*t % l] = 1
    s = 0
    for x in range(l):
        v = (4*x**3 + b2*x*x + 2*b4*x + b6) % l
        s += 0 if v == 0 else (1 if leg[v] else -1)
    return -s

def pmod(poly, p):  # coefficients high->low
    return [c % p for c in poly]

def divides(d, n, p):
    n = pmod(n, p); d = pmod(d, p)
    while len(n) >= len(d):
        if n[0] == 0: n.pop(0); continue
        q = n[0] * pow(d[0], -1, p) % p
        for i in range(len(d)): n[i] = (n[i] - q * d[i]) % p
        n.pop(0)
    return all(c == 0 for c in n)

def tensor_poly(a, b, l, j, p):
    t = pow(l, j, p)  # twist by cyclotomic^j mod p: eigenvalues times l^j (j<0 via inverse mod p)
    e1 = a*b*t; e2 = (l*b*b + l*a*a - 2*l*l) * t*t; e3 = a*b*l*l * t**3; e4 = l**4 * t**4
    return [1, -e1, e2, -e3, e4]

def sym2_poly(a, l, j, p):
    t = pow(l, j, p)
    # (x - l t)(x^2 - (a^2-2l) t x + l^2 t^2)
    q = [1, -(a*a - 2*l)*t, l*l*t*t]
    return [1, q[1] - l*t, q[2] - l*t*q[1], -l*t*q[2]]

def main():
    LMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    PMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 200
    Ls = primes(LMAX)
    A = {}
    for name, (c, N) in CURVES.items():
        A[name] = {l: ap(c, l) for l in Ls if N % l}
    ps = primes(PMAX)
    J = range(-2, 3)
    pairs = [("389a1", "11a1"), ("389a1", "37a1"), ("5077a1", "11a1"), ("37a1", "11a1"), ("389a1", "5077a1")]
    for e, e2 in pairs:
        N = CURVES[e][1] * CURVES[e2][1]
        for j in J:
            surv = []
            for p in ps:
                ok = True
                for l in Ls:
                    if l == p or N % l == 0: continue
                    if not divides([1, -A[e][l], l], tensor_poly(A[e][l], A[e2][l], l, j, p), p):
                        ok = False; break
                if ok: surv.append(p)
            print(f"RS  E={e:7s} E'={e2:7s} j={j:+d}: surviving p = {surv}")
    for e in ["389a1", "37a1", "5077a1", "11a1"]:
        N = CURVES[e][1]
        for j in J:
            surv = []
            for p in ps:
                ok = all(l == p or N % l == 0 or divides([1, -A[e][l], l], sym2_poly(A[e][l], l, j, p), p) for l in Ls)
                if ok: surv.append(p)
            print(f"Sym2 E={e:7s} j={j:+d}: surviving p = {surv}")

if __name__ == "__main__":
    main()
