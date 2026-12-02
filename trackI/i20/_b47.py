#!/usr/bin/env python3
"""B-47: pure real Euler product over (A) rational primes / (B) Beurling primes with
Sato-Tate magnitudes and greedily chosen signs, built so that
  Pi(x) = sum_{p_j^k <= x} 2cos(k theta_j)/k  tracks  T(x) = -m (Ei(log x/2) - Ei(log 2/2)).
Then log L_B(s) = -m E1((s-1/2) log 2) + s int_2^oo D u^{-s-1} du, D = Pi - T bounded,
so L_B is holomorphic on Re s > 0 with a single zero, of order m, at s = 1/2 (weight-0 normalisation).
Checks (predictions in log/B.md B581): N1 sup|D|, N2 convergence of K_x, N3 Goldfeld-Conrad
constant with the 1/sqrt2, N4 growth of sum c_j/p_j (absolute-convergence edge at 1).
Usage: python3 beurling_model.py [X]   (default 1e7)
"""
import sys, math
import numpy as np
from scipy.special import expi

X = float(sys.argv[1]) if len(sys.argv) > 1 else 1e7
GOLD = (math.sqrt(5) - 1) / 2

def st_inverse(u):
    # inverse CDF of Sato-Tate measure (2/pi) sin^2 phi on [0, pi]: F(phi) = (phi - sin phi cos phi)/pi
    lo, hi = 0.0, math.pi
    for _ in range(60):
        mid = (lo + hi) / 2
        if (mid - math.sin(mid) * math.cos(mid)) / math.pi < u: lo = mid
        else: hi = mid
    return (lo + hi) / 2

_CACHE = {}
def st_magnitudes(n):
    if n not in _CACHE:
        _CACHE[n] = np.array([abs(2 * math.cos(st_inverse(((j + 1) * GOLD) % 1.0))) for j in range(n)])
    return _CACHE[n]

def rational_primes(n):
    s = np.ones(int(n) + 1, dtype=bool); s[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i * i::i] = False
    return np.nonzero(s)[0].astype(float)

def li(x): return expi(np.log(x))

def beurling_primes(n):
    # p_j with li(p_j) = li(2) + j - 1/2, j >= 1 (real lengths, not logs of integers)
    target = li(2.0) + np.arange(1, int(li(n) - li(2.0)) + 2) - 0.5
    x = np.maximum(target * np.log(np.maximum(target, 2.0)), 2.1)
    for _ in range(50):
        x = x - (li(x) - target) * np.log(x)
        x = np.maximum(x, 2.0001)
    return x[x <= n]

def T(x, m): return -m * (expi(0.5 * math.log(x)) - expi(0.5 * math.log(2.0)))

def run(primes, m, label, checkpoints):
    n = len(primes)
    # ST magnitudes via Weyl sequence (deterministic)
    c = st_magnitudes(n)
    # events: prime powers k >= 2 with p^k <= X
    ev = []
    for j, p in enumerate(primes):
        q, k = p * p, 2
        if q > X: break
        while q <= X:
            ev.append((q, j, k)); q *= p; k += 1
    ev.sort()
    a = np.zeros(n); theta = np.zeros(n)
    Pi = 0.0; F = 0.0; Dmax = 0.0; ei = 0; Dmax3 = 0.0; Dloc = 0.0
    P = 0.0; sum_c_over_p = 0.0
    out = []; cps = list(checkpoints)
    def flush_powers(upto):
        nonlocal ei, Pi, F, Dmax
        while ei < len(ev) and ev[ei][0] <= upto:
            q, j, k = ev[ei]
            w = 2 * math.cos(k * theta[j]) / k
            # D just before and after this event
            Dmax = max(Dmax, abs(Pi - T(q, m)))
            Pi += w; F += w / math.sqrt(q)
            Dmax = max(Dmax, abs(Pi - T(q, m)))
            ei += 1
    for j, p in enumerate(primes):
        while cps and cps[0] < p:
            x = cps.pop(0); flush_powers(x)
            D = Pi - T(x, m)
            Kx = F + m * (math.log(math.log(x)) - math.log(math.log(2))) - D / math.sqrt(x)
            out.append([x, D, Kx, P, sum_c_over_p])
        flush_powers(p)
        Db = Pi - T(p, m)
        Dmax = max(Dmax, abs(Db))
        sgn = -1.0 if Db > 0 else 1.0
        a[j] = sgn * c[j]; theta[j] = math.acos(a[j] / 2)
        Pi += a[j]; F += a[j] / math.sqrt(p)
        Dmax = max(Dmax, abs(Pi - T(p, m)))
        if p > 1e3: Dmax3 = max(Dmax3, abs(Db), abs(Pi - T(p, m)))
        if abs(Db) >= Dmax and Dmax > 0: Dloc = p
        P += -math.log(1 - a[j] / math.sqrt(p) + 1 / p)
        sum_c_over_p += c[j] / p
    for x in cps:
        flush_powers(x)
        D = Pi - T(x, m)
        Kx = F + m * (math.log(math.log(x)) - math.log(math.log(2))) - D / math.sqrt(x)
        out.append([x, D, Kx, P, sum_c_over_p])
    K = out[-1][2]
    print(f"== {label}  m={m}  #primes={n}  sup|D| on [2,{X:.0e}] = {Dmax:.4f} (last attained near {Dloc:.1f}); sup|D| at primes > 1e3 = {Dmax3:.4f}")
    print("   x        D(x)      K_x        R(x)=prod*(logx)^m/((log2)^m e^K)   sum c/p   sum c/p / loglog x")
    for x, D, Kx, Pp, scp in out:
        R = math.exp(Pp + m * math.log(math.log(x)) - m * math.log(math.log(2)) - K)
        print(f"  {x:9.0e} {D:9.4f} {Kx:10.6f}   {R:.5f}   (1/sqrt2={1/math.sqrt(2):.5f})   {scp:.4f}  {scp/math.log(math.log(x)):.4f}")
    # order check via the closed formula: L(1/2+eps)/eps^m -> B = (log2)^m e^{m gamma} e^K
    from scipy.special import exp1
    g = 0.5772156649015329
    B = math.log(2) ** m * math.exp(m * g + K)
    for eps in (1e-1, 1e-2, 1e-3):
        z = eps * math.log(2)
        # log L(1/2+eps) ~ -m E1(z) + K (to O(eps) in the D-integral)
        val = math.exp(-m * exp1(z) + K) / eps ** m
        print(f"   eps={eps:g}: exp(-mE1+K)/eps^m = {val:.6f}   B = {B:.6f}")
    return Dmax, out

if __name__ == "__main__":
    cps = [x for x in (1e3, 1e4, 1e5, 1e6, 3e6, 1e7) if x <= X]
    PA = rational_primes(X)
    PB = beurling_primes(X)
    print(f"X={X:.0e}  rational primes {len(PA)}, Beurling primes {len(PB)} (first {PB[:4]})")
    for m in (1, 2, 3):
        run(PA, m, "(A) rational primes", cps)
        run(PB, m, "(B) Beurling primes", cps)
