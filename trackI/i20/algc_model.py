#!/usr/bin/env python3
"""I-20 (I161): AlgC-only model.  B-47's M_m with all magnitudes c_j = 1, i.e. a_p in {+1,-1}.
Local factors (1 - a_p p^{-s} + p^{-2s})^{-1} have roots e^{+-i pi/3} or e^{+-2 i pi/3} (pure, roots of unity),
so the Dirichlet coefficients are rational integers (AlgC with Hecke field Q).  No Gamma factor / functional
equation is imposed.  Same greedy sign rule as B-47; if sup|D| stays bounded, Proposition M of B-47 gives
holomorphy on Re s > 0 with a single zero, of exact order m, at s = 1/2.
Prediction (log/I.md I160, (I20-2)): sup|D| bounded (< 3) for m = 1,2,3 on rational primes up to 1e7, 75%.
Also checks that every 2cos(k theta)/k is rational (theta in {pi/3, 2pi/3}).
Usage: python3 algc_model.py [X]   (needs _b47.py = copy of trackB/b47/beurling_model.py; requires numpy, scipy)
"""
import sys, math, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import _b47 as b47

X = float(sys.argv[1]) if len(sys.argv) > 1 else 1e7
b47.X = X
b47._CACHE.clear()
b47.st_magnitudes = lambda n: np.ones(n)   # c_j = 1  =>  a_p = +-1

if __name__ == "__main__":
    cps = [x for x in (1e3, 1e4, 1e5, 1e6, 3e6, 1e7) if x <= X]
    PA = b47.rational_primes(X)
    print(f"X={X:.0e}  rational primes {len(PA)};  a_p in {{+1,-1}}")
    # rationality of the prime-power weights: theta = acos(+-1/2)
    for a in (1.0, -1.0):
        th = math.acos(a / 2)
        vals = [2 * math.cos(k * th) for k in range(1, 13)]
        assert all(abs(v - round(v)) < 1e-12 for v in vals), vals
        print(f"  a={a:+.0f}: theta={th/math.pi:.4f} pi, 2cos(k theta), k=1..12 = {[int(round(v)) for v in vals]}")
    for m in (1, 2, 3):
        b47.run(PA, m, "(A) rational primes, a_p=+-1", cps)
