# X-18 (X18-5)：小さい高さの有理ファイバー tau = a/b（|a| <= A, 1 <= b <= B）で、実の det と
# 正準な p 進正則化子（簡約最小モデル）の付値を直接計算する。自明でない（det != 0）ファイバーで R_p = 0 なら反例候補。
import sys, json, math, signal
_argv = sys.argv; sys.argv = [sys.argv[0]]
from x18_rational import *
sys.argv = _argv
name = sys.argv[1]; A = int(sys.argv[2]); B = int(sys.argv[3])
out = open(f'out/scan_{name}.jsonl', 'w')
for b in range(1, B + 1):
    for a in range(-A, A + 1):
        if math.gcd(a, b) != 1: continue
        t = pari(a) / b
        try:
            signal.alarm(120)
            E = pari.ellinit([pari(x) for x in fam_rat(name, t)])
            if E[11] == 0: signal.alarm(0); continue
            Pt = [[pari(c) for c in Q] for Q in FAM[name][1](t)]
            ch = pari.ellglobalred(E)[1]
            Em = pari.ellchangecurve(E, ch); Pm = [pari.ellchangepoint(Q, ch) for Q in Pt]
            det = float(pari.matdet(pari.ellheightmatrix(Em, Pm)))
            row = {'a': a, 'b': b, 'det': det, 'v': {}}
            if abs(det) > 1e-20:
                for p in PRIMES:
                    if int(Em[11]) % p == 0 or int(pari.ellap(Em, p)) % p == 0: continue
                    R = pari.ellpadicregulator(Em, p, 30, Pm)
                    row['v'][p] = int(pari.valuation(R, p)) if R != 0 else 999
            signal.alarm(0)
        except TO:
            row = {'a': a, 'b': b, 'timeout': True}
        out.write(json.dumps(row) + '\n'); out.flush()
print('done')
