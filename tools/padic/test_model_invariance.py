# L-15 の回帰試験（python3 -I test_model_invariance.py、cypari2 が要る。数秒）。
# (1) 37a1・58a1 の正則化子が、padic_safe 経由なら平行移動・尺度・s,t 変換で不変。
# (2) 簡約最小モデルの PARI の第 1 成分 f が、独立な形式群の σ 関数（indep_sigma.gp）の値と一致（b2 ≠ 0 の 58a1・43a1 を含む）。
# (3) 生の PARI が平行移動でずれること（不具合が PARI の版上げで直ったら、ここが FAIL して知らせる）。
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cypari2
from padic_safe import regulator, eta_component_given
pari = cypari2.Pari(); pari.allocatemem(10**9, silent=True)
pari('read("%s")' % os.path.join(os.path.dirname(os.path.abspath(__file__)), 'indep_sigma.gp'))
fails = 0
def check(name, ok):
    global fails
    print(('ok   ' if ok else 'FAIL ') + name); fails += (not ok)
CASES = [('37a1', [0, 0, 1, -1, 0], [0, 0]), ('58a1', [1, -1, 0, -1, 1], [0, 1]), ('43a1', [0, 1, 1, 0, 0], [0, 0])]
MODELS = [[1, 1, 0, 0], [1, -5, 1, 2], [2, 0, 0, 0], [pari('1/3'), 1, 0, 0], [-1, 3, 0, 1]]
n = 12
for name, a, P in CASES:
    E = pari.ellinit(a)
    for p in (5, 7):
        P_ = p
        if int(pari.ellap(E, p)) % p == 0: continue
        R0 = regulator(pari, E, p, n, [P])
        for u in MODELS:
            Eu = pari.ellchangecurve(E, u); Pu = pari.ellchangepoint(P, u)
            d = regulator(pari, Eu, p, n, [Pu]) - R0
            check(f'{name} p={p} model {u}: padic_safe の正則化子が不変', d == 0 or int(pari.valuation(d, p)) >= n - 2)
        # (2) 独立な σ 関数
        m = int(pari.ellcard(E, p)) * int(pari.ellglobalred(E)[2])
        Q = pari.ellmul(E, P, m)
        tr = pari('indep')(E, p, 10, Q, 50); hp = pari.ellpadicheight(E, p, 10, Q)
        d = hp[0] - tr[0]
        check(f'{name} p={p}: 最小モデルの f が独立な σ の値と一致', d == 0 or int(pari.valuation(d, p)) >= 10)
        # 与えたモデルの η 成分（u = 1 の平行移動）も独立な値と一致
        u = [1, 2, 0, 0]; Eu = pari.ellchangecurve(E, u); Qu = pari.ellchangepoint(Q, u)
        fg = eta_component_given(pari, Eu, p, 10, Qu); tru = pari('indep')(Eu, p, 10, Qu, 50)
        d = fg[0] - tru[0]
        check(f'{name} p={p}: 平行移動したモデルの η 成分（f_min − r·g）が独立な値と一致', d == 0 or int(pari.valuation(d, p)) >= 10)
        # (3) 生の PARI の不具合がまだあること
        raw = pari.ellpadicregulator(pari.ellchangecurve(E, [1, 1, 0, 0]), p, n, [pari.ellchangepoint(P, [1, 1, 0, 0])]) - R0
        check(f'{name} p={p}: 生の PARI は平行移動でずれる（PARI {pari.version()} の既知の不具合）', raw != 0 and int(pari.valuation(raw, p)) < n - 2)
print('FAILS', fails); sys.exit(1 if fails else 0)
