# A-56 補助：A2s（m = 4）の型 (2,2) の世界を消す制約の特定（どの 1 行を外すと戻るか）と、
# SN3（η_s = n_s、A-40 の推論）を既知の弱い形 SN3w（R >= 1 ⇒ η_s >= 1、BPR・AKS の非自明性）に替えた版。
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import arrows_ss as X
from z3 import Solver, And, Not, Implies, sat
R, m = X.R, X.m
h, c = X.ARR_S["A2s: W2 ∧ O1 ⇒ SchSel"]
def sat_(cs):
    s = Solver(); s.add(cs); return s.check() == sat
base = X.INF + X.ss_layer()
print("type (2,2) world at s (rho_s=0, m=4, R=2):", sat_(base + [h, Not(c), m == 4, X.rhos == 0]))
# SN3 を外し、η ≤ n だけ ＋ 既知の非自明性
L = [x for x in X.ss_layer() if not (str(x) == str(X.etas == X.ns))]
print("  removed SN3 (len", len(X.ss_layer()), "->", len(L), ")")
print("  without SN3: (2,2) sat?", sat_(X.INF + L + [X.etas <= X.ns, h, Not(c), m == 4, X.rhos == 0]))
print("  with SN3w (R>=1 ⇒ eta>=1): (2,2) sat?", sat_(X.INF + L + [X.etas <= X.ns, Implies(R >= 1, X.etas >= 1), h, Not(c), m == 4, X.rhos == 0]))
print("  with SN3w: A2s per m:", X.per_m(X.INF + L + [X.etas <= X.ns, Implies(R >= 1, X.etas >= 1)], h, c))
print("  with SN3w: min world:", X.world(X.INF + L + [X.etas <= X.ns, Implies(R >= 1, X.etas >= 1)], h, c))
print("  with SN3w: AS-32_s closes A2s for all r?", X.entails(X.INF + L + [X.etas <= X.ns, Implies(R >= 1, X.etas >= 1), X.ns == R], Implies(h, c)))
# 通常の p に同じ非自明性（R >= 1 ⇒ η_p >= 1）を足すと？（良い通常では単数根の高さは非自明性が未解決）
print("ordinary K0 + (R>=1 ⇒ eta_p>=1): A2 m=4 (2,2) sat?", sat_(X.K0 + [X.A54.ARROWS['A2: W2 ∧ O1 ⇒ SchSel'][0], Not(X.SSp), m == 4, X.rhop == 0, Implies(R >= 1, X.etap >= 1)]))
