# X-24 段階 2：∃p 版 Schneider（AS-48、E-Gras の非零の部分）を A-56 の閉包（通常の p ＋ 超特異の s、KPS）に当てる。
# E-Gras の「単数」は整数の閉包には現れない（階数・位数しか持たない）。ここで見るのは Reg ≠ 0 の部分だけ。
# 抽象的な整数の世界で、実際の曲線ではない。実行: python3 x24_closure.py（z3-solver、1 分程度）
import sys, os
here = os.path.dirname(os.path.abspath(__file__))
for root in (os.path.join(here, "..", ".."), "/mnt/project-files/bsd-research"):
    for p in ("trackA/a56", "trackA/a54", "trackI/i15", "trackI/i12", "trackI/i11", "trackX/x13"):
        sys.path.insert(0, os.path.join(root, p))
import arrows_ss as A56
from z3 import Solver, Optimize, And, Not, Implies, Sum, unsat

KPS, R, m = A56.KPS, A56.R, A56.m
W2p, O1p, SSp, W2s, O1s, SSs = A56.W2p, A56.O1p, A56.SSp, A56.W2s, A56.O1s, A56.SSs
etap, ns = A56.etap, A56.ns
Schp, Schs = etap == R, ns == R          # AS-13 at p（rank h_p = R）、AS-32_s（dim Γ̄ = R）
BSD = m == R
ALLW2O1 = And(W2p, O1p, W2s, O1s)
V = dict(R=R, m=m, gp=A56.gp, ap=A56.ap, op=A56.op, jp=A56.jp, etap=etap, np=A56.np_,
         gs=A56.gs, as_=A56.as_, os_=A56.os_, js=A56.js, ns=ns)

def entails(base, goal):
    s = Solver(); s.add(base); s.add(Not(goal)); return s.check() == unsat

def world(base, hyp, concl):
    s = Optimize(); s.add(base); s.add(hyp); s.add(Not(concl))
    s.minimize(m); s.minimize(Sum(list(V.values())))
    if s.check() == unsat: return None
    md = s.model(); return {k: md.eval(v, model_completion=True).as_long() for k, v in V.items()}

Q = [
 ("Q1 W2(p,s) ∧ BSD ⇒ Sch_p ∧ O1_p ∧ Sch_s ∧ O1_s", And(W2p, W2s, BSD), And(Schp, O1p, Schs, O1s)),
 ("Q2a W2O1(p,s) ∧ Sch_p ⇒ BSD", And(ALLW2O1, Schp), BSD),
 ("Q2b W2O1(p,s) ∧ Sch_s ⇒ BSD", And(ALLW2O1, Schs), BSD),
 ("Q3 W2O1(p,s) ⇒ BSD（∃p を外す）", ALLW2O1, BSD),
 ("Q4 W2O1(p,s) ⇒ (Sch_p ⇔ Sch_s)", ALLW2O1, Schp == Schs),
 ("Q5 W2_p ∧ O1_p ∧ Sch_p ⇒ Sch_s（s の W2 なし）", And(W2p, O1p, Schp), Schs),
 ("Q6 BSD ∧ O1_p ∧ Sch_p ⇒ W2_s", And(BSD, O1p, Schp), W2s),
 ("Q7 W2_s ∧ BSD ⇒ O1_s ∧ Sch_s（s だけ）", And(W2s, BSD), And(O1s, Schs)),
]
for nm, h, c in Q:
    ok = entails(KPS, Implies(h, c))
    print(nm, "->", "entailed" if ok else f"NOT entailed, minimal world {world(KPS, h, c)}")
