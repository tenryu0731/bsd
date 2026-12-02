# A-54 段階 1：残りの 3 条件（W2-ord, Sch^Sel, O1_p）の間の矢印を、I-15 の閉包（I-12 の BASE ＋ PRGZ ＋ T3）
# と、その K 層（X-13 の C15〜C19：E^K、Heegner 仮説、Kolyvagin の構造定理、BDP）で判定する。
#   A1: W2-ord ∧ Sch^Sel ⇒ O1_p     A2: W2-ord ∧ O1_p ⇒ Sch^Sel     A3: Sch^Sel ∧ O1_p ⇒ W2-ord
# 各矢印について (i) 全体で出るか、(ii) ord_∞ = m ごとに出るか（最初の未解決の m）、(iii) 最小の反例の世界、
# (iv) 最初の未解決が I-09 / 表 v3 のどの行と（矢印の仮定のもとで）同値か、を z3 で確かめる。
# 抽象的な整数の世界で、実際の曲線ではない。実行: python3 arrows.py（z3-solver が要る、約 1 分）
import sys, os
here = os.path.dirname(os.path.abspath(__file__))
# 閉包の本体は共有フォルダ（/mnt/project-files/bsd-research/）の trackI・trackX にある（リポジトリには無い）
for root in (os.path.join(here, "..", ".."), "/mnt/project-files/bsd-research"):
    for p in ("trackI/i15", "trackI/i12", "trackI/i11", "trackX/x13"):
        sys.path.insert(0, os.path.join(root, p))
import closure_i15 as I15
from closure import klayer, par, F, b, nu
from z3 import Solver, Optimize, And, Or, Not, Implies, Sum, unsat

E = I15.E
R, m = E["R"], E["m"]
gp, ap, op, jp, etap, np_ = E["gp"], E["ap"], E["op"], E["jp"], E["etap"], E["np"]
rhop = E["rhop"]
K0 = I15.BASE + I15.PRGZ + I15.T3          # I-15 の閉包
KK = K0 + klayer(E, F, b, nu)              # ＋ K 層（C15〜C19、X-13）

W2 = And(op == m)                          # AS-15
SS = And(jp == 0)                          # AS-28 Sch^Sel
O1 = And(gp == R)                          # AS-14 O1_p
ARROWS = {"A1: W2 ∧ SchSel ⇒ O1": (And(W2, SS), O1),
          "A2: W2 ∧ O1 ⇒ SchSel": (And(W2, O1), SS),
          "A3: SchSel ∧ O1 ⇒ W2": (And(SS, O1), W2),
          "A3Σ: SchSel ∧ O1 ⇒ o<=m": (And(SS, O1), op <= m),
          "A3T: SchSel ∧ O1 ⇒ m<=o": (And(SS, O1), m <= op)}
# I-09 §2 ／表 v3 の行（整数の世界に載るもの）
ROWS = {"#11 p-conv2: g=2 ⇒ m<=2": Implies(gp == 2, m <= 2),
        "#14 (Σ)2: m=2 ⇒ R<=2": Implies(m == 2, R <= 2),
        "#16 (T)2: m=2 ⇒ R>=2": Implies(m == 2, R >= 2),
        "AS-22: m=2 ⇒ o<=2": Implies(m == 2, op <= 2),
        "D_2=AS-23: m>=4 even ⇒ o>=4": Implies(And(m >= 4, par(m, 0)), op >= 4),
        "S6 SchSel(2): g=2 ⇒ j=0": Implies(gp == 2, jp == 0),
        "S8 O1(2): R=2 ⇒ g=2": Implies(R == 2, gp == 2),
        "Schneider(2): R=2 ⇒ eta=2": Implies(R == 2, etap == 2)}
EV = ["R", "m", "gp", "ap", "op", "jp", "rhop", "etap", "np"]

def entails(base, goal):
    s = Solver(); s.add(base); s.add(Not(goal)); return s.check() == unsat

def world(base, hyp, concl, extra=()):
    s = Optimize(); s.add(base); s.add(hyp); s.add(Not(concl)); s.add(list(extra))
    s.minimize(m); s.minimize(Sum([E[v] for v in EV]))
    if s.check() == unsat: return None
    md = s.model(); return {v: md.eval(E[v], model_completion=True).as_long() for v in EV}

def per_m(base, hyp, concl, M=9):
    return "".join("." if entails(base + [m == k], Implies(hyp, concl)) else "x" for k in range(M))

def main():
    for nm, base in (("closure I-15", K0), ("closure I-15 + K-layer (C15-C19)", KK)):
        print(f"===== {nm}")
        for an, (h, c) in ARROWS.items():
            ok = entails(base, Implies(h, c))
            pm = per_m(base, h, c)
            w = world(base, h, c)
            print(f"  {an:28s} all r: {ok!s:5s} | per m=0..8 ('.'=holds,'x'=open): {pm} | min world: {w}")
    print("===== (iv) first-open instance of each arrow vs rows (base = closure I-15)")
    K = K0
    # A1 の最初の未解決（m=2）：W2 ∧ SchSel のもとで O1 ⇔ ？
    for an, (h, c) in ARROWS.items():
        for k in range(9):
            if not entails(K + [m == k], Implies(h, c)): break
        print(f"  {an}: first open m = {k}")
        for rn, row in ROWS.items():
            fw = entails(K + [h, m == k, row], c)      # row ⇒ arrow at m=k (under hyp)
            bw = entails(K + [h, m == k, c], row)      # arrow at m=k ⇒ row (under hyp)
            triv = entails(K + [h, m == k], row)       # row already follows from hyp ∧ m=k (vacuous)
            if fw and bw and not triv:
                print(f"      under hyp ∧ m={k}: arrow ⇔ row {rn}  (non-vacuous)")
    print("===== (v) A2 at m=4: Jordan data of the counter-worlds (rho = # blocks of length 1)")
    for extra in ([], [etap >= 1], [etap == R], [rhop == 0]):
        w = world(K0, And(W2, O1), SS, [m == 4] + extra)
        print(f"  extra {extra!s:18s}: {w}")
    print("===== (vi) what single extra statement closes A2 for all r?")
    cands = {"#11 p-conv2 (g=2 ⇒ m<=2)": Implies(gp == 2, m <= 2),
             "U_a (m <= g)": m <= gp,
             "AS-16 (o <= R)": op <= R,
             "AS-13 Schneider (eta = R)": etap == R,
             "BSDRank (R = m)": R == m,
             "AS-32 (n = R)": np_ == R}
    for cn, cst in cands.items():
        print(f"  A2 + {cn:28s}: {entails(K0 + [cst], Implies(And(W2, O1), SS))}   (does it follow from W2∧O1? {entails(K0 + [W2, O1], cst)})")

if __name__ == "__main__":
    main()

def singles():
    print("===== (vii) single arrows per m (closure I-15; '.'=holds, 'x'=open)")
    C = {"W2": W2, "SS": SS, "O1": O1}
    for a in C:
        for c in C:
            if a != c:
                print(f"  {a} ⇒ {c}: {per_m(K0, C[a], C[c])}")
    print("  W2 ⇒ SchSel at m<=3 uses (drop each): ", {n: entails([x for x in K0 if not str(x).startswith(n)] + [m <= 3], Implies(W2, SS)) for n in ("Implies(gp_E <= 1",)})

if __name__ == "__main__":
    singles()
