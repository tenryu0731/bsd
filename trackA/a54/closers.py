# A-54 段階 2：3 本の矢印の反例の世界を消す 1 つの追加命題の表。
# 候補は「閉包の外の既知の理論が与えうる形」を整数の世界に写したもの（既知・予想・BSD 同程度の区別は review/A-54 §2）。
# 各候補 X について、閉包 K0 ＋ X のもとで矢印が全ての r で出るか、ord_∞ ごとの開閉（'.' 出る / 'x' 開く）を出す。
# 抽象的な整数の世界で、実際の曲線ではない。実行: python3 closers.py（z3-solver が要る、数秒）
import sys, os
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
from arrows import K0, KK, E, ARROWS, entails, per_m, world, R, m, gp, ap, op, jp, etap, np_, rhop
from closure import par
from z3 import And, Implies

gq, aq, oq = E["gq"], E["aq"], E["oq"]
X = {
 # ---- 型 P（点・O1 の側）
 "RP rank parity: R≡m (予想、O1 同程度の mod 2)": par(R, m),
 "(T)2 #16: m=2 ⇒ R>=2": Implies(m == 2, R >= 2),
 "O1_q (別の素数 q で Ш[q^∞] 有限)": gq == R,
 # ---- 型 D（∞ の非消滅を Selmer から：D-a・p-converse の高ランク版）
 "#11 p-conv2: g=2 ⇒ m<=2": Implies(gp == 2, m <= 2),
 "U_a: m <= g_p (一様な p-converse 型)": m <= gp,
 "p-conv(<=3): g<=3 ⇒ m=g": Implies(gp <= 3, m == gp),
 # ---- 型 T（p 進の超越）
 "AS-13 Schneider: eta=R": etap == R,
 "AS-32 Leopoldt_G: n=R": np_ == R,
 "h_p≢0 for R=2: R=2 ⇒ eta>=1": Implies(R == 2, etap >= 1),
 # ---- 型 Σ（∞ ⇒ p の非消滅の移送、W2 の半分）
 "AS-22: m=2 ⇒ o<=2": Implies(m == 2, op <= 2),
 "AS-17 (Σ): o<=m": op <= m,
 "AS-18 (T): m<=o": m <= op,
 "W2_q (別の素数)": oq == m,
 # ---- p 進 BSD（MTT）の階数部分
 "AS-16 at p: o_p <= R": op <= R,
 "MTT at q: o_q = R": oq == R,
}

def main():
    for an, (h, c) in ARROWS.items():
        if an.startswith("A3Σ") or an.startswith("A3T"):
            continue
        print(f"===== {an}   (closure alone, per m: {per_m(K0, h, c)})")
        for xn, x in X.items():
            all_r = entails(K0 + [x], Implies(h, c))
            pm = per_m(K0 + [x], h, c)
            w = None if all_r else world(K0 + [x], h, c)
            short = None if w is None else (w["R"], w["m"], w["gp"], w["ap"], w["jp"], w["etap"])
            print(f"  + {xn:44s} all r: {all_r!s:5s} per m: {pm}  min world (R,m,g,a,j,eta): {short}")

if __name__ == "__main__":
    main()
