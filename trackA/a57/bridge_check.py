# A-57 段階 3：仮想の「素数をまたぐ橋」を A-56 の閉包（K0 = A-54 の閉包 ＋ 超特異の s の層）に足して、
#   通常の p の矢印 A2（W2-ord_p ∧ O1_p ⇒ Sch^Sel_p）の列と、AS-13_p・AS-32_p が出るかを z3 で見る。
# 橋は既知の定理でも名前つきの予想でもない（A-57 段階 1 で 0 件）。「もし成り立てば何が動くか」を測るだけ。
# 抽象的な整数の世界で、実際の曲線ではない。実行: python3 bridge_check.py（z3-solver、1 分程度）
import sys, os
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "..", "a56"))
import arrows_ss as S
from z3 import And, Implies

K0, KPS, R, m = S.K0, S.KPS, S.R, S.m
np_, etap, ns, etas = S.np_, S.etap, S.ns, S.etas
per_m, entails, world = S.per_m, S.entails, S.world
A2p = (And(S.W2p, S.O1p), S.SSp)

BR = {
  "none": [],
  "B1 n_s=R ⇒ n_p=R (AS-32 を s から p へ)": [Implies(ns == R, np_ == R)],
  "B2 n_p = n_s（閉包の次元が素数によらない）": [np_ == ns],
  "B3 n_p=R ⇒ n_s=R（p から s へ）": [Implies(np_ == R, ns == R)],
  "B4 η_p = n_p（通常の p で 1 ビットが無い、AS-33 型）": [etap == np_],
  "B2 ∧ B4": [np_ == ns, etap == np_],
}
EXTRA = {"": [], " ＋ AS-32_s(2)（R=2 ⇒ n_s=2、未解決）": [Implies(R == 2, ns == 2)],
         " ＋ AS-32_s（全 r、未解決）": [ns == R]}

def main():
    print("A2 at ordinary p: W2-ord_p ∧ O1_p ⇒ Sch^Sel_p, per m = 0..8 ('.' = entailed, 'x' = counter-world)")
    for bn, b in BR.items():
        for en, e in EXTRA.items():
            base = KPS + b + e
            col = per_m(base, *A2p)
            as13 = entails(base, etap == R); as32 = entails(base, np_ == R)
            w = world(base, *A2p, ev={**S.EV, **S.EVP}) if "x" in col else None
            print(f"  {bn + en:62s} A2_p: {col}  AS-13_p all r: {as13!s:5s} AS-32_p all r: {as32!s:5s}")
            if w: print(f"      min counter-world: {w}")
    print("Do the bridges follow from the closure? (expected: no)")
    for bn, b in BR.items():
        if b: print(f"  {bn:52s} entailed by K0+s: {entails(KPS, And(*b))}")
    print("Supplement: which of the three ingredients are needed for m=4 (A2_p)?")
    cases = {"B4 ∧ AS-32_s(2) (no bridge)": [etap == np_, Implies(R == 2, ns == 2)],
             "B1 ∧ B4 ∧ AS-32_s(2)": [Implies(ns == R, np_ == R), etap == np_, Implies(R == 2, ns == 2)],
             "B4 ∧ AS-32_p(2) (= AS-13_p(2), no s)": [etap == np_, Implies(R == 2, np_ == 2)],
             "B2 ∧ B4 ∧ AS-32_s(2)": [np_ == ns, etap == np_, Implies(R == 2, ns == 2)]}
    for k, v in cases.items():
        print(f"  {k:40s} A2_p: {per_m(KPS + v, *A2p)}")

if __name__ == "__main__":
    main()
