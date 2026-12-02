# A-56：A-54 の閉包（I-15 の閉包 K0 = I-12 BASE + PRGZ + T3）に、良い超特異の素数 s の層を 1 枚足す。
#   (a) s だけで 3 本の矢印を立てる（∞ ＋ s の層）：列・最小の世界・Jordan のデータ・閉じる命題
#   (b) 同じ E に良い通常の p と超特異の s がある世界：p の矢印に s の層を足す（保存性の確認）、
#       仮定と結論を p・s にまたがって置いた混合の矢印
# 抽象的な整数の世界で、実際の曲線ではない。実行: python3 arrows_ss.py（z3-solver、1〜2 分）
#
# s の層の変数（α は Frobenius の非単数の固有値の一方。β = σ(α)、σ ∈ Gal(ℚ_p(α)/ℚ_p)）
#   gs  = corank Sel_{s^∞}(E/ℚ)
#   as_ = ord_T の α 成分の特性級数（= D_p 値の f_E の位数 = min(ord char X♯, ord char X♭)、Sprung）
#   os_ = ord_T L_α（= ord L_β（Sprung 補題 4.12）= min(ord L♯, ord L♭) = D_p 値の L_p の位数、AS-34 の右辺）
#   rhos, js = α 成分の T = 0 の Jordan 型（長さ 1 の塊の数、長さ ≥ 2 の塊の数）。β 成分は σ で同じ型
#   etas = rank h_α|E(ℚ)（= rank h_β、共役）、ns = dim Γ̄（AS-32 の n、p によらない定義だが値は s ごと）
# 制約の出典と強さは SS_TABLE（review/A-56-supersingular-layer.md §1 と同じ）。
import sys, os
here = os.path.dirname(os.path.abspath(__file__))
for root in (os.path.join(here, "..", ".."), "/mnt/project-files/bsd-research"):
    for p in ("trackA/a54", "trackI/i15", "trackI/i12", "trackI/i11", "trackX/x13"):
        sys.path.insert(0, os.path.join(root, p))
import arrows as A54
from closure import par
from z3 import Int, Solver, Optimize, And, Or, Not, Implies, Sum, ForAll, unsat, sat

E, K0, R, m = A54.E, A54.K0, A54.R, A54.m
gp, ap, op, jp, etap, np_, rhop = A54.gp, A54.ap, A54.op, A54.jp, A54.etap, A54.np_, A54.rhop
S = {v: Int(f"{v}s_E") for v in ("g", "a", "o", "rho", "j", "eta", "n")}
gs, as_, os_, rhos, js, etas, ns = (S[v] for v in ("g", "a", "o", "rho", "j", "eta", "n"))
SVARS = list(S.values())

SS_TABLE = [
 ("S01", "R <= g_s", "Kummer", "known"),
 ("S03", "m <= 1 => g_s = m", "GZ + Kolyvagin（全ての素数）", "known"),
 ("S04", "g_s <= 1 => m = g_s", "rank 0: Kato + Wan 1411.6352（a_p=0）/ Sprung 1610.10017 の主予想; rank 1: Castella–Wan 1607.02019（Skinner の逆定理の超特異版、要旨のみ、条件は未読）", "known under hyps (preprint/abstract)"),
 ("S05", "g_s ≡ m mod 2", "Dokchitser–Dokchitser（全ての素数）", "known"),
 ("S06", "g_s <= a_s, (g_s = 0 <=> a_s = 0)", "± / ♯♭ の制御定理（Kobayashi 2003 Thm 9.3、Sprung）", "known (memory)"),
 ("S07", "a_s ≡ g_s mod 2", "通常の C07（Λ 上の Cassels–Tate）の類似。α 成分は自己双対でなく β 成分と対になる", "UNCERTAIN: default off"),
 ("S08", "a_s <= o_s", "Kato の可除性の ± 版（Kobayashi 2003）・♯♭ 版（Sprung 2012）", "known"),
 ("S09", "o_s <= a_s", "Wan 1411.6352（a_p = 0）・Sprung 1610.10017（奇の超特異）の主予想の等号", "known under hyps"),
 ("S10", "o_s = 0 <=> m = 0", "補間（MTT・Pollack）", "known"),
 ("S11", "m >= 2 => o_s >= 2", "Kobayashi Invent. 191 (2013) の p 進 GZ ＋ FH のひねり（Perrin-Riou の論法の移植）", "known (inference, memory)"),
 ("S12", "o_s ≡ m mod 2", "MTT §17–18 の関数等式（非単数の根でも成り立つ）", "known (memory)"),
 ("SK",  "m = 1 => o_s = 1", "AS-24 の超特異版：Kobayashi 2013（α ∉ ℚ_p から Reg_α ≠ 0、F-39 M3）", "known (Invent. original unread)"),
 ("SN1", "rho+j = g, a >= rho+2j, (a=g) <=> (j=0)", "α 成分の Jordan 型（Perrin-Riou の導来高さ、N1 の移植）", "inference"),
 ("SN2", "eta <= min(R,rho), eta >= rho-2(g-R)", "N2 の移植（線形代数）", "inference"),
 ("SN3", "eta_s = n_s", "A-40 §2(c)：rank h_α = n（悪い傾きは高々 1 つで ℚ_p 有理、κ_α ∉ ℚ_p）。通常の N3（n-1 <= eta <= n）の 1 ビットが消える", "inference (A-40, SW §4)"),
 ("SN3b", "n_s <= R, R >= 1 => n_s >= 1", "定義（ℓ ≠ 0）", "known"),
 ("SN4", "R >= 3 => n(3R+2) >= R(R+1)", "A-36 命題 B（Waldschmidt）。還元の型を使わない", "known (A-40 inference)"),
 ("SA42", "2 n_s >= R", "定理 A42（良い還元、通常・超特異）", "own, unrefereed"),
 ("SPR", "(a_s = R) <=> (n_s = R ∧ g_s = R)", "Perrin-Riou（Stein–Wuthrich Thm 6.2）：ord f_E = r ⇔ Reg_p ≠ 0 ∧ Ш(p) 有限", "known"),
]

def ss_layer(c04=True, c07=False, c09=True, a42=True, kob=True, pr=True):
    c = [v >= 0 for v in SVARS]
    c.append(R <= gs)                                                   # S01
    c.append(Implies(m <= 1, gs == m))                                  # S03
    if c04: c.append(Implies(gs <= 1, m == gs))                         # S04
    c.append(par(gs, m))                                                # S05
    c += [gs <= as_, (gs == 0) == (as_ == 0)]                           # S06
    if c07: c.append(par(as_, gs))                                      # S07
    c.append(as_ <= os_)                                                # S08
    if c09: c.append(os_ <= as_)                                        # S09
    c.append((os_ == 0) == (m == 0))                                    # S10
    c.append(Implies(m >= 2, os_ >= 2))                                 # S11
    c.append(par(os_, m))                                               # S12
    if kob: c.append(Implies(m == 1, os_ == 1))                         # SK
    c += [rhos + js == gs, as_ >= rhos + 2 * js, (as_ == gs) == (js == 0)]   # SN1
    c += [etas <= R, etas <= rhos, etas >= rhos - 2 * (gs - R)]         # SN2
    c.append(etas == ns)                                                # SN3
    c += [ns <= R, Implies(R >= 1, ns >= 1)]                            # SN3b
    c.append(Implies(R >= 3, ns * (3 * R + 2) >= R * (R + 1)))          # SN4
    if a42: c.append(2 * ns >= R)                                       # SA42
    if pr: c.append((as_ == R) == And(ns == R, gs == R))                # SPR
    return c

INF = [R >= 0, m >= 0, Implies(m <= 1, R == m)]     # ∞ と E(ℚ) だけの既知（C03 の ∞ 部分）
SL = ss_layer()
KS = INF + SL                                       # s だけの閉包
KPS = K0 + SL                                       # 同じ E の p（通常）＋ s（超特異）

W2s, SSs, O1s = os_ == m, js == 0, gs == R
W2p, SSp, O1p = op == m, jp == 0, gp == R
ARR_S = {"A1s: W2 ∧ SchSel ⇒ O1": (And(W2s, SSs), O1s),
         "A2s: W2 ∧ O1 ⇒ SchSel": (And(W2s, O1s), SSs),
         "A3s: SchSel ∧ O1 ⇒ W2": (And(SSs, O1s), W2s)}
EV = {"R": R, "m": m, "gs": gs, "as": as_, "os": os_, "rhos": rhos, "js": js, "etas": etas, "ns": ns}
EVP = {"gp": gp, "ap": ap, "op": op, "jp": jp, "rhop": rhop, "etap": etap, "np": np_}

def entails(base, goal):
    s = Solver(); s.add(base); s.add(Not(goal)); return s.check() == unsat

def per_m(base, hyp, concl, M=9):
    return "".join("." if entails(base + [m == k], Implies(hyp, concl)) else "x" for k in range(M))

def world(base, hyp, concl, extra=(), ev=EV):
    s = Optimize(); s.add(base); s.add(hyp); s.add(Not(concl)); s.add(list(extra))
    s.minimize(m); s.minimize(Sum(list(ev.values())))
    if s.check() == unsat: return None
    md = s.model(); return {k: md.eval(v, model_completion=True).as_long() for k, v in ev.items()}

def main():
    print("===== (0) sanity: s-layer satisfiable; conservative over (R,m)?")
    s = Solver(); s.add(KS); print("  KS:", s.check())
    # 保存性：∞ の既知（INF）を満たす全ての (R, m) が s の層に延びるか（∀∃ を z3 の量化子で）
    s = Solver(); s.add(INF); s.add(ForAll(SVARS, Not(And(SL))))
    print("  ∃(R,m) with INF but no s-extension:", s.check(), "(unsat = conservative over (R,m))")
    s = Solver(); s.add(K0); s.add(ForAll(SVARS, Not(And(SL))))
    print("  ∃ p-closure world with no s-extension:", s.check(), "(unsat = s-layer adds nothing to K0)")
    for k in range(0, 13):
        for r in range(0, 13):
            if (k <= 1 and r != k): continue
            ss = Solver(); ss.add(SL + [R == r, m == k])
            if ss.check() != sat: print("   bounded check FAIL at", r, k)
    print("  bounded (R,m) in [0,12]^2 check done")

    print("===== (a) arrows at the supersingular s alone (∞ + s-layer); variants")
    VAR = {"default (S04 on, S07 off, S09 on, A42 on)": ss_layer(),
           "S04 off (no ss p-converse)": ss_layer(c04=False),
           "S07 on (parity a≡g)": ss_layer(c07=True),
           "S09 off (no ss main conj. equality)": ss_layer(c09=False),
           "A42 off": ss_layer(a42=False),
           "SK off (no Kobayashi m=1)": ss_layer(kob=False),
           "SPR off": ss_layer(pr=False)}
    for vn, layer in VAR.items():
        print(f"  --- {vn}")
        for an, (h, c) in ARR_S.items():
            print(f"    {an:24s} per m=0..8: {per_m(INF + layer, h, c)}  min world: {world(INF + layer, h, c)}")
    print("  --- ordinary A-54 (for comparison, closure K0): A1 ..xxxxxxx, A2 ....xxxxx, A3 ..xxxxxxx")

    print("===== (a') single arrows at s per m (default)")
    C = {"W2": W2s, "SS": SSs, "O1": O1s}
    for a in C:
        for c in C:
            if a != c: print(f"  {a} ⇒ {c}: {per_m(KS, C[a], C[c])}")

    print("===== (a'') A2s at m=4: Jordan data of the counter-worlds")
    h, c = ARR_S["A2s: W2 ∧ O1 ⇒ SchSel"]
    for extra, nm in (([], "none"), ([rhos == 0], "type (2,2): rho=0"), ([etas == 0], "eta=0 (h_α ≡ 0 on E(Q))"),
                      ([ns == R], "AS-32_s (n=R)"), ([etas == R], "AS-13_s (eta=R)")):
        print(f"  extra {nm:28s}: {world(KS, h, c, [m == 4] + extra)}")
    print("  same in ordinary (K0) with rho=0:", A54.world(K0, And(W2p, O1p), SSp, [m == 4, rhop == 0]))

    print("===== (a''') closers at s: does X close the arrow for all r?  (and is X entailed by the arrow's hyps?)")
    X = {"AS-16_s (o_s <= R)": os_ <= R, "U_a_s (m <= g_s)": m <= gs, "AS-32_s (n_s = R)": ns == R,
         "AS-13_s (eta_s = R)": etas == R, "R=2 ⇒ n_s=2 (AS-32_s(2))": Implies(R == 2, ns == 2),
         "#11_s (g_s=2 ⇒ m<=2)": Implies(gs == 2, m <= 2), "BSDRank (R = m)": R == m,
         "parity R ≡ m": par(R, m), "W2-ord_s (o_s = m)": os_ == m}
    for an, (h, c) in ARR_S.items():
        print(f"  --- {an}   (alone: {per_m(KS, h, c)})")
        for xn, x in X.items():
            print(f"    + {xn:28s} all r: {entails(KS + [x], Implies(h, c))!s:5s} per m: {per_m(KS + [x], h, c)}  follows from hyps: {entails(KS + [h], x)}")
    print("  first-open equivalences at s (under hyp ∧ m = k):")
    ROWS = {"AS-32_s(2): R=2 ⇒ n_s=2": Implies(R == 2, ns == 2), "#11_s: g_s=2 ⇒ m<=2": Implies(gs == 2, m <= 2),
            "#16: m=2 ⇒ R>=2": Implies(m == 2, R >= 2), "#14: m=2 ⇒ R<=2": Implies(m == 2, R <= 2),
            "AS-22_s: m=2 ⇒ o_s<=2": Implies(m == 2, os_ <= 2), "Sch^Sel_s(2): g_s=2 ⇒ j_s=0": Implies(gs == 2, js == 0)}
    for an, (h, c) in ARR_S.items():
        for k in range(9):
            if not entails(KS + [m == k], Implies(h, c)): break
        for rn, row in ROWS.items():
            fw = entails(KS + [h, m == k, row], c); bw = entails(KS + [h, m == k, c], row); triv = entails(KS + [h, m == k], row)
            if fw and bw and not triv: print(f"    {an} at m={k}: ⇔ {rn}")

    print("===== (b) same E with ordinary p and supersingular s")
    for an, (h, c) in A54.ARROWS.items():
        if an[:3] not in ("A1:", "A2:", "A3:"): continue
        w = world(KPS, h, c, ev={**EV, **EVP})
        print(f"  {an:24s} K0: {per_m(K0, h, c)}  K0+s: {per_m(KPS, h, c)}  min world (with s values): {w}")
    print("  mixed placements (hyp1@P1, hyp2@P2 ⇒ concl@P3), per m on K0 + s-layer:")
    PR = {"p": {"W2": W2p, "SS": SSp, "O1": O1p}, "s": {"W2": W2s, "SS": SSs, "O1": O1s}}
    for (h1, h2, cc) in (("W2", "SS", "O1"), ("W2", "O1", "SS"), ("SS", "O1", "W2")):
        for P1 in "ps":
            for P2 in "ps":
                for P3 in "ps":
                    hyp = And(PR[P1][h1], PR[P2][h2]); con = PR[P3][cc]
                    print(f"    {h1}@{P1} ∧ {h2}@{P2} ⇒ {cc}@{P3}: {per_m(KPS, hyp, con)}")
    print("  cross-prime links (do s-statements give p-statements?)")
    for nm, x, y in (("O1_s ⇒ O1_p", O1s, O1p), ("SchSel_s ⇒ SchSel_p", SSs, SSp), ("W2_s ⇒ W2_p", W2s, W2p),
                     ("AS-32_s ⇒ AS-32_p", ns == R, np_ == R), ("AS-32_s ⇒ AS-13_p", ns == R, etap == R)):
        print(f"    {nm}: {per_m(KPS, x, y)}")

if __name__ == "__main__":
    main()
