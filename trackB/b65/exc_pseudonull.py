"""B-65 段階 2（log/B.md B761）：補題 例外擬零の数値の反証試験。
分裂乗法的（a_p = 1）の E と、p と N/p の素数が分解する虚 2 次体 K について
  ℒ_p = log_p q / ord_p q、ℒ^±_𝔭 = ℒ_p ∓ log_p ϖ_𝔭 / ord_p ϖ_𝔭（ϖ_𝔭 = π/π̄、𝔭^h = (π)）
が 0 でないこと（補題の I_v が 𝔪 準素である条件の形、符号は両方を見る）と、
E/K の解析的ランク r_K = r(E) + r(E^D) を求める。r_K = 1 なら Sel_{p-strict} = 0 で補題の結論が出る。
事前予測（B761）：(N1) ℒ と ℒ^± は全て非零、(N2) r_K は奇数で ≥80% が 1、(N3) |D| ≤ 200 に r_K ≥ 3 なし（70%）。
"""
import cypari2, time
pari = cypari2.Pari()
pari.allocatemem(2*10**9)
PREC = 20
CURVES = {  # Cremona ラベル: a-不変量
    "11a1": [0, -1, 1, -10, -20],
    "17a1": [1, -1, 1, -1, -14],
    "19a1": [0, 1, 1, -9, -15],
    "37a1": [0, 0, 1, -1, 0],
    "43a1": [0, 1, 1, 0, 0],
    "53a1": [1, -1, 1, 0, 0],
    "389a1": [0, 1, 1, -2, 0],
    "433a1": [1, 0, 0, 0, 1],
    "563a1": [1, 1, 1, -15, 16],
}
DMAX = 200
DMAX_BIG = 120  # 導手の大きい曲線は |D| を絞る

def fund_discs(dmax):
    return [D for D in range(-3, -dmax - 1, -1) if pari.isfundamental(D)]

t0 = time.time()
print(f"PARI {pari.version()}, 精度 p^{PREC}, |D| ≤ {DMAX}")
for lab, a in CURVES.items():
    E = pari.ellinit(a)
    N = int(pari.ellglobalred(E)[0])
    for p in [int(q) for q in pari.factor(N)[0]]:
        if p < 5 or N % (p * p) == 0 or int(pari.ellap(E, p)) != 1:
            continue
        iso = [int(d) for d in pari.ellisomat(E)[1][0]] if True else []
        red_irr = all(d % p for d in iso)
        Ep = pari.ellinit(a, pari(f"O({p}^{PREC})"))
        q = Ep[14][2] if False else pari.member_tate(Ep)[2] if hasattr(pari, "member_tate") else None
        q = pari(f"(e->e.tate[3])")(Ep)
        Lp = pari.log(q) / pari.valuation(q, p)
        r0 = int(pari.ellanalyticrank(E)[0])
        print(f"\n== {lab} N={N} p={p} a_p=1（分裂） r(E/Q)={r0} ρ̄ 既約(同種の次数に p なし)={red_irr}")
        print(f"   ℒ_p = {pari.truncate(Lp)}  (v_p = {pari.valuation(Lp, p)})")
        rows = []
        for D in fund_discs(DMAX if N < 100 else DMAX_BIG):
            if pari.kronecker(D, p) != 1:
                continue
            if any(pari.kronecker(D, l) != 1 for l in [int(x) for x in pari.factor(N // p)[0]] if N // p > 1):
                continue
            bnf = pari.bnfinit(pari(f"x^2-({D})"), 1)
            h = int(pari(f"(b->b.no)")(bnf))
            P = pari.idealprimedec(bnf, p)[0]
            res = pari.bnfisprincipal(bnf, pari.idealpow(bnf, P, h), 1)
            pi = pari.lift(pari.nfbasistoalg(bnf, res[1]))
            roots = pari.polrootspadic(pari(f"x^2-({D})"), p, PREC + 5)
            for rt in roots:
                pv = pari.subst(pi, "x", rt)
                if pari.valuation(pv, p) > 0:
                    pbar = pari.subst(pi, "x", -rt)
                    break
            w = pv / pbar
            ordw = int(pari.valuation(w, p))
            lw = pari.log(w) / ordw
            Lplus, Lminus = Lp - lw, Lp + lw
            rD = int(pari.ellanalyticrank(pari.elltwist(E, D))[0])
            rK = r0 + rD
            rows.append((D, h, ordw, pari.valuation(Lplus, p), pari.valuation(Lminus, p), rK,
                         Lplus != 0 and Lminus != 0))
            print(f"   D={D:5d} h={h} ord ϖ={ordw}  v_p(ℒ^+)={pari.valuation(Lplus,p)}  v_p(ℒ^-)={pari.valuation(Lminus,p)}  r_K={rK}  dim Sel_p-strict ≥ {max(rK-2,0)}（Ш 有限なら下界）")
        nz = sum(r[6] for r in rows)
        odd = sum(r[5] % 2 == 1 for r in rows)
        one = sum(r[5] == 1 for r in rows)
        big = [r[0] for r in rows if r[5] >= 3]
        print(f"   集計：K の数 {len(rows)}、ℒ^± 共に非零 {nz}/{len(rows)}、r_K 奇数 {odd}/{len(rows)}、r_K=1 {one}/{len(rows)}、r_K≥3 の D {big}")
print(f"\n全体 {time.time()-t0:.1f} 秒")
