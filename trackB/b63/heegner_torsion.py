"""B-63 反証試験：Heegner 点 y_K = sum_i phi(tau_i) が捩れか（ランク 2・3）、対照ランク 1。

phi(tau) = sum_{n>=1} a_n/n q^n （f の Eichler 積分、C/Lambda_f の値）。
Heegner 形式 [a,b,c]：N | a, b = beta mod 2N, b^2-4ac = D。類群の各類から 1 つ（a 最小）。
z = x*w1 + y*w2 を実線形に解き、x, y が分母 <= DEN の有理数かを判定する。
事前予測は log/B.md B741（N1〜N3）。PARI 2.19.1、cypari2。
"""
import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
pari.set_real_precision(60)
DEN = 1000
DIGITS = 40  # 打ち切り誤差の目標
PHI = pari("(an,q)->my(s=0.,qn=1.);for(n=1,#an,qn*=q;if(an[n],s+=an[n]*qn/n));s")

CURVES = {"37a1": [0, 0, 1, -1, 0], "389a1": [0, 1, 1, -2, 0], "433a1": [1, 0, 0, 0, 1], "5077a1": [0, 0, 1, -7, 6]}  # elldata なしで動くよう係数を直書き
NDISC = 5


def heegner_discs(N, count):
    out = []
    D = -3
    while len(out) < count:
        if pari(f"isfundamental({D})") and pari(f"gcd({D},{2*N})") == 1:
            if pari(f"issquare(Mod({D},{4*N}))"):
                out.append(D)
        D -= 1
    return out


def heegner_forms(N, D):
    """類群の各類に 1 つ、N|a・b=beta mod 2N の形式（a 最小）を返す。"""
    h = int(pari(f"qfbclassno({D})"))
    beta = next(b for b in range(2 * N) if (b * b - D) % (4 * N) == 0)
    reps = {}
    a1 = 1
    while len(reps) < h and a1 < 10**4:
        a = N * a1
        for b in range(beta, beta + 2 * a, 2 * N):  # b mod 2a を一巡
            if (b * b - D) % (4 * a) == 0:
                c = (b * b - D) // (4 * a)
                key = str(pari(f"qfbred(Qfb({a},{b},{c}))"))
                if key not in reps:
                    reps[key] = (a, b, c)
        a1 += 1
    assert len(reps) == h, (N, D, h, len(reps))
    return beta, list(reps.values())


def run():
    lines = []
    for lab, coeffs in CURVES.items():
        E = pari.ellinit(coeffs)
        N = int(pari.ellglobalred(E)[0])
        r = int(pari.ellanalyticrank(E)[0])
        w1, w2 = pari.ellperiods(E)  # 正規化された周期（Im(w2/w1)>0 とは限らないので実線形で解く）
        Ds = heegner_discs(N, NDISC)
        for D in Ds:
            beta, forms = heegner_forms(N, D)
            amax = max(f[0] for f in forms)
            im_min = (abs(D) ** 0.5) / (2 * amax)
            nterms = int(DIGITS * 2.302585 / (2 * 3.14159265 * im_min)) + 50
            an = pari.ellan(E, nterms)
            z = pari(0)
            for (a, b, c) in forms:
                tau = pari(f"(-{b}+sqrt({D}))/(2*{a})")
                q = pari.exp(2 * pari.Pi() * pari.I() * tau)
                s = PHI(an, q)
                z += s
            M = pari.matrix(2, 2, [pari.real(w1), pari.real(w2), pari.imag(w1), pari.imag(w2)])
            xy = pari.matsolve(M, pari.matrix(2, 1, [pari.real(z), pari.imag(z)]))
            x, y = xy[0, 0], xy[1, 0]
            rx = pari.bestappr(x, DEN)
            ry = pari.bestappr(y, DEN)
            ex = abs(float(x - rx))
            ey = abs(float(y - ry))
            tors = ex < 1e-25 and ey < 1e-25
            # E^K の解析的ランク（L(E^K,1) != 0 なら ord L(E/K) = r + 0）
            EK = pari.ellinit(pari.elltwist(E, D))
            rK = int(pari.ellanalyticrank(EK)[0])
            line = (f"{lab} N={N} r={r} D={D} h={len(forms)} beta={beta} terms={nterms} "
                    f"rK={rK} ordL(E/K)={r+rK} x~{rx} (err {ex:.1e}) y~{ry} (err {ey:.1e}) "
                    f"torsion={tors}")
            print(line, flush=True)
            lines.append(line)
    return lines


if __name__ == "__main__":
    run()


def control_line():
    """対照 37a1：非捩れの y_K が E(Q) の生成元 P=(0,0) の整数倍＋捩れに載るか（GKZ の直線、(N3)）。"""
    E = pari.ellinit(CURVES["37a1"])
    w1, w2 = pari.ellperiods(E)
    M = pari.matrix(2, 2, [pari.real(w1), pari.real(w2), pari.imag(w1), pari.imag(w2)])
    zP = pari.ellpointtoz(E, [0, 0])
    xP = pari.matsolve(M, pari.matrix(2, 1, [pari.real(zP), pari.imag(zP)]))[0, 0]
    out = []
    for D in heegner_discs(37, NDISC):
        beta, forms = heegner_forms(37, D)
        amax = max(f[0] for f in forms)
        nterms = int(DIGITS * 2.302585 / (2 * 3.14159265 * (abs(D) ** 0.5) / (2 * amax))) + 50
        an = pari.ellan(E, nterms)
        z = sum((PHI(an, pari.exp(2 * pari.Pi() * pari.I() * pari(f"(-{b}+sqrt({D}))/(2*{a})"))) for (a, b, c) in forms), pari(0))
        x = pari.matsolve(M, pari.matrix(2, 1, [pari.real(z), pari.imag(z)]))[0, 0]
        rel = pari.lindep([x, xP, 1])
        line = f"37a1 D={D} lindep([x_D, x_P, 1]) = {rel}  (x_D = m*x_P + k なら [c,-c*m,-c*k])"
        print(line, flush=True)
        out.append(line)
    return out


if __name__ == "__main__":
    control_line()
