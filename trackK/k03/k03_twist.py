# K-03 反証試験：E: y^2 = x(x-a)(x-b) の Sel_2(E) と素数ひねり E_l の Sel_2 の包含。
# 予測（log/K.md K8）：l in C_E（Sel_2(E) の基底の Kummer 座標が全て mod l で平方剰余）
#   かつ l ≡ 1 mod 8、N の奇素因子で平方剰余 ⇒ dim Sel_2(E_l) >= dim Sel_2(E)、増分は {0,2}。
import sys, json, cypari2
pari = cypari2.Pari(); pari.allocatemem(2*10**9, silent=True) if False else None
pari.default("parisize", 400000000)

def sqfree(n):
    n = int(n)
    if n == 0: return 0
    s = -1 if n < 0 else 1
    f = pari.factor(abs(n))
    r = 1
    for p, e in zip(f[0], f[1]):
        if int(e) % 2: r *= int(p)
    return s * r

def kummer(P, a, b):
    # (x - 0, x - a) mod squares; x = e_i の場合は積の規則
    x = pari(P[0])
    def comp(e, others):
        v = x - e
        if v == 0:
            pr = 1
            for o in others: pr *= (e - o)
            return pr
        return v
    c1 = comp(0, [a, b]); c2 = comp(a, [0, b])
    def sq(q):
        q = pari(q); return sqfree(pari.numerator(q) * pari.denominator(q))
    return (sq(c1), sq(c2))

def seldim(E):
    r = pari.ellrank(E)
    return int(r[0]), int(r[1]), int(r[2])

def legall(vals, l):
    for v in vals:
        if v == 1: continue
        if int(pari.kronecker(v, l)) != 1: return False
    return True

def run(a, b, lmax, out):
    E = pari.ellinit([0, -(a + b), 0, a * b, 0])
    N = int(pari.ellglobalred(E)[0])
    r, R, s = seldim(E)
    if r != R or s != 0:
        return None
    pts = pari.ellrank(E)[3]
    gens = [kummer([0, 0], a, b), kummer([a, 0], a, b)] + [kummer(P, a, b) for P in pts]
    dimE = 2 + r
    coords = sorted({abs(c) for g in gens for c in g} | {-1})
    oddN = [int(q) for q in pari.factor(N)[0] if int(q) != 2]
    rows = []
    for l in pari.primes([3, lmax]):
        l = int(l)
        if l % 8 != 1 or N % l == 0: continue
        if any(int(pari.kronecker(l, q)) != 1 for q in oddN): continue
        inC = all(legall([c for c in g], l) for g in gens)
        El = pari.ellinit([0, -l * (a + b), 0, l * l * a * b, 0])
        rl, Rl, sl = seldim(El)
        rows.append(dict(l=l, inC=inC, r=rl, R=Rl, s=sl, dim=2 + Rl + sl))
    rec = dict(a=a, b=b, N=N, r=r, dimE=dimE, gens=gens, rows=rows)
    out.write(json.dumps(rec) + "\n"); out.flush()
    return rec

if __name__ == "__main__":
    lmax = int(sys.argv[1]); outp = sys.argv[2]
    pairs = [tuple(map(int, s.split(","))) for s in sys.argv[3:]]
    with open(outp, "a") as out:
        for a, b in pairs:
            rec = run(a, b, lmax, out)
            if rec is None: print(a, b, "skip (r!=R or Sha[2] part)"); continue
            inc = [x for x in rec["rows"] if x["inC"]]
            bad = [x for x in inc if x["dim"] < rec["dimE"]]
            incs = sorted({x["dim"] - rec["dimE"] for x in inc})
            outC = [x for x in rec["rows"] if not x["inC"]]
            lower = sum(1 for x in outC if x["dim"] < rec["dimE"])
            print(a, b, "N", rec["N"], "r", rec["r"], "dimE", rec["dimE"], "#l", len(rec["rows"]), "#inC", len(inc),
                  "viol", len(bad), "incr", incs, "#outC", len(outC), "#outC_lower", lower, flush=True)
