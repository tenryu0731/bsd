# K-03 K10：補題 K03-2「分離」の検算。d = l1...lk（各 l_i ≡ 1 mod 8、N の奇素因子で平方剰余）で
# dim Sel_2(E_d) == dim Sel_2(E) + 2 dim V_d（V_d は Legendre 記号の Redei 型行列の核）を ellrank で照合。
import sys, itertools, random, json, os, cypari2
SEED = int(os.environ.get("K03_SEED", "0"))
pari = cypari2.Pari(); pari.default("parisize", 400000000)

def Vdim(ls, fixed_diag=True):
    # 修正版（K10）：l_i での E_d の像は <(d,1),(1,d)>（d の単数部分 d/l_i を含む）。
    # 条件：m の l_i での単数部分 u が (u/l_i) = ((d/l_i)/l_i)^{v_i(m)}。
    # fixed_diag=False は最初の誤った版（像を <(l_i,1),(1,l_i)> とした）。
    k = len(ls); cnt = 0
    d = 1
    for l in ls: d *= l
    for mask in range(1 << k):
        ok = True
        for i, li in enumerate(ls):
            u = 1
            for j, lj in enumerate(ls):
                if j != i and (mask >> j) & 1: u *= lj
            target = 1
            if fixed_diag and (mask >> i) & 1:
                target = int(pari.kronecker(d // li, li))
            if int(pari.kronecker(u, li)) != target: ok = False; break
        if ok: cnt += 1
    return cnt.bit_length() - 1  # cnt = 2^dim

def main(a, b, lmax, ks, trials, out):
    E = pari.ellinit([0, -(a + b), 0, a * b, 0]); N = int(pari.ellglobalred(E)[0])
    r = pari.ellrank(E); assert r[0] == r[1] and r[2] == 0
    dimE = 2 + int(r[0])
    oddN = [int(q) for q in pari.factor(N)[0] if int(q) != 2]
    good = [int(l) for l in pari.primes([3, lmax]) if int(l) % 8 == 1 and N % int(l) != 0
            and all(int(pari.kronecker(int(l), q)) == 1 for q in oddN)]
    rnd = random.Random(a * 1000 + b + SEED); viol = 0; n = 0; hist = {}
    for k in ks:
        for _ in range(trials):
            ls = sorted(rnd.sample(good, k)); d = 1
            for l in ls: d *= l
            Ed = pari.ellinit([0, -d * (a + b), 0, d * d * a * b, 0])
            rd = pari.ellrank(Ed); dim = 2 + int(rd[1]) + int(rd[2])
            exact = int(rd[0]) == int(rd[1])
            pred = dimE + 2 * Vdim(ls)
            n += 1; hist[(k, pred - dimE, dim - dimE, exact)] = hist.get((k, pred - dimE, dim - dimE, exact), 0) + 1
            if dim != pred: viol += 1
            out.write(json.dumps(dict(a=a, b=b, ls=ls, dim=dim, pred=pred, r=int(rd[0]), R=int(rd[1]), s=int(rd[2]))) + "\n")
    print(a, b, "N", N, "dimE", dimE, "#good", len(good), "n", n, "viol", viol,
          "hist (k, 2dimV, obs incr, r==R):", sorted(hist.items()), flush=True)

if __name__ == "__main__":
    lmax = int(sys.argv[1]); trials = int(sys.argv[2]); outp = sys.argv[3]
    with open(outp, "a") as out:
        for s in sys.argv[4:]:
            a, b = map(int, s.split(",")); main(a, b, lmax, [2, 3, 4], trials, out)
