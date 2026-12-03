# D-06 追加：(a) 精度 200 桁と 400 桁の ρ の一致（精度の内部整合）、(b) 次数 5〜8 の algdep の q 統計（票の範囲外の補足）。
import sys, os, math, cypari2
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE + '/../padic')
from padic_safe import height_matrix, to_min
pari = cypari2.Pari(); pari.allocatemem(4 * 10**9)
CURVES = {'389a1': [0,1,1,-2,0], '433a1': [1,0,0,0,1], '446d1': [1,-1,0,-4,4], '563a1': [1,1,1,-15,16],
          '643a1': [1,0,0,-4,3], 'N25384': [0,0,0,-14,17]}
qmin = 9; agree = 10**9; hits = 0
for lab, a in CURVES.items():
    E, _, _ = to_min(pari, pari.ellinit(a)); gr = pari.ellglobalred(E); N = int(gr[0]); tam = int(gr[2])
    rk = pari.ellrank(E); G = pari.ellsaturation(E, rk[3], 1000); ntors = int(pari.elltors(E)[0]); used = 0
    for p in pari.primes(40)[2:]:
        p = int(p)
        if used >= 4: break
        ap = int(pari.ellap(E, p))
        if N % p == 0 or tam % p == 0 or ap % p == 0 or ntors % p == 0 or (ap - 1) % p == 0: continue
        used += 1
        n2, n4 = math.ceil(200 / math.log10(p)), math.ceil(400 / math.log10(p))
        A = height_matrix(pari, E, p, n2, G); B = height_matrix(pari, E, p, n4, G)
        for (i, j) in ((0, 1), (1, 1)):
            r2, r4 = A[i][j] / A[0][0], B[i][j] / B[0][0]
            agree = min(agree, int(pari.valuation(r2 - r4, p)) - int(pari.padicprec(r2, p)))
            x = r4 if int(pari.valuation(r4, p)) >= 0 else 1 / r4
            prec = int(pari.padicprec(x, p))
            for d in range(5, 9):
                P = pari.algdep(x, d); Hh = max(abs(int(c)) for c in pari.Vec(P))
                q = math.log(Hh) / (prec * math.log(p) / (d + 1)); qmin = min(qmin, q)
                if Hh ** (2 * (d + 1)) * 100 ** (2 * (d + 1)) <= p ** prec: hits += 1; print('HIT', lab, p, d, P)
        print(lab, p, 'ok', flush=True)
print(f'# (a) min over rho of [v(rho_200 - rho_400) - prec(rho_200)] = {agree}  (>= 0 means agree to full 200-digit precision)')
print(f'# (b) degrees 5..8: hits={hits} q_min={qmin:.3f}')
