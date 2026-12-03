# D-06 独立検算：ρ₁・ρ₂ を PARI の ellpadicheight を使わない形式群の σ 関数（tools/padic/indep_sigma.gp）で計算し、
# d06_algdep.py と同じ曲線・素数で PARI の値（padic_safe）と比べる。s2 は PARI の ellpadics2（L-15 で別途検算済み）。
import sys, os, cypari2
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE + '/../padic')
from padic_safe import height_matrix, to_min
pari = cypari2.Pari(); pari.allocatemem(4 * 10**9)
pari('read("%s")' % (HERE + '/../padic/indep_sigma.gp'))
n = int(sys.argv[1]) if len(sys.argv) > 1 else 12
CURVES = {'389a1': [0,1,1,-2,0], '433a1': [1,0,0,0,1], '446d1': [1,-1,0,-4,4], '563a1': [1,1,1,-15,16],
          '643a1': [1,0,0,-4,3], 'N25384': [0,0,0,-14,17]}
worst = 10**9
for lab, a in CURVES.items():
    E, _, _ = to_min(pari, pari.ellinit(a)); gr = pari.ellglobalred(E); N = int(gr[0]); tam = int(gr[2])
    rk = pari.ellrank(E); G = pari.ellsaturation(E, rk[3], 1000); P1, P2 = G[0], G[1]
    ntors = int(pari.elltors(E)[0]); used = 0
    cexp = 1
    for row in pari.ellglobalred(E)[4]:  # 局所の c の lcm（成分群の指数を上から抑える）
        cexp = int(pari.lcm(cexp, int(row[3])))
    for p in pari.primes(40)[2:]:
        p = int(p)
        if used >= 4: break
        ap = int(pari.ellap(E, p))
        if N % p == 0 or tam % p == 0 or ap % p == 0 or ntors % p == 0 or (ap - 1) % p == 0: continue
        used += 1
        H = height_matrix(pari, E, p, n + 10, G); s2 = pari.ellpadics2(E, p, n + 10)
        m = int(pari.ellcard(E, p)) * cexp
        def h(P):
            Q = pari.ellmul(E, P, m); V = pari('indep')(E, p, n + 10, Q, 4 * n + 40)
            return (V[0] - s2 * V[1]) / m**2
        h11, h22, hs = h(P1), h(P2), h(pari.elladd(E, P1, P2))
        h12 = (hs - h11 - h22) / 2
        d1 = pari.valuation(h12 / h11 - H[0][1] / H[0][0], p); d2 = pari.valuation(h22 / h11 - H[1][1] / H[0][0], p)
        worst = min(worst, int(d1), int(d2))
        print(f'{lab} N={N} p={p} m={m} v(rho1_indep - rho1_pari)={d1} v(rho2_indep - rho2_pari)={d2}', flush=True)
print('# worst agreement (p-adic digits):', worst, 'target n =', n)
