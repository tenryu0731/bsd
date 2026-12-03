# H-41: Hom 類（Tate 類）の個数は Galois 像の跡の平均（Chebotarev）で決まり、rank に依らないことの反証試験。
# 予測（2026-12-03 10:53Z ごろ、log H410/H411 に記録）：mean a_p^2/p → 1（非CM 4本・CM 1本とも）、
# mean a_p^4/p^2 → 2（非CM）、3（CM 32a1）。rank 0..3 で差は出ない（誤差 ±0.05 程度）。
import cypari2
pari = cypari2.Pari(); pari.allocatemem(2*10**9)
curves = {"11a1":0, "37a1":1, "389a1":2, "5077a1":3, "32a1(CM)":0}
labels = {"11a1":[0,-1,1,-10,-20], "37a1":[0,0,1,-1,0], "389a1":[0,1,1,-2,0],
          "5077a1":[0,0,1,-7,6], "32a1(CM)":[0,0,0,4,0]}
B = 200000
for name, r in curves.items():
    E = pari.ellinit(labels[name])
    rk = pari.ellanalyticrank(E)[0]
    s2 = s4 = 0.0; n = 0
    for p in pari.primes(pari.primepi(B)):
        p = int(p)
        if pari.ellglobalred(E)[0] % p == 0: continue
        a = int(pari.ellap(E, p)); x = a*a/p
        s2 += x; s4 += x*x; n += 1
    print(f"{name:10s} rank_an={int(rk)}  mean a^2/p={s2/n:.4f}  mean a^4/p^2={s4/n:.4f}  (#p={n})")
