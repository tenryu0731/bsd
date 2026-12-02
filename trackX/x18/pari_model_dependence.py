# 再現：pari の ellpadicregulator（＝単位根の分裂の p 進高さ）が Weierstrass モデルの平行移動に依存する。
# 正準な p 進高さはモデルに依らないはず（Mazur–Stein–Tate 2006）。X-18 で発見。
import cypari2
pari = cypari2.Pari()
print('PARI', pari.version())
E = pari.ellinit([0, 0, 1, -1, 0])          # 37a1, 簡約最小モデル
P = [0, 0]
for p in [5, 7, 11]:
    print('p =', p)
    for u in [[1, 0, 0, 0], [1, 1, 0, 0], [1, 5, 0, 0], [1, 0, 1, 0], [1, 0, 0, 1], [-1, 0, 0, 0]]:
        Eu = pari.ellchangecurve(E, u); Pu = pari.ellchangepoint(P, u)
        h = pari.ellpadicregulator(Eu, p, 12, [Pu])
        hv = pari.ellpadicheight(Eu, p, 12, Pu)
        s2 = pari.ellpadics2(Eu, p, 12)
        print('  [u,r,s,t] =', u, ' reg =', h, '\n     height vec =', hv, ' s2 =', s2)
