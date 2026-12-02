# X-18 の指摘：Q(tau) 上の例外ファイバーは解析関数の自明な零点になりうる。F1 では tau = zeta_3, zeta_3^2（nfcheck.py で実の det = 0）。
# p ≡ 1 mod 3 で zeta_3 (mod p) のファイバーが超特異になる p を探し、(D,C) が両方消えるかを見る。
# 予測（計算前）：両方消える（強制された共通零点）90%。
import time
from pencil import pari, pencil, v
co=lambda t:[1,t,1,-1-t,0]; Ps=[[0,0],[1,0]]
found=[]
for p in [q for q in range(7,3000) if pari.isprime(q) and q%3==1]:
    for r in pari.polrootspadic(pari('x^2+x+1'),p,1):
        a=int(pari.truncate(r))%p; E=pari.ellinit(co(a))
        if int(E[11])%p and int(pari.ellap(E,p))%p==0: found.append((p,a))
print('zeta_3 が超特異の円板に入る p:',found[:10],flush=True)
for p,_ in found[:3]:
    z=int(pari.truncate(pari.polrootspadic(pari('x^2+x+1'),p,30)[0]))
    if int(pari.ellap(pari.ellinit(co(z%p)),p))%p: z=int(pari.truncate(pari.polrootspadic(pari('x^2+x+1'),p,30)[1]))
    out=[]
    for k in [1,2,4,6]:
        M=p**k; t=z%M
        if t%2==0: t+=M
        t0=time.time(); d,c=pencil(pari.ellinit(co(t)),p,20,Ps); out.append((k,v(d,p),v(c,p)))
    print('p',p,'zeta_3 の近く (k, v(D), v(C)) =',out,flush=True)
