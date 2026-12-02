# (1) 例外ファイバー tau=0（偶数）に奇数の tau=p^k で近づき、解析関数の共通零点を確かめる
# (2) 超特異の p で Frobenius 行列 (omega, eta) の付値：v(m11)>=1, v(m21)=1, v(m12)=0 ⇒ 固有の傾きの付値は 1/2
from pencil import pari, pencil, v
co=lambda t:[1,t,1,-1-t,0]; Ps=[[0,0],[1,0]]
for p in [5,11,23]:
    print('p',p,'tau=p^k:',[(k,)+tuple(v(x,p) for x in pencil(pari.ellinit(co(p**k)),p,60,Ps)) for k in range(1,7)])
for p in [5,11]:
    print('p',p,'tau=-1+2p^k:',[(k,)+tuple(v(x,p) for x in pencil(pari.ellinit(co(-1+2*p**k)),p,60,Ps)) for k in range(1,7)])
for (p,tc) in [(5,9),(11,15),(17,7),(23,33),(29,49)]:
    E=pari.ellinit(co(tc)); ch=pari.ellglobalred(E)[1]; Em=pari.ellchangecurve(E,ch)
    M=pari.ellpadicfrobenius(Em,p,10)
    print('p',p,'tau',tc,'a_p',pari.ellap(E,p),'v(m11,m12,m21,m22)=',[v(pari.component(pari.component(M,j+1),i+1),p) for (i,j) in [(0,0),(0,1),(1,0),(1,1)]])
