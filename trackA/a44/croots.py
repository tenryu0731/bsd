# C（細かい正則化子に当たる成分、平行移動で不変）の Z_p 零点を求め、そこで D を直接計算する
import json
from pencil import pari, pencil, v
from mahler import mahler, taylor, co, Ps
N=30; n=45
for (p,tc) in [(11,15),(11,21),(17,7),(17,11),(19,21),(23,39),(23,19),(23,21),(29,7),(29,49)]:
    C=[pencil(pari.ellinit(co(tc+2*p*t)),p,n,Ps)[1] for t in range(N)]
    f=taylor(mahler(C)); tC=[v(pari.polcoef(f,k),p) for k in range(N)]
    rts=pari.polrootspadic(f*pari(p)**(-min(tC)),p,8); out=[]
    for r in rts:
        tt=int(pari.truncate(r+pari(f'O({p}^8)'))); tau=tc+2*p*tt
        d,c=pencil(pari.ellinit(co(tau)),p,n,Ps); out.append((v(d,p),v(c,p)))
    print(json.dumps(dict(p=p,tc=tc,C_roots_vD_vC=out)),flush=True)
