# A-44 段階 2：超特異の剰余円板ごとに (D,C)(tau) を Mahler 補間し、Taylor 係数に直して Z_p の零点を求め、
# D の零点で C が消えるか（共通零点）を直接の再計算で確かめる。族 F1（B-33）：y^2+xy+y=x^3+tau x^2-(1+tau)x、P=(0,0),(1,0)、tau 奇数。
import sys, json
from pencil import pari, pencil, v
co=lambda t:[1,t,1,-1-t,0]; Ps=[[0,0],[1,0]]
N=int(sys.argv[1]) if len(sys.argv)>1 else 30; n=45
PRIMES=[int(x) for x in sys.argv[2].split(',')] if len(sys.argv)>2 else [5,11,17,19,23,29,31]
EXC=[-4,-2,-1,0,1]
def mahler(vals):
    a=list(vals); res=[]
    for j in range(len(a)):
        res.append(a[0]); a=[a[i+1]-a[i] for i in range(len(a)-1)]
    return res
def taylor(mah):
    x=pari('x'); f=0
    for j,a in enumerate(mah): f+=a*pari.binomial(x,j)
    return f
def zp_roots(f,p,prec):
    if f==0: return 'zero'
    try: return [pari.truncate(r) for r in pari.polrootspadic(f,p,prec)]
    except Exception as e: return 'err:'+str(e)[:60]
if __name__!="__main__": PRIMES=[]  # croots.py から関数だけ使う
for p in PRIMES:
    ss=[a for a in range(p) if int(pari.ellinit(co(a))[11])%p and int(pari.ellap(pari.ellinit(co(a)),p))%p==0]
    for a in ss:
        tc=next(x for x in range(2*p) if x%p==a and x%2==1)
        D=[];C=[]
        for t in range(N):
            d,c=pencil(pari.ellinit(co(tc+2*p*t)),p,n,Ps); D.append(d); C.append(c)
        mD=mahler(D); mC=mahler(C)
        fD=taylor(mD); fC=taylor(mC)
        # Taylor 係数の付値（Strassmann：最小の付値をとる最大の次数 = Z_p 上の零点の個数の上界）
        tD=[v(pari.polcoef(fD,k),p) for k in range(N)]; tC=[v(pari.polcoef(fC,k),p) for k in range(N)]
        sD=max(k for k in range(N) if tD[k]==min(tD)); sC=max(k for k in range(N) if tC[k]==min(tC))
        rD=zp_roots(fD*pari(p)**(-min(tD)),p,8); rC=zp_roots(fC*pari(p)**(-min(tC)),p,8)
        # D の Z_p 零点 t* で C を直接計算（tau = tc + 2p t*、t* は p^8 までの整数近似）
        chk=[]
        if isinstance(rD,list):
            for t in rD:
                tt=int(pari.truncate(t+pari(f'O({p}^8)')))
                tau=tc+2*p*tt; d,c=pencil(pari.ellinit(co(tau)),p,n,Ps)
                chk.append((tau,v(d,p),v(c,p)))
        rec=dict(p=p,a=a,tc=tc,exc=[e for e in EXC if (e-a)%p==0],
                 mahD=[v(x,p) for x in mD][:12],mahC=[v(x,p) for x in mC][:12],
                 taylorD=tD[:10],taylorC=tC[:10],strassD=sD,strassC=sC,
                 nrootsD=len(rD) if isinstance(rD,list) else rD, nrootsC=len(rC) if isinstance(rC,list) else rC,
                 rootsD_vals=chk)
        print(json.dumps(rec),flush=True)
