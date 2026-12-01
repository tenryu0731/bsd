# reduce the full Gal(H/Q)-orbit of phi_E(CM points of disc D) mod ell; return multiset of dlogs in E(F_{ell^2})/p^k
import cypari2, sys, math
from cm import points, pari
def recog_poly(vals, prec):
    X=pari('x'); P=pari(1)
    for v in vals: P=P*(X-v)
    n=len(vals); coeffs=[]
    den=1
    for i in range(n+1):
        c=pari.real(pari.polcoef(P,i))
        r=pari.bestappr(c, pari(10)**(prec//2))
        coeffs.append(r)
    Q=sum(coeffs[i]*X**i for i in range(n+1))
    # check
    err=max(float(pari.abs(pari.subst(Q,'x',v))) for v in vals)
    scale=max(1.0,max(float(pari.abs(v)) for v in vals))**n
    return Q, err/scale
def ffstuff(E0ainv, ell, p, k):
    a=pari('ffgen(%d^2,\'a)'%ell)
    Ef=pari.ellinit(E0ainv, a)
    G=pari('(E)->ellgroup(E,,1)')(Ef)
    card=int(pari.ellcard(Ef))
    e=0; t=card
    while t%p==0: t//=p; e+=1
    assert e>=k, ("p-part too small",e,k)
    m=card//p**e
    # generator of the cyclic p-part
    gen=None   # deterministic generator: first F_ell-rational point (x increasing) whose m-multiple has order p^e
    a1,a2,a3,a4,a6=E0ainv
    for xx in range(ell):
        xb=pari.Mod(xx,ell)*a**0
        Y=pari('y'); f=Y**2+(a1*xb+a3)*Y-(xb**3+a2*xb**2+a4*xb+a6)
        F=pari.factor(f)
        ys=sorted([str(-pari.polcoef(F[0][i],0)/pari.polcoef(F[0][i],1)) for i in range(len(F[0])) if pari.poldegree(F[0][i])==1])
        for yy in ys:
            P=[xb,pari.subst(pari(yy),'a',a)]
            Q=pari.ellmul(Ef,P,m)
            if Q!=pari('[0]') and int(pari.ellorder(Ef,Q))==p**e: gen=Q; break
        if gen is not None: break
    def dlog(P):
        Q=pari.ellmul(Ef,P,m)
        if Q==pari('[0]'): return 0
        return int(pari.elllog(Ef,Q,gen,p**e)) % p**k
    return a,Ef,dlog
def reduce_orbit(ainv, N, D, ell, p, k, prec):
    E=None; pts=[]
    for sg in (1,-1):
        E,res,M=points(ainv,N,D,prec,sg)
        pts+= [P for f,P in res]
    if any(len(P)==1 for P in pts): return None, "torsion/zero point"
    xs=[P[0] for P in pts]; ys=[P[1] for P in pts]
    Px,ex=recog_poly(xs,prec)
    out={'ex':ex}
    cs=[1,3]
    Pts=[]
    for c in cs:
        Pt,et=recog_poly([x+c*y for x,y in zip(xs,ys)],prec); Pts.append(Pt); out['et%d'%c]=et
    a,Ef,dlog=ffstuff(ainv,ell,p,k)
    def roots(Q):
        Qm=Q*pari.Mod(1,ell)
        assert pari.denominator(pari.content(Q))%ell!=0 if True else True
        return [r for r,mult in zip(*[list(v) for v in pari.factorff(pari.lift(Qm)*pari.Mod(1,ell), ell, pari.minpoly(a))]) for _ in range(int(mult))]
    # roots via factorff over F_{ell^2}
    def ffroots(Q):
        Fz=Q/pari.content(Q)   # primitive integral
        Fb=pari.lift(Fz*pari.Mod(1,ell))
        ninf=int(pari.poldegree(Fz))-int(pari.poldegree(Fb)) if Fb!=0 else None
        rts=[]
        if int(pari.poldegree(Fb))>0:
            F=pari.factor(Fb*a**0)
            for i in range(len(F[0])):
                f=F[0][i]; mlt=int(F[1][i]); assert pari.poldegree(f)==1, "not split"
                r=-pari.polcoef(f,0)/pari.polcoef(f,1)
                rts+=[r]*mlt
        return rts, ninf
    xr,ninf=ffroots(Px); tr=[ffroots(Q)[0] for Q in Pts]
    out['ninf']=ninf
    a1,a2,a3,a4,a6=ainv
    Y=pari('y')
    pts_red=[]
    for xb in xr:
        f=Y**2+(a1*xb+a3)*Y-(xb**3+a2*xb**2+a4*xb+a6)
        F=pari.factor(f*a**0)
        cand=[]
        for i in range(len(F[0])):
            for _ in range(int(F[1][i])): cand.append(-pari.polcoef(F[0][i],0)/pari.polcoef(F[0][i],1))
        ok=[yb for yb in set(map(str,cand)) ]
        good=[]
        for yb in cand:
            if all(any(xb+c*yb==t for t in trs) for c,trs in zip(cs,tr)): good.append(yb)
        gs=set(str(g) for g in good)
        if len(gs)!=1: out.setdefault('ambig',0); out['ambig']+=1
        yb=good[0]
        pts_red.append([xb,yb])
    vals=[dlog(P) for P in pts_red]+[0]*ninf
    out['vals']=vals
    return vals,out
if __name__=="__main__":
    ainv=eval(sys.argv[1]); N=int(sys.argv[2]); ell=int(sys.argv[3]); p=int(sys.argv[4]); k=int(sys.argv[5]); prec=int(sys.argv[6])
    for D in map(int,sys.argv[7:]):
        v,o=reduce_orbit(ainv,N,D,ell,p,k,prec)
        print("D",D,"h",int(pari.qfbclassno(D)),o,flush=True)
